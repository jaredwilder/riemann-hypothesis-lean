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
namespace RB2_H2_c10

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

theorem pt0 : ((-845147149/1000000000) ≤ Real.cos (5279/2048) ∧ Real.cos (5279/2048) ≤ (-8451471489/10000000000)) ∧ ((1336334297/2500000000) ≤ Real.sin (5279/2048) ∧ Real.sin (5279/2048) ≤ (5345337189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1066954761/2500000000) ≤ Real.cos (5277/1024) ∧ Real.cos (5277/1024) ≤ (853563809/2000000000)) ∧ ((-4521772899/5000000000) ≤ Real.sin (5277/1024) ∧ Real.sin (5277/1024) ≤ (-9043545797/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 7 8 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 6 8 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4289885273/10000000000) ≤ Real.cos (10559/2048) ∧ Real.cos (10559/2048) ≤ (2144942637/5000000000)) ∧ ((-9033099377/10000000000) ≤ Real.sin (10559/2048) ∧ Real.sin (10559/2048) ≤ (-564568711/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 7 8 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 6 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8216741223/10000000000) ≤ Real.cos (1919/512) ∧ Real.cos (1919/512) ≤ (-4108370611/5000000000)) ∧ ((-5699575747/10000000000) ≤ Real.sin (1919/512) ∧ Real.sin (1919/512) ≤ (-2849787873/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 7 8 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 6 8 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((76404741/625000000) ≤ Real.cos (1483/1024) ∧ Real.cos (1483/1024) ≤ (1222475857/10000000000)) ∧ ((9924996361/10000000000) ≤ Real.sin (1483/1024) ∧ Real.sin (1483/1024) ≤ (4962498181/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 7 8 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 6 8 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((516720729/5000000000) ≤ Real.cos (9863/2048) ∧ Real.cos (9863/2048) ≤ (1033441459/10000000000)) ∧ ((-9946456593/10000000000) ≤ Real.sin (9863/2048) ∧ Real.sin (9863/2048) ≤ (-621653537/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 7 8 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 6 8 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((601544389/5000000000) ≤ Real.cos (1485/1024) ∧ Real.cos (1485/1024) ≤ (1203088779/10000000000)) ∧ ((4963682539/5000000000) ≤ Real.sin (1485/1024) ∧ Real.sin (1485/1024) ≤ (9927365079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 7 8 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 6 8 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-1270702359/2000000000) ≤ Real.cos (8241/2048) ∧ Real.cos (8241/2048) ≤ (-3176755897/5000000000)) ∧ ((-1930558337/2500000000) ≤ Real.sin (8241/2048) ∧ Real.sin (8241/2048) ≤ (-7722233347/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 7 8 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 6 8 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9990970837/10000000000) ≤ Real.cos (12955/2048) ∧ Real.cos (12955/2048) ≤ (4995485419/5000000000)) ∧ ((8497099/200000000) ≤ Real.sin (12955/2048) ∧ Real.sin (12955/2048) ≤ (424854951/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (7/8) 7 8 (2237275/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 6 8 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1315665837/2500000000) ≤ Real.cos (17/8) ∧ Real.cos (17/8) ≤ (-5262663347/10000000000)) ∧ ((4251598949/5000000000) ≤ Real.sin (17/8) ∧ Real.sin (17/8) ≤ (8503197899/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2058263/16777216) ≤ (((11:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (7/8) 7 8 (2058263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (2777639/16777216) :=
  rpow_hi 11 (by norm_num) (3/4) 6 8 (2777639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-8274851199/10000000000) ≤ Real.cos (5213/2048) ∧ Real.cos (5213/2048) ≤ (-4137425599/5000000000)) ∧ ((5614876457/10000000000) ≤ Real.sin (5213/2048) ∧ Real.sin (5213/2048) ≤ (2807438229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((3798755899/10000000000) ≤ Real.cos (10449/2048) ∧ Real.cos (10449/2048) ≤ (37987559/100000000)) ∧ ((-1156296983/1250000000) ≤ Real.sin (10449/2048) ∧ Real.sin (10449/2048) ≤ (-9250375863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((461829059/1250000000) ≤ Real.cos (5213/1024) ∧ Real.cos (5213/1024) ≤ (3694632473/10000000000)) ∧ ((-4646226719/5000000000) ≤ Real.sin (5213/1024) ∧ Real.sin (5213/1024) ≤ (-9292453437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-4310849833/5000000000) ≤ Real.cos (3761/1024) ∧ Real.cos (3761/1024) ≤ (-1724339933/2000000000)) ∧ ((-5066191359/10000000000) ≤ Real.sin (3761/1024) ∧ Real.sin (3761/1024) ≤ (-2533095679/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((15984007/78125000) ≤ Real.cos (2795/2048) ∧ Real.cos (2795/2048) ≤ (2045952897/10000000000)) ∧ ((2447116629/2500000000) ≤ Real.sin (2795/2048) ∧ Real.sin (2795/2048) ≤ (9788466517/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((127083337/10000000000) ≤ Real.cos (9677/2048) ∧ Real.cos (9677/2048) ≤ (63541669/5000000000)) ∧ ((-9999192459/10000000000) ≤ Real.sin (9677/2048) ∧ Real.sin (9677/2048) ≤ (-4999596229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 8 8 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3056747/16777216) :=
  rpow_hi 7 (by norm_num) (7/8) 7 8 (3056747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((2155750633/10000000000) ≤ Real.cos (693/512) ∧ Real.cos (693/512) ≤ (1077875317/5000000000)) ∧ ((4882436359/5000000000) ≤ Real.sin (693/512) ∧ Real.sin (693/512) ≤ (9764872719/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 8 (by norm_num) (1) 8 8 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((8:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 8 (by norm_num) (7/8) 7 8 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-7110583527/10000000000) ≤ Real.cos (8031/2048) ∧ Real.cos (8031/2048) ≤ (-3555291763/5000000000)) ∧ ((-281253201/400000000) ≤ Real.sin (8031/2048) ∧ Real.sin (8031/2048) ≤ (-878916253/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 9 (by norm_num) (1) 8 8 (1864133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((9:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1226671/8388608) :=
  rpow_hi 9 (by norm_num) (7/8) 7 8 (1226671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((249473301/250000000) ≤ Real.cos (12735/2048) ∧ Real.cos (12735/2048) ≤ (9978932041/10000000000)) ∧ ((-129755977/2000000000) ≤ Real.sin (12735/2048) ∧ Real.sin (12735/2048) ≤ (-162194971/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1677719/16777216) ≤ (((10:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 10 (by norm_num) (1) 8 8 (1677719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((10:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (69915/524288) :=
  rpow_hi 10 (by norm_num) (7/8) 7 8 (69915/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-2175574411/2500000000) ≤ Real.cos (5379/2048) ∧ Real.cos (5379/2048) ≤ (-8702297643/10000000000)) ∧ ((4926460769/10000000000) ≤ Real.sin (5379/2048) ∧ Real.sin (5379/2048) ≤ (492646077/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((49521281/100000000) ≤ Real.cos (1339/256) ∧ Real.cos (1339/256) ≤ (4952128101/10000000000)) ∧ ((-1737543407/2000000000) ≤ Real.sin (1339/256) ∧ Real.sin (1339/256) ≤ (-4343858517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((643249607/1250000000) ≤ Real.cos (5379/1024) ∧ Real.cos (5379/1024) ≤ (5145996857/10000000000)) ∧ ((-8574305591/10000000000) ≤ Real.sin (5379/1024) ∧ Real.sin (5379/1024) ≤ (-857430559/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-3761509537/5000000000) ≤ Real.cos (7907/2048) ∧ Real.cos (7907/2048) ≤ (-7523019073/10000000000)) ∧ ((-1317637037/2000000000) ≤ Real.sin (7907/2048) ∧ Real.sin (7907/2048) ≤ (-205880787/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-14670689/5000000000) ≤ Real.cos (3223/2048) ∧ Real.cos (3223/2048) ≤ (-29341377/10000000000)) ∧ ((4999978477/5000000000) ≤ Real.sin (3223/2048) ∧ Real.sin (3223/2048) ≤ (1999991391/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((297429071/1250000000) ≤ Real.cos (10143/2048) ∧ Real.cos (10143/2048) ≤ (2379432569/10000000000)) ∧ ((-971279057/1000000000) ≤ Real.sin (10143/2048) ∧ Real.sin (10143/2048) ≤ (-9712790569/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-507847/20000000) ≤ Real.cos (3269/2048) ∧ Real.cos (3269/2048) ≤ (-253923499/10000000000)) ∧ ((4998387811/5000000000) ≤ Real.sin (3269/2048) ∧ Real.sin (3269/2048) ≤ (9996775623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-5095438769/10000000000) ≤ Real.cos (2139/512) ∧ Real.cos (2139/512) ≤ (-318464923/625000000)) ∧ ((-1075555843/1250000000) ≤ Real.sin (2139/512) ∧ Real.sin (2139/512) ≤ (-8604446743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((4896711667/5000000000) ≤ Real.cos (417/2048) ∧ Real.cos (417/2048) ≤ (1958684667/2000000000)) ∧ ((2022092823/10000000000) ≤ Real.sin (417/2048) ∧ Real.sin (417/2048) ≤ (252761603/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-132203271/200000000) ≤ Real.cos (587/256) ∧ Real.cos (587/256) ≤ (-6610163549/10000000000)) ∧ ((937964367/1250000000) ≤ Real.sin (587/256) ∧ Real.sin (587/256) ≤ (7503714937/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-153153307/312500000) ≤ Real.cos (4301/1024) ∧ Real.cos (4301/1024) ≤ (-4900905823/10000000000)) ∧ ((-8716715099/10000000000) ≤ Real.sin (4301/1024) ∧ Real.sin (4301/1024) ≤ (-4358357549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((1892993081/2000000000) ≤ Real.cos (12195/2048) ∧ Real.cos (12195/2048) ≤ (4732482703/5000000000)) ∧ ((-1613569791/5000000000) ≤ Real.sin (12195/2048) ∧ Real.sin (12195/2048) ≤ (-3227139581/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 17 32 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 16 32 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((-8856514561/10000000000) ≤ Real.cos (5445/2048) ∧ Real.cos (5445/2048) ≤ (-1729788/1953125)) ∧ ((4643506201/10000000000) ≤ Real.sin (5445/2048) ∧ Real.sin (5445/2048) ≤ (2321753101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((2695420551/5000000000) ≤ Real.cos (10817/2048) ∧ Real.cos (10817/2048) ≤ (5390841103/10000000000)) ∧ ((-8422519351/10000000000) ≤ Real.sin (10817/2048) ∧ Real.sin (10817/2048) ≤ (-168450387/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((5687570031/10000000000) ≤ Real.cos (5445/1024) ∧ Real.cos (5445/1024) ≤ (355473127/625000000)) ∧ ((-8225056057/10000000000) ≤ Real.sin (5445/1024) ∧ Real.sin (5445/1024) ≤ (-1028132007/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-7010309263/10000000000) ≤ Real.cos (2015/512) ∧ Real.cos (2015/512) ≤ (-3505154631/5000000000)) ∧ ((-7131308719/10000000000) ≤ Real.sin (2015/512) ∧ Real.sin (2015/512) ≤ (-3565654359/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-215806669/2500000000) ≤ Real.cos (1697/1024) ∧ Real.cos (1697/1024) ≤ (-34529067/400000000)) ∧ ((9962672317/10000000000) ≤ Real.sin (1697/1024) ∧ Real.sin (1697/1024) ≤ (4981336159/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((3250532647/10000000000) ≤ Real.cos (10329/2048) ∧ Real.cos (10329/2048) ≤ (406316581/1250000000)) ∧ ((-1182119637/1250000000) ≤ Real.sin (10329/2048) ∧ Real.sin (10329/2048) ≤ (-1891391419/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-1222564277/10000000000) ≤ Real.cos (867/512) ∧ Real.cos (867/512) ≤ (-305641069/2500000000)) ∧ ((992498547/1000000000) ≤ Real.sin (867/512) ∧ Real.sin (867/512) ≤ (9924985471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-2093964121/5000000000) ≤ Real.cos (4383/1024) ∧ Real.cos (4383/1024) ≤ (-4187928241/10000000000)) ∧ ((-9080818083/10000000000) ≤ Real.sin (4383/1024) ∧ Real.sin (4383/1024) ≤ (-4540409041/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((9518677271/10000000000) ≤ Real.cos (319/1024) ∧ Real.cos (319/1024) ≤ (1189834659/1250000000)) ∧ ((122603641/400000000) ≤ Real.sin (319/1024) ∧ Real.sin (319/1024) ≤ (1532545513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-3703087289/5000000000) ≤ Real.cos (4925/2048) ∧ Real.cos (4925/2048) ≤ (-7406174577/10000000000)) ∧ ((3359634583/5000000000) ≤ Real.sin (4925/2048) ∧ Real.sin (4925/2048) ≤ (6719269167/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-3861655107/10000000000) ≤ Real.cos (8839/2048) ∧ Real.cos (8839/2048) ≤ (-1930827553/5000000000)) ∧ ((-9224295087/10000000000) ≤ Real.sin (8839/2048) ∧ Real.sin (8839/2048) ≤ (-4612147543/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((4891229119/5000000000) ≤ Real.cos (1555/256) ∧ Real.cos (1555/256) ≤ (9782458239/10000000000)) ∧ ((-2074490497/10000000000) ≤ Real.sin (1555/256) ∧ Real.sin (1555/256) ≤ (-16206957/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 10 16 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 9 16 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 10 16 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 9 16 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 10 16 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 9 16 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (513477/23552) ≤ t) (h4 : t ≤ (128919/5888)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (513477/23552) ≤ t ∧ t ≤ (128919/5888) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (177957567415950415839/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (44679920685361079223/2944000000000000000) := imul_nn (177957567415950415839/11776000000000000000) (44679920685361079223/2944000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2668665/1048576) (2737031/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5279/2048) (34183/1048576) (by norm_num) hx2
  have hc2r : (-4312863269/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8272725649/10000000000) := cos_encl2 _ (5279/2048) (isub (-4312863269/5000000000) (-8272725649/10000000000) (imul_py (-845147149/1000000000) (-8446980697/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-21781881/1250000000) (21781881/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2533491781/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1124170101/2000000000) := sin_encl2 _ (5279/2048) (iadd (2533491781/5000000000) (1124170101/2000000000) (imul_nn (2671248439/5000000000) (5345337189/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-68878329/2500000000) (68878329/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4312863269/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8272725649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2533491781/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1124170101/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1025777813/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-225536711/500000000) := imul_px (-1025777813/2000000000) (-225536711/500000000) hp2 hc2 (by norm_num)
  have hi2 : (172674469/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (668435721/2000000000) := imul_nn (172674469/625000000) (668435721/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (974222187/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (274463289/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (172674469/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (668435721/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (282056071073978278953/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (141631997642918682081/5888000000000000000) := imul_nn (282056071073978278953/11776000000000000000) (141631997642918682081/5888000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (668709/131072) (682203/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5277/1024) (6747/131072) (by norm_num) hx3
  have hc3r : (3796643493/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (591667539/1250000000) := cos_encl2 _ (5277/1024) (isub (3796643493/10000000000) (591667539/1250000000) (imul_nn (106554119/250000000) (853563809/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-465521267/10000000000) (465521267/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1157904253/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1762375219/2000000000) := sin_encl2 _ (5277/1024) (iadd (-1157904253/1250000000) (-1762375219/2000000000) (imul_py (-4521772899/5000000000) (-9031564321/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-109844113/5000000000) (109844113/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3796643493/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (591667539/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1157904253/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1762375219/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1451839323/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2076476147/10000000000) := imul_nn (1451839323/10000000000) (2076476147/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2031851/5000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3369668037/10000000000) := imul_px (-2031851/5000000) (-3369668037/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3161475129/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7565741927/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-40653453/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3436179/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (355915134832139598483/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (8935984137066491841/294400000000000000) := imul_nn (355915134832139598483/11776000000000000000) (8935984137066491841/294400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5338329/1048576) (5474087/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10559/2048) (67879/1048576) (by norm_num) hx4
  have hc4r : (1848071991/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (194985523/400000000) := cos_encl2 _ (10559/2048) (isub (1848071991/5000000000) (194985523/400000000) (imul_nn (4280896783/10000000000) (2144942637/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-584752801/10000000000) (584752801/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-465540139/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1092058643/1250000000) := sin_encl2 _ (10559/2048) (iadd (-465540139/500000000) (-1092058643/1250000000) (imul_py (-9033099377/10000000000) (-9014172547/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-277703403/10000000000) (277703403/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1848071991/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (194985523/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-465540139/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1092058643/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (137358713/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1723445517/10000000000) := imul_nn (137358713/1250000000) (1723445517/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-411483403/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-649341673/2500000000) := imul_px (-411483403/1250000000) (-649341673/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3710909981/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2322296861/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-114819443/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-656214031/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (826409350962445291659/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (20748712623320647581/588800000000000000) := imul_nn (826409350962445291659/23552000000000000000) (20748712623320647581/588800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3851191/1048576) (4009033/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1919/512) (78921/1048576) (by norm_num) hx5
  have hc5r : (-8645719397/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7764489909/10000000000) := cos_encl2 _ (1919/512) (isub (-8645719397/10000000000) (-7764489909/10000000000) (imul_py (-8216741223/10000000000) (-8193468083/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-214489087/5000000000) (214489087/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3159004103/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-253249989/500000000) := sin_encl2 _ (1919/512) (iadd (-3159004103/5000000000) (-253249989/500000000) (imul_py (-5699575747/10000000000) (-5683432239/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-618432459/10000000000) (618432459/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8645719397/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7764489909/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3159004103/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-253249989/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-646418569/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1898951709/10000000000) := imul_px (-646418569/2500000000) (-1898951709/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-944762983/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1238740741/10000000000) := imul_px (-944762983/5000000000) (-1238740741/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2418072843/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1478047147/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3241151843/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-772719373/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (920027276980334409717/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (46198367802705272091/1177600000000000000) := imul_nn (920027276980334409717/23552000000000000000) (46198367802705272091/1177600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (715413/524288) (803179/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1483/1024) (43883/524288) (by norm_num) hx6
  have hc6r : (387469711/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (12832499/62500000) := cos_encl2 _ (1483/1024) (isub (387469711/10000000000) (12832499/62500000) (imul_nn (609096847/5000000000) (1222475857/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-830723983/10000000000) (830723983/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9787909037/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2506829453/2500000000) := sin_encl2 _ (1483/1024) (iadd (9787909037/10000000000) (2506829453/2500000000) (imul_nn (9890230487/10000000000) (4962498181/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-2046429/200000000) (2046429/200000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (387469711/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (12832499/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9787909037/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2506829453/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (20197381/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (267786093/5000000000) := imul_nn (20197381/2500000000) (267786093/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2040831811/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (261560147/1000000000) := imul_nn (2040831811/10000000000) (261560147/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (491693521/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7925807921/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1421271/3200000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-249599079/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (999180105605995365783/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (62716197626544190869/1472000000000000000) := imul_nn (999180105605995365783/23552000000000000000) (62716197626544190869/1472000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1238585/262144) (1286343/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (9863/2048) (23879/262144) (by norm_num) hx7
  have hc7r : (61559843/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1939475689/10000000000) := cos_encl2 _ (9863/2048) (isub (61559843/5000000000) (1939475689/10000000000) (imul_nn (257288479/2500000000) (1033441459/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-90603423/1000000000) (90603423/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-10040593971/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811053361/10000000000) := sin_encl2 _ (9863/2048) (iadd (-10040593971/10000000000) (-9811053361/10000000000) (imul_py (-9946456593/10000000000) (-9905190739/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-47068689/5000000000) (47068689/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (61559843/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1939475689/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-10040593971/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9811053361/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (5607979/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (90134507/2000000000) := imul_nn (5607979/2500000000) (90134507/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1166557529/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-446883721/2500000000) := imul_px (-1166557529/5000000000) (-446883721/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2469683563/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1047060057/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6774586933/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3035530279/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (1067745404496657048777/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (268079524111937644113/5888000000000000000) := imul_nn (1067745404496657048777/23552000000000000000) (268079524111937644113/5888000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1418585/1048576) (1622695/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1485/1024) (102055/1048576) (by norm_num) hx8
  have hc8r : (115593813/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169291747/10000000000) := cos_encl2 _ (1485/1024) (isub (115593813/5000000000) (2169291747/10000000000) (imul_nn (598695297/5000000000) (1203088779/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-120775371/1250000000) (120775371/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1952650569/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10044458381/10000000000) := sin_encl2 _ (1485/1024) (iadd (1952650569/2000000000) (10044458381/10000000000) (imul_nn (9880346147/10000000000) (9927365079/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-58546651/5000000000) (58546651/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (115593813/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2169291747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1952650569/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (10044458381/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1873831/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (28502361/625000000) := imul_nn (1873831/500000000) (28502361/625000000) hp8 hc8 (by norm_num)
  have hi8 : (1582670007/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2111588939/10000000000) := imul_nn (1582670007/10000000000) (2111588939/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2488421873/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1104064779/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2595958463/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-46197067/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (282056071074097405617/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (283263995285723013009/5888000000000000000) := imul_nn (282056071074097405617/5888000000000000000) (283263995285723013009/5888000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (513965/131072) (540883/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (8241/2048) (13459/131072) (by norm_num) hx9
  have hc9r : (-7146461767/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5527066081/10000000000) := cos_encl2 _ (8241/2048) (isub (-7146461767/10000000000) (-5527066081/10000000000) (imul_py (-1270702359/2000000000) (-6320016053/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-198237493/2500000000) (198237493/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8374637487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3514558781/5000000000) := sin_encl2 _ (8241/2048) (iadd (-8374637487/10000000000) (-3514558781/5000000000) (imul_py (-1930558337/2500000000) (-7681521701/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-652404139/10000000000) (652404139/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-7146461767/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-5527066081/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8374637487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3514558781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-687669089/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-404112211/5000000000) := imul_px (-687669089/5000000000) (-404112211/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-201462609/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-128483729/1250000000) := imul_px (-201462609/1250000000) (-128483729/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (112547049/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (802429381/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3401808899/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-487952793/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (118232448579482314347/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6453194947909008957/128000000000000000) := imul_nn (118232448579482314347/2355200000000000000) (6453194947909008957/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3260059/524288) (3372901/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (12955/2048) (56421/524288) (by norm_num) hx10
  have hc10r : (9887398137/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10036691399/10000000000) := cos_encl2 _ (12955/2048) (isub (9887398137/10000000000) (10036691399/10000000000) (imul_nn (4966559349/5000000000) (4995485419/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-45720561/10000000000) (45720561/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-652778653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (300005691/2000000000) := sin_encl2 _ (12955/2048) (iadd (-652778653/10000000000) (300005691/2000000000) (imul_nn (422394851/10000000000) (424854951/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-8399793/78125000) (8399793/78125000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9887398137/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (10036691399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-652778653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (300005691/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (659252067/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (223100687/1250000000) := imul_nn (659252067/5000000000) (223100687/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (-116082371/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (266747171/10000000000) := imul_px (-116082371/10000000000) (266747171/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2460004851/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4904549653/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6919700169/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1685064001/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2058263/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (615632035495104009009/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (309134260674008186697/5888000000000000000) := imul_nn (615632035495104009009/11776000000000000000) (309134260674008186697/5888000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2110833/1048576) (2345615/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (17/8) (117391/1048576) (by norm_num) hx11
  have hc11r : (-3107310003/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4277727089/10000000000) := cos_encl2 _ (17/8) (isub (-3107310003/5000000000) (-4277727089/10000000000) (imul_py (-1315665837/2500000000) (-5229683747/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-475978329/5000000000) (475978329/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (7860740999/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (90923677/100000000) := sin_encl2 _ (17/8) (iadd (7860740999/10000000000) (90923677/100000000) (imul_nn (21124777/25000000) (8503197899/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-589169801/10000000000) (589169801/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3107310003/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4277727089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (7860740999/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (90923677/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-257223411/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-65600033/1250000000) := imul_px (-257223411/2500000000) (-65600033/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (482185851/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1505334087/10000000000) := imul_nn (482185851/5000000000) (1505334087/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1945558029/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4642149521/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5955328467/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-89864957/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-2321074761/10000000000) (-486389507/10000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-26078634193/2000000000) (-3918443319/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-2829457521/2500000000) (-721600363/1250000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-14403207581/1000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-1017763573/1000000000) := iadd (-14403207581/1000000000) (-1017763573/1000000000) (iadd (-66357122863/5000000000) (-2202416413/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10604187543/1250000000) (101640841389/5000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (22466239/10000000000) (1488832117/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (5304044361/5000000000) (16558674957/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (6678599327/1000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (192651127817/10000000000) := isub (6678599327/1000000000) (192651127817/10000000000) (isub (83344668227/10000000000) (203259216539/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (65600033/10000000000) (257223411/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (21025080181/10000000000) (6591921371/2000000000) hT hi11 (by norm_num)
  have hY := iadd (10545340107/5000000000) (16608415133/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22527843019/10000000000) (-572080641/500000000) hT hr11 (by norm_num)
  have v2 := imul_py (-188166761/5000000000) (-60273231/5000000000) hM hi11 (by norm_num)
  have hYI := isub (-22407296557/10000000000) (-5532639649/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-149880936601/312500000) (-4754140964663/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (54504606827/5000000000) (41053519871/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (124748721667/5000000000) (246738468841/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (1051254009/1000000000) (12359852571/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (4062655991/156250000) (64774580353/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2111985283/1250000000) (-572080641/1000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-721986825143/10000000000) (-458475901363/10000000000) hw hi11 (by norm_num)
  have hZI := isub (441580019099/10000000000) (716266018733/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-79335359171/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-8398621847/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (75663936093/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (104640516907/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8398621847/5000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (8398621847/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (75663936093/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (3/4) (7/8) (128919/5888) (2777639/16777216) (8398621847/5000000000) (75663936093/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (255639/11776) ≤ t) (h4 : t ≤ (128919/5888)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (255639/11776) ≤ t ∧ t ≤ (128919/5888) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (88597726045462889973/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (44679920685361079223/2944000000000000000) := imul_nn (88597726045462889973/5888000000000000000) (44679920685361079223/2944000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2601081/1048576) (2737031/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5213/2048) (67975/1048576) (by norm_num) hx2
  have hc2r : (-4319420623/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123335531/156250000) := cos_encl2 _ (5213/2048) (isub (-4319420623/5000000000) (-123335531/156250000) (imul_py (-8274851199/10000000000) (-8257464031/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-363990047/10000000000) (363990047/10000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1266663211/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6151302059/10000000000) := sin_encl2 _ (5213/2048) (iadd (1266663211/2500000000) (6151302059/10000000000) (imul_nn (1120615689/2000000000) (2807438229/5000000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-536425601/10000000000) (536425601/10000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4319420623/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-123335531/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1266663211/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6151302059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4710362677/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3946736051/10000000000) := imul_px (-4710362677/10000000000) (-3946736051/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1266662909/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (670804401/2000000000) := imul_nn (1266662909/5000000000) (670804401/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (5289637323/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6053263949/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1266662909/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (670804401/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (140424073431294358371/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (141631997642918682081/5888000000000000000) := imul_nn (140424073431294358371/5888000000000000000) (141631997642918682081/5888000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (655269/131072) (682203/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (10449/2048) (13467/131072) (by norm_num) hx3
  have hc3r : (2828274639/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (296824143/625000000) := cos_encl2 _ (10449/2048) (isub (2828274639/10000000000) (296824143/625000000) (imul_nn (3778705027/10000000000) (37987559/100000000) pt33.1 hd3.1 (by norm_num)) (imul_nx (-237607597/2500000000) (237607597/2500000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9640679253/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4405623231/5000000000) := sin_encl2 _ (10449/2048) (iadd (-9640679253/10000000000) (-4405623231/5000000000) (imul_py (-1156296983/1250000000) (-9201549851/10000000000) pt33.2 hd3.1 (by norm_num)) (imul_px (-390303389/10000000000) (390303389/10000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2828274639/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (296824143/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9640679253/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4405623231/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (942757819/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (90804691/500000000) := imul_nn (942757819/10000000000) (90804691/500000000) hp3 hc3 (by norm_num)
  have hi3 : (-3686605861/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-91783779/312500000) := imul_px (-3686605861/10000000000) (-91783779/312500000) hp3 hs3 (by norm_num)
  have hS3 : (3116197571/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7869357769/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1153280043/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (416941077/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (177195452091044652081/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (8935984137066491841/294400000000000000) := imul_nn (177195452091044652081/5888000000000000000) (8935984137066491841/294400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5202163/1048576) (5474061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5213/1024) (135949/1048576) (by norm_num) hx4
  have hc4r : (1229401833/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4899409001/10000000000) := cos_encl2 _ (5213/1024) (isub (1229401833/5000000000) (4899409001/10000000000) (imul_nn (1831790097/5000000000) (3694632473/10000000000) pt36.1 hd4.1 (by norm_num)) (imul_nx (-75298533/625000000) (75298533/625000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9771466491/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8735340101/10000000000) := sin_encl2 _ (5213/1024) (iadd (-9771466491/10000000000) (-8735340101/10000000000) (imul_py (-4646226719/5000000000) (-4607176577/5000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-479013053/10000000000) (479013053/10000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1229401833/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4899409001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9771466491/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8735340101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (614700623/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1456603841/10000000000) := imul_nn (614700623/10000000000) (1456603841/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-363134503/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2183833983/10000000000) := imul_px (-363134503/1250000000) (-2183833983/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1369419153/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (932596161/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4058356067/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-883446453/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (411435098496502378713/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (20748712623320647581/588800000000000000) := imul_nn (411435098496502378713/11776000000000000000) (20748712623320647581/588800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1846811/524288) (2004453/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3761/1024) (78821/524288) (by norm_num) hx5
  have hc5r : (-9383346451/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1552523937/2000000000) := cos_encl2 _ (3761/1024) (isub (-9383346451/10000000000) (-1552523937/2000000000) (imul_py (-4310849833/5000000000) (-852426647/1000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-152329357/2000000000) (152329357/2000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-6362370157/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3712759903/10000000000) := sin_encl2 _ (3761/1024) (iadd (-6362370157/10000000000) (-3712759903/10000000000) (imul_py (-5066191359/10000000000) (-5008938701/10000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-648089399/5000000000) (648089399/5000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9383346451/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1552523937/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-6362370157/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3712759903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-573719063/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1552522919/10000000000) := imul_px (-573719063/2500000000) (-1552522919/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1556038909/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-742551493/10000000000) := imul_px (-1556038909/10000000000) (-742551493/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4552219513/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7773438691/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-175449843/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2509444399/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (458043598953751985319/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (46198367802705272091/1177600000000000000) := imul_nn (458043598953751985319/11776000000000000000) (46198367802705272091/1177600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (627703/524288) (803337/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2795/2048) (87817/524288) (by norm_num) hx6
  have hc6r : (47213479/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (115171809/312500000) := cos_encl2 _ (2795/2048) (isub (47213479/1250000000) (115171809/312500000) (imul_nn (2017252823/10000000000) (2045952897/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-1639544991/10000000000) (1639544991/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9308464289/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10131158789/10000000000) := sin_encl2 _ (2795/2048) (iadd (9308464289/10000000000) (10131158789/10000000000) (imul_nn (9651156561/10000000000) (9788466517/10000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-21418267/625000000) (21418267/625000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (47213479/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (115171809/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9308464289/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (10131158789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (12590249/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (768447281/10000000000) := imul_nn (12590249/2000000000) (768447281/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (310281847/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (422480851/2000000000) := imul_nn (310281847/2000000000) (422480851/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2307585379/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2135471493/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4062985741/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-24815009/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (497450524594112393181/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (62716197626544190869/1472000000000000000) := imul_nn (497450524594112393181/11776000000000000000) (62716197626544190869/1472000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1190969/262144) (1286343/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (9677/2048) (47687/262144) (by norm_num) hx7
  have hc7r : (-423496789/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946051123/10000000000) := cos_encl2 _ (9677/2048) (isub (-423496789/2500000000) (1946051123/10000000000) (imul_nn (124980629/10000000000) (63541669/5000000000) pt45.1 hd7.1 (by norm_num)) (imul_nx (-363793557/2000000000) (363793557/2000000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1252788797/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-981062899/1000000000) := sin_encl2 _ (9677/2048) (iadd (-1252788797/1250000000) (-981062899/1000000000) (imul_py (-9999192459/10000000000) (-9833746907/10000000000) pt45.2 hd7.1 (by norm_num)) (imul_px (-23117917/10000000000) (23117917/10000000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-423496789/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946051123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1252788797/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-981062899/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-12345529/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (44320419/1250000000) := imul_px (-12345529/400000000) (44320419/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (-91301403/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-700758587/5000000000) := imul_px (-91301403/500000000) (-700758587/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (4306532533/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2224112331/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5889013801/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-899278659/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (531586356273252572739/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (268079524111937644113/5888000000000000000) := imul_nn (531586356273252572739/11776000000000000000) (268079524111937644113/5888000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1215511/1048576) (1623017/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (693/512) (203753/1048576) (by norm_num) hx8
  have hc8r : (217600783/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4053202141/10000000000) := cos_encl2 _ (693/512) (isub (217600783/10000000000) (4053202141/10000000000) (imul_nn (211505229/1000000000) (1077875317/5000000000) pt48.1 hd8.1 (by norm_num)) (imul_px (-1897451507/10000000000) (1897451507/10000000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9161629483/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2036753051/2000000000) := sin_encl2 _ (693/512) (iadd (9161629483/10000000000) (2036753051/2000000000) (imul_nn (9580522019/10000000000) (9764872719/10000000000) pt48.2 hd8.1 (by norm_num)) (imul_px (-52361567/1250000000) (52361567/1250000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (217600783/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4053202141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9161629483/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2036753051/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (27200071/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (10266323/156250000) := imul_nn (27200071/10000000000) (10266323/156250000) hp8 hc8 (by norm_num)
  have hi8 : (1145202593/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1650840117/10000000000) := imul_nn (1145202593/10000000000) (1650840117/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1083433151/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2388373499/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-592976401/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-147717201/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1226671/8388608) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (140424073431353666619/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (283263995285723013009/5888000000000000000) := imul_nn (140424073431353666619/2944000000000000000) (283263995285723013009/5888000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3896605/1048576) (4327139/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (8031/2048) (215267/1048576) (by norm_num) hx9
  have hc9r : (-2138519419/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5517248489/10000000000) := cos_encl2 _ (8031/2048) (isub (-2138519419/2500000000) (-5517248489/10000000000) (imul_py (-7110583527/10000000000) (-3480371319/5000000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-1443494149/10000000000) (1443494149/10000000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8491094491/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2711697387/5000000000) := sin_encl2 _ (8031/2048) (iadd (-8491094491/10000000000) (-2711697387/5000000000) (imul_py (-281253201/400000000) (-172078981/250000000) pt51.2 hd9.1 (by norm_num)) (imul_nx (-729882233/5000000000) (729882233/5000000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2138519419/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-5517248489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8491094491/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2711697387/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1250867727/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-122605383/2000000000) := imul_px (-1250867727/10000000000) (-122605383/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1241657659/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-37662421/625000000) := imul_px (-1241657659/10000000000) (-37662421/625000000) hp9 hs9 (by norm_num)
  have hS9 : (3082864877/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8940467081/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5985468867/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-750315937/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1677719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (69915/524288) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10r : (58863055058766564729/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6453194947909008957/128000000000000000) := imul_nn (58863055058766564729/1177600000000000000) (6453194947909008957/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3147419/524288) (3372901/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (12735/2048) (112741/524288) (by norm_num) hx10
  have hc10r : (4804352301/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10118443327/10000000000) := cos_encl2 _ (12735/2048) (isub (4804352301/5000000000) (10118443327/10000000000) (imul_nn (609263493/625000000) (9978932041/10000000000) pt54.1 hd10.1 (by norm_num)) (imul_nx (-69755643/5000000000) (69755643/5000000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-279461343/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1512053663/10000000000) := sin_encl2 _ (12735/2048) (iadd (-279461343/1000000000) (1512053663/10000000000) (imul_py (-129755977/2000000000) (-316889941/5000000000) pt54.2 hd10.1 (by norm_num)) (imul_px (-429166709/2000000000) (429166709/2000000000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4804352301/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (10118443327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-279461343/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1512053663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (960868971/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (269863497/2000000000) := imul_nn (960868971/10000000000) (269863497/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-46583509/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (201635803/10000000000) := imul_px (-46583509/1250000000) (201635803/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (505466731/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5144892283/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6358136939/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-274340067/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1286223071/10000000000) (0) hM hS10 (by norm_num)
  have e2 := imul_px (-13921274729/1000000000) (-11911008897/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (960868971/1000000000) (269863497/200000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-130890280651/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (1582165953/10000000000) := iadd (-130890280651/10000000000) (1582165953/10000000000) (iadd (-140498970361/10000000000) (-11911008897/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (21945823649/2500000000) (225297000079/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (0) (397383559/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (-46583509/125000000) (201635803/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (10621521181/1250000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (229023680799/10000000000) := isub (10621521181/1250000000) (229023680799/10000000000) (isub (43494263739/5000000000) (225297000079/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-84332343/5000000000) (0) hM hr10 (by norm_num)
  have u2 := imul_px (-50997787/62500000) (4414858371/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-4164155303/5000000000) (4414858371/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (651843747/312500000) (14771795249/5000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (-6301119/2500000000) (46583509/10000000000) hM hi10 (by norm_num)
  have hYI := isub (4162483279/2000000000) (14784397487/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-74925819863/156250000) (-942515761853/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4070339037/250000000) (218952105979/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-647031800443/10000000000) (-452817075121/10000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-50997787/62500000) (4414858371/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-655191446363/10000000000) (-1793608867/40000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1955531241/1250000000) (14771795249/5000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (-96689458263/10000000000) (178703749321/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-163059499393/10000000000) (126233048761/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-138557638557/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (2009636117/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (68828942799/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (54917353669/2500000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_zero
  have hdI : (68828942799/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (7/8) (1) (128919/5888) (69915/524288) (0) (68828942799/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (128919/5888) ≤ t) (h4 : t ≤ (44937/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (128919/5888) ≤ t ∧ t ≤ (44937/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp58 rp59 h1 h2
  have hx2r : (44679920685243762933/2944000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (15573977426431098729/1024000000000000000) := imul_nn (44679920685243762933/2944000000000000000) (15573977426431098729/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1368513/524288) (1385535/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5379/2048) (8511/524288) (by norm_num) hx2
  have hc2r : (-8782271071/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-431058879/500000000) := cos_encl2 _ (5379/2048) (isub (-8782271071/10000000000) (-431058879/500000000) (imul_py (-2175574411/2500000000) (-8701151007/10000000000) pt57.1 hd2.1 (by norm_num)) (imul_px (-79973427/10000000000) (79973427/10000000000) pt57.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2392271691/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2533864517/5000000000) := sin_encl2 _ (5379/2048) (iadd (2392271691/5000000000) (2533864517/5000000000) (imul_nn (2462905823/5000000000) (492646077/1000000000) pt57.2 hd2.1 (by norm_num)) (imul_nx (-17658533/1250000000) (17658533/1250000000) pt57.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8782271071/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-431058879/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2392271691/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2533864517/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6210004893/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1193093027/2000000000) := imul_px (-6210004893/10000000000) (-1193093027/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1655343859/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3583426411/10000000000) := imul_nn (1655343859/5000000000) (3583426411/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3789995107/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (806906973/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1655343859/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3583426411/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp61 rp62 h1 h2
  have hx3r : (70815998821341960291/2944000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (49368340415918808063/2048000000000000000) := imul_nn (70815998821341960291/2944000000000000000) (49368340415918808063/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5457617/1048576) (5511471/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1339/256) (26927/1048576) (by norm_num) hx3
  have hc3r : (1181849571/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2587612549/5000000000) := cos_encl2 _ (1339/256) (isub (1181849571/2500000000) (2587612549/5000000000) (imul_nn (4950495281/10000000000) (4952128101/10000000000) pt60.1 hd3.1 (by norm_num)) (imul_nx (-223096997/10000000000) (223096997/10000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4407442823/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8557683903/10000000000) := sin_encl2 _ (1339/256) (iadd (-4407442823/5000000000) (-8557683903/10000000000) (imul_py (-1737543407/2000000000) (-4342426257/5000000000) pt60.2 hd3.1 (by norm_num)) (imul_px (-127168611/10000000000) (127168611/10000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1181849571/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2587612549/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4407442823/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8557683903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1318625359/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (746979619/2500000000) := imul_nn (1318625359/5000000000) (746979619/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-2544639043/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-298377097/625000000) := imul_px (-2544639043/5000000000) (-298377097/625000000) hp3 hs3 (by norm_num)
  have hS3 : (257089833/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7022453341/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-55580949/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1190607141/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4r : (89359841370547473201/2944000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3114795485284224543/102400000000000000) := imul_nn (89359841370547473201/2944000000000000000) (3114795485284224543/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1368513/262144) (1385535/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (5379/1024) (8511/262144) (by norm_num) hx4
  have hc4r : (2432451819/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (135609447/250000000) := cos_encl2 _ (5379/1024) (isub (2432451819/5000000000) (135609447/250000000) (imul_nn (5143284661/10000000000) (5145996857/10000000000) pt63.1 hd4.1 (by norm_num)) (imul_nx (-278381023/10000000000) (278381023/10000000000) pt63.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-8741380097/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8402712001/10000000000) := sin_encl2 _ (5379/1024) (iadd (-8741380097/10000000000) (-8402712001/10000000000) (imul_py (-8574305591/10000000000) (-8569786507/10000000000) pt63.2 hd4.1 (by norm_num)) (imul_px (-83537253/5000000000) (83537253/5000000000) pt63.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2432451819/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (135609447/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-8741380097/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8402712001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (465864621/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2712189587/10000000000) := imul_nn (465864621/2000000000) (2712189587/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4370691091/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-502903877/1250000000) := imul_px (-4370691091/10000000000) (-502903877/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (875656893/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (608415183/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-6149281459/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5213838157/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp67 rp68 h1 h2
  have hx5r : (207487126232971456473/5888000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7232331147109114563/204800000000000000) := imul_nn (207487126232971456473/5888000000000000000) (7232331147109114563/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (501095/131072) (511001/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7907/2048) (4953/131072) (by norm_num) hx5
  have hc5r : (-7771975993/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7268690859/10000000000) := cos_encl2 _ (7907/2048) (isub (-7771975993/10000000000) (-7268690859/10000000000) (imul_py (-3761509537/5000000000) (-3758823889/5000000000) pt66.1 hd5.1 (by norm_num)) (imul_nx (-248956919/10000000000) (248956919/10000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-6872467973/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1259839711/2000000000) := sin_encl2 _ (7907/2048) (iadd (-6872467973/10000000000) (-1259839711/2000000000) (imul_py (-1317637037/2000000000) (-6583481343/10000000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-71070697/2500000000) (71070697/2500000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-7771975993/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7268690859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-6872467973/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1259839711/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3475734677/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-309120787/1000000000) := imul_px (-3475734677/10000000000) (-309120787/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-614692461/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2678904981/10000000000) := imul_px (-614692461/2000000000) (-2678904981/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (5280834253/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3321717529/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2305685941/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3946371569/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp70 rp71 h1 h2
  have hx6r : (230991839013291212199/5888000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (16103259053748220293/409600000000000000) := imul_nn (230991839013291212199/5888000000000000000) (16103259053748220293/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1606245/1048576) (1694107/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3223/2048) (43931/1048576) (by norm_num) hx6
  have hc6r : (-448298239/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (77928247/2000000000) := cos_encl2 _ (3223/2048) (isub (-448298239/10000000000) (77928247/2000000000) (imul_py (-14670689/5000000000) (-14657813/5000000000) pt69.1 hd6.1 (by norm_num)) (imul_px (-418956861/10000000000) (418956861/10000000000) pt69.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (998995139/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000593119/5000000000) := sin_encl2 _ (3223/2048) (iadd (998995139/1000000000) (5000593119/5000000000) (imul_nn (9991180673/10000000000) (1999991391/2000000000) pt69.2 hd6.1 (by norm_num)) (imul_nx (-1229283/10000000000) (1229283/10000000000) pt69.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-448298239/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (77928247/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (998995139/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000593119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3660341/200000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (159070421/10000000000) := imul_px (-3660341/200000000) (159070421/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1928148037/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2041484263/5000000000) := imul_nn (1928148037/5000000000) (2041484263/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (5097817203/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6802505479/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-536644769/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-952443653/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp73 rp74 h1 h2
  have hx7r : (250864790505941486301/5888000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (21860841092034659787/512000000000000000) := imul_nn (250864790505941486301/5888000000000000000) (21860841092034659787/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2572679/524288) (2620537/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (10143/2048) (23929/524288) (by norm_num) hx7
  have hc7r : (1933653329/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1411366757/5000000000) := cos_encl2 _ (10143/2048) (isub (1933653329/10000000000) (1411366757/5000000000) (imul_nn (1188477137/5000000000) (2379432569/10000000000) pt72.1 hd7.1 (by norm_num)) (imul_nx (-88660189/2000000000) (88660189/2000000000) pt72.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9821390123/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4797037339/5000000000) := sin_encl2 _ (10143/2048) (iadd (-9821390123/10000000000) (-4797037339/5000000000) (imul_py (-971279057/1000000000) (-9702674231/10000000000) pt72.2 hd7.1 (by norm_num)) (imul_px (-108599553/10000000000) (108599553/10000000000) pt72.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1933653329/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1411366757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9821390123/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4797037339/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (343866663/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1066893389/10000000000) := imul_nn (343866663/5000000000) (1066893389/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-742427589/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-3412279127/10000000000) := imul_px (-742427589/2000000000) (-3412279127/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5785550529/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1967349717/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1815717127/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-7222053739/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp76 rp77 h1 h2
  have hx8r : (268079524111702238019/5888000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (93443864558506829199/2048000000000000000) := imul_nn (268079524111702238019/5888000000000000000) (93443864558506829199/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (202835/131072) (215597/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (3269/2048) (6381/131072) (by norm_num) hx8
  have hc8r : (-740598193/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2330521/100000000) := cos_encl2 _ (3269/2048) (isub (-740598193/10000000000) (2330521/100000000) (imul_py (-507847/20000000) (-253622593/10000000000) pt75.1 hd8.1 (by norm_num)) (imul_px (-486674693/10000000000) (486674693/10000000000) pt75.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2493141847/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (625571089/625000000) := sin_encl2 _ (3269/2048) (iadd (2493141847/2500000000) (625571089/625000000) (imul_nn (9984929189/10000000000) (9996775623/10000000000) pt75.2 hd8.1 (by norm_num)) (imul_nx (-12361801/10000000000) (12361801/10000000000) pt75.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-740598193/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2330521/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2493141847/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (625571089/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-261841109/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (41198197/5000000000) := imul_px (-261841109/10000000000) (41198197/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (3304001533/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (707753181/2000000000) := imul_nn (3304001533/10000000000) (707753181/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (276185471/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3975897631/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2887292051/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1841643917/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp79 rp80 h1 h2
  have hx9r : (70815998821371869499/1472000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (98736680831797757007/2048000000000000000) := imul_nn (70815998821371869499/1472000000000000000) (98736680831797757007/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1081709/262144) (1108627/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2139/512) (13459/262144) (by norm_num) hx9
  have hc9r : (-1107441673/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323476689/5000000000) := cos_encl2 _ (2139/512) (isub (-1107441673/2000000000) (-2323476689/5000000000) (imul_py (-5095438769/10000000000) (-2544361487/5000000000) pt78.1 hd9.1 (by norm_num)) (imul_nx (-110442399/2500000000) (110442399/2500000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1773211363/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4165748001/5000000000) := sin_encl2 _ (2139/512) (iadd (-1773211363/2000000000) (-4165748001/5000000000) (imul_py (-1075555843/1250000000) (-8593106073/10000000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-261610071/10000000000) (261610071/10000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1107441673/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2323476689/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1773211363/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4165748001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-922868501/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-723097297/5000000000) := imul_px (-922868501/5000000000) (-723097297/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2955353681/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-103714959/400000000) := imul_px (-2955353681/10000000000) (-103714959/400000000) hp9 hs9 (by norm_num)
  have hS9 : (1838986209/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1626400167/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-8729937783/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-6276161809/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp82 rp83 h1 h2
  have hx10r : (29684696760357874809/588800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51735633161956764453/1024000000000000000) := imul_nn (29684696760357874809/588800000000000000) (51735633161956764453/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (156887/1048576) (270121/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (417/2048) (56617/1048576) (by norm_num) hx10
  have hc10r : (9669966359/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9902604577/10000000000) := cos_encl2 _ (417/2048) (isub (9669966359/10000000000) (9902604577/10000000000) (imul_nn (9779147601/10000000000) (1958684667/2000000000) pt81.1 hd10.1 (by norm_num)) (imul_px (-54590621/5000000000) (54590621/5000000000) pt81.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (372589349/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (102035227/400000000) := sin_encl2 _ (417/2048) (iadd (372589349/2500000000) (102035227/400000000) (imul_nn (2019145247/10000000000) (252761603/1250000000) pt81.2 hd10.1 (by norm_num)) (imul_px (-528787851/10000000000) (528787851/10000000000) pt81.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9669966359/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9902604577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (372589349/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (102035227/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2845605581/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1565739989/5000000000) := imul_nn (2845605581/10000000000) (1565739989/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (438571259/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (100832459/1250000000) := imul_nn (438571259/10000000000) (100832459/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (6523577999/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4818540323/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-2072841631/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-5469502137/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11r : (154567130336886196923/2944000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (107754219873780481431/2048000000000000000) := imul_nn (154567130336886196923/2944000000000000000) (107754219873780481431/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2345595/1048576) (2463109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (587/256) (58757/1048576) (by norm_num) hx11
  have hc11r : (-7030634531/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-772414357/1250000000) := cos_encl2 _ (587/256) (isub (-7030634531/10000000000) (-772414357/1250000000) (imul_py (-132203271/200000000) (-6599785837/10000000000) pt84.1 hd11.1 (by norm_num)) (imul_px (-420470981/10000000000) (420470981/10000000000) pt84.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (712153359/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (492132233/625000000) := sin_encl2 _ (587/256) (iadd (712153359/1000000000) (492132233/625000000) (imul_nn (7491934381/10000000000) (7503714937/10000000000) pt84.2 hd11.1 (by norm_num)) (imul_nx (-370400791/10000000000) (370400791/10000000000) pt84.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-7030634531/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-772414357/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (712153359/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (492132233/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-66244279/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1728622751/10000000000) := imul_px (-66244279/312500000) (-1728622751/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (996101127/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2374136181/10000000000) := imul_nn (996101127/5000000000) (2374136181/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4403761071/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1581691579/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-629916427/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-773841489/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp88 rp89 h1 h2
  have hx12r : (320351680383898374897/5888000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (111664250121563484741/2048000000000000000) := imul_nn (320351680383898374897/5888000000000000000) (111664250121563484741/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (4343271/1048576) (4465177/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (4301/1024) (60953/1048576) (by norm_num) hx12
  have hc12r : (-168987577/312500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4385929061/10000000000) := cos_encl2 _ (4301/1024) (isub (-168987577/312500000) (-4385929061/10000000000) (imul_py (-153153307/312500000) (-4892625701/10000000000) pt87.1 hd12.1 (by norm_num)) (imul_nx (-1583427/31250000) (1583427/31250000) pt87.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-281300043/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8417101857/10000000000) := sin_encl2 _ (4301/1024) (iadd (-281300043/312500000) (-8417101857/10000000000) (imul_py (-8716715099/10000000000) (-4350994067/5000000000) pt87.2 hd12.1 (by norm_num)) (imul_nx (-284886277/10000000000) (284886277/10000000000) pt87.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-168987577/312500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4385929061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-281300043/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8417101857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1561041309/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-292877707/2500000000) := imul_px (-1561041309/10000000000) (-292877707/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-649635013/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1124131949/5000000000) := imul_px (-649635013/2500000000) (-1124131949/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1421359881/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (6736947067/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-4448852161/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2671814927/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp91 rp92 h1 h2
  have hx13r : (330670706214462962481/5888000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (11526112927628921691/204800000000000000) := imul_nn (330670706214462962481/5888000000000000000) (11526112927628921691/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (6180955/1048576) (6306725/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (12195/2048) (62885/1048576) (by norm_num) hx13
  have hc13r : (289200221/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4829251403/5000000000) := cos_encl2 _ (12195/2048) (isub (289200221/312500000) (4829251403/5000000000) (imul_nn (1180993059/1250000000) (4732482703/5000000000) pt90.1 hd13.1 (by norm_num)) (imul_nx (-967687/50000000) (967687/50000000) pt90.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-948692671/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663426271/2500000000) := sin_encl2 _ (12195/2048) (iadd (-948692671/2500000000) (-663426271/2500000000) (imul_py (-1613569791/5000000000) (-1610668093/5000000000) pt90.2 hd13.1 (by norm_num)) (imul_px (-283815551/5000000000) (283815551/5000000000) pt90.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (289200221/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (4829251403/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-948692671/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-663426271/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (2369005039/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1339394069/5000000000) := imul_nn (2369005039/10000000000) (1339394069/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1052480587/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-339656591/5000000000) := imul_px (-1052480587/10000000000) (-339656591/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (5211724801/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1883147041/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-9950184909/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-1505735759/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-4707867603/10000000000) (-610749/2500000) hM hS13 (by norm_num)
  have e2 := imul_px (-341134231/15625000) (-131873606191/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (30797065507/10000000000) (17412122897/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-12014794371/625000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-99492356397/10000000000) := iadd (-12014794371/625000000) (-99492356397/10000000000) (iadd (-223033775443/10000000000) (-134316602191/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (22822362419/2000000000) (206599068803/10000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (705813637/2500000000) (995018491/2000000000) hM hI13 (by norm_num)
  have f3 := icmul (-13682247631/10000000000) (-4415535683/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (58983895503/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (108729030943/5000000000) := isub (58983895503/5000000000) (108729030943/5000000000) (isub (2728417991/250000000) (40755162851/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1339394069/10000000000) (-138808889/1250000000) hM hr13 (by norm_num)
  have u2 := imul_px (-23093418037/10000000000) (-14873705181/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-12216406053/5000000000) (-15984176293/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12967466059/2500000000) (14694421699/2500000000) hT hr13 (by norm_num)
  have v2 := imul_nx (159214027/5000000000) (263120147/5000000000) hM hi13 (by norm_num)
  have hYI := isub (25671811971/5000000000) (29229629371/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-963424721241/2000000000) (-4796346221231/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (13713684083/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-1290405357559/10000000000) (-71016052293/625000000) hw hr13 (by norm_num)
  have g2 := imul_px (-360834657/2500000000) (0) hwi hi13 (by norm_num)
  have hZ := iadd (-1291848696187/10000000000) (-71016052293/625000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (146944217/400000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (325822121351/10000000000) (63374113509/1250000000) hw hi13 (by norm_num)
  have hZI := isub (-63374113509/1250000000) (-161074257963/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-24065712897/1250000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-18911929603/2000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10686025887/1250000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (94860597663/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18911929603/2000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (18911929603/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (10686025887/1250000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (1/2) (17/32) (44937/2048) (4653165/16777216) (18911929603/2000000000) (10686025887/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (128919/5888) ≤ t) (h4 : t ≤ (44937/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (128919/5888) ≤ t ∧ t ≤ (44937/2048) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp93 rp94 h1 h2
  have hx2r : (44679920685243762933/2944000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (15573977426431098729/1024000000000000000) := imul_nn (44679920685243762933/2944000000000000000) (15573977426431098729/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1368513/524288) (1385535/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5379/2048) (8511/524288) (by norm_num) hx2
  have hc2r : (-8782271071/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-431058879/500000000) := cos_encl2 _ (5379/2048) (isub (-8782271071/10000000000) (-431058879/500000000) (imul_py (-2175574411/2500000000) (-8701151007/10000000000) pt57.1 hd2.1 (by norm_num)) (imul_px (-79973427/10000000000) (79973427/10000000000) pt57.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2392271691/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2533864517/5000000000) := sin_encl2 _ (5379/2048) (iadd (2392271691/5000000000) (2533864517/5000000000) (imul_nn (2462905823/5000000000) (492646077/1000000000) pt57.2 hd2.1 (by norm_num)) (imul_nx (-17658533/1250000000) (17658533/1250000000) pt57.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8782271071/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-431058879/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2392271691/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2533864517/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3038468583/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5837637281/10000000000) := imul_px (-3038468583/5000000000) (-5837637281/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (25917971/80000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1753320449/5000000000) := imul_nn (25917971/80000000) (1753320449/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1961531417/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4162362719/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (25917971/80000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1753320449/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp95 rp96 h1 h2
  have hx3r : (70815998821341960291/2944000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (49368340415918808063/2048000000000000000) := imul_nn (70815998821341960291/2944000000000000000) (49368340415918808063/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5457617/1048576) (5511471/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1339/256) (26927/1048576) (by norm_num) hx3
  have hc3r : (1181849571/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2587612549/5000000000) := cos_encl2 _ (1339/256) (isub (1181849571/2500000000) (2587612549/5000000000) (imul_nn (4950495281/10000000000) (4952128101/10000000000) pt60.1 hd3.1 (by norm_num)) (imul_nx (-223096997/10000000000) (223096997/10000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4407442823/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8557683903/10000000000) := sin_encl2 _ (1339/256) (iadd (-4407442823/5000000000) (-8557683903/10000000000) (imul_py (-1737543407/2000000000) (-4342426257/5000000000) pt60.2 hd3.1 (by norm_num)) (imul_px (-127168611/10000000000) (127168611/10000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1181849571/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2587612549/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4407442823/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8557683903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (12741231/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2887079231/10000000000) := imul_nn (12741231/50000000) (2887079231/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4917520067/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1153228699/2500000000) := imul_px (-4917520067/10000000000) (-1153228699/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (3235654517/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (140988839/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-419443423/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-553136949/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp97 rp98 h1 h2
  have hx4r : (89359841370547473201/2944000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3114795485284224543/102400000000000000) := imul_nn (89359841370547473201/2944000000000000000) (3114795485284224543/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1368513/262144) (1385535/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (5379/1024) (8511/262144) (by norm_num) hx4
  have hc4r : (2432451819/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (135609447/250000000) := cos_encl2 _ (5379/1024) (isub (2432451819/5000000000) (135609447/250000000) (imul_nn (5143284661/10000000000) (5145996857/10000000000) pt63.1 hd4.1 (by norm_num)) (imul_nx (-278381023/10000000000) (278381023/10000000000) pt63.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-8741380097/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8402712001/10000000000) := sin_encl2 _ (5379/1024) (iadd (-8741380097/10000000000) (-8402712001/10000000000) (imul_py (-8574305591/10000000000) (-8569786507/10000000000) pt63.2 hd4.1 (by norm_num)) (imul_px (-83537253/5000000000) (83537253/5000000000) pt63.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2432451819/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (135609447/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-8741380097/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8402712001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2230567441/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1298600911/5000000000) := imul_nn (2230567441/10000000000) (1298600911/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4185388411/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-385265921/1000000000) := imul_px (-4185388411/10000000000) (-385265921/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (348075059/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2411660943/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5863162103/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1239733277/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp99 rp100 h1 h2
  have hx5r : (207487126232971456473/5888000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7232331147109114563/204800000000000000) := imul_nn (207487126232971456473/5888000000000000000) (7232331147109114563/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (501095/131072) (511001/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7907/2048) (4953/131072) (by norm_num) hx5
  have hc5r : (-7771975993/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7268690859/10000000000) := cos_encl2 _ (7907/2048) (isub (-7771975993/10000000000) (-7268690859/10000000000) (imul_py (-3761509537/5000000000) (-3758823889/5000000000) pt66.1 hd5.1 (by norm_num)) (imul_nx (-248956919/10000000000) (248956919/10000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-6872467973/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1259839711/2000000000) := sin_encl2 _ (7907/2048) (iadd (-6872467973/10000000000) (-1259839711/2000000000) (imul_py (-1317637037/2000000000) (-6583481343/10000000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-71070697/2500000000) (71070697/2500000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-7771975993/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7268690859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-6872467973/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1259839711/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-826311459/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1469790347/5000000000) := imul_px (-826311459/2500000000) (-1469790347/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1461352697/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2547501719/10000000000) := imul_px (-1461352697/5000000000) (-2547501719/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (5396630639/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3353531539/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-8785867497/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7506434827/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp101 rp102 h1 h2
  have hx6r : (230991839013291212199/5888000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (16103259053748220293/409600000000000000) := imul_nn (230991839013291212199/5888000000000000000) (16103259053748220293/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1606245/1048576) (1694107/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3223/2048) (43931/1048576) (by norm_num) hx6
  have hc6r : (-448298239/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (77928247/2000000000) := cos_encl2 _ (3223/2048) (isub (-448298239/10000000000) (77928247/2000000000) (imul_py (-14670689/5000000000) (-14657813/5000000000) pt69.1 hd6.1 (by norm_num)) (imul_px (-418956861/10000000000) (418956861/10000000000) pt69.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (998995139/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000593119/5000000000) := sin_encl2 _ (3223/2048) (iadd (998995139/1000000000) (5000593119/5000000000) (imul_nn (9991180673/10000000000) (1999991391/2000000000) pt69.2 hd6.1 (by norm_num)) (imul_nx (-1229283/10000000000) (1229283/10000000000) pt69.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-448298239/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (77928247/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (998995139/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000593119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1730511/100000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (150408453/10000000000) := imul_px (-1730511/100000000) (150408453/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (455788269/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3860635903/10000000000) := imul_nn (455788269/1250000000) (3860635903/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (5223579539/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6857471531/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1027912269/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-911449731/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7r : (250864790505941486301/5888000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (21860841092034659787/512000000000000000) := imul_nn (250864790505941486301/5888000000000000000) (21860841092034659787/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2572679/524288) (2620537/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (10143/2048) (23929/524288) (by norm_num) hx7
  have hc7r : (1933653329/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1411366757/5000000000) := cos_encl2 _ (10143/2048) (isub (1933653329/10000000000) (1411366757/5000000000) (imul_nn (1188477137/5000000000) (2379432569/10000000000) pt72.1 hd7.1 (by norm_num)) (imul_nx (-88660189/2000000000) (88660189/2000000000) pt72.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9821390123/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4797037339/5000000000) := sin_encl2 _ (10143/2048) (iadd (-9821390123/10000000000) (-4797037339/5000000000) (imul_py (-971279057/1000000000) (-9702674231/10000000000) pt72.2 hd7.1 (by norm_num)) (imul_px (-108599553/10000000000) (108599553/10000000000) pt72.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1933653329/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1411366757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9821390123/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4797037339/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (647158709/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1003949109/10000000000) := imul_nn (647158709/10000000000) (1003949109/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3493130263/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-80274071/250000000) := imul_px (-3493130263/10000000000) (-80274071/250000000) hp7 hs7 (by norm_num)
  have hS7 : (733842281/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (49133879/62500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1079086451/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1714190441/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp105 rp106 h1 h2
  have hx8r : (268079524111702238019/5888000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (93443864558506829199/2048000000000000000) := imul_nn (268079524111702238019/5888000000000000000) (93443864558506829199/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (202835/131072) (215597/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (3269/2048) (6381/131072) (by norm_num) hx8
  have hc8r : (-740598193/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2330521/100000000) := cos_encl2 _ (3269/2048) (isub (-740598193/10000000000) (2330521/100000000) (imul_py (-507847/20000000) (-253622593/10000000000) pt75.1 hd8.1 (by norm_num)) (imul_px (-486674693/10000000000) (486674693/10000000000) pt75.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2493141847/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (625571089/625000000) := sin_encl2 _ (3269/2048) (iadd (2493141847/2500000000) (625571089/625000000) (imul_nn (9984929189/10000000000) (9996775623/10000000000) pt75.2 hd8.1 (by norm_num)) (imul_nx (-12361801/10000000000) (12361801/10000000000) pt75.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-740598193/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2330521/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2493141847/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (625571089/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-245367083/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (77212333/10000000000) := imul_px (-245367083/10000000000) (77212333/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1548063189/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (6632241/20000000) := imul_nn (1548063189/5000000000) (6632241/20000000) hp8 hs8 (by norm_num)
  have hS8 : (1125074233/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7938632973/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-553656523/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-221290079/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp107 rp108 h1 h2
  have hx9r : (70815998821371869499/1472000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (98736680831797757007/2048000000000000000) := imul_nn (70815998821371869499/1472000000000000000) (98736680831797757007/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1081709/262144) (1108627/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2139/512) (13459/262144) (by norm_num) hx9
  have hc9r : (-1107441673/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323476689/5000000000) := cos_encl2 _ (2139/512) (isub (-1107441673/2000000000) (-2323476689/5000000000) (imul_py (-5095438769/10000000000) (-2544361487/5000000000) pt78.1 hd9.1 (by norm_num)) (imul_nx (-110442399/2500000000) (110442399/2500000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1773211363/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4165748001/5000000000) := sin_encl2 _ (2139/512) (iadd (-1773211363/2000000000) (-4165748001/5000000000) (imul_py (-1075555843/1250000000) (-8593106073/10000000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-261610071/10000000000) (261610071/10000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1107441673/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2323476689/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1773211363/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4165748001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1723255609/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1350226561/10000000000) := imul_px (-1723255609/10000000000) (-1350226561/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-689809789/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1210406721/5000000000) := imul_px (-689809789/2500000000) (-1210406721/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (975528889/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1647101603/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4147902193/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2980727353/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp109 rp110 h1 h2
  have hx10r : (29684696760357874809/588800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51735633161956764453/1024000000000000000) := imul_nn (29684696760357874809/588800000000000000) (51735633161956764453/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (156887/1048576) (270121/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (417/2048) (56617/1048576) (by norm_num) hx10
  have hc10r : (9669966359/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9902604577/10000000000) := cos_encl2 _ (417/2048) (isub (9669966359/10000000000) (9902604577/10000000000) (imul_nn (9779147601/10000000000) (1958684667/2000000000) pt81.1 hd10.1 (by norm_num)) (imul_px (-54590621/5000000000) (54590621/5000000000) pt81.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (372589349/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (102035227/400000000) := sin_encl2 _ (417/2048) (iadd (372589349/2500000000) (102035227/400000000) (imul_nn (2019145247/10000000000) (252761603/1250000000) pt81.2 hd10.1 (by norm_num)) (imul_px (-528787851/10000000000) (528787851/10000000000) pt81.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9669966359/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9902604577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (372589349/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (102035227/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2648040977/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2914067573/10000000000) := imul_nn (2648040977/10000000000) (2914067573/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (408122149/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (750654901/10000000000) := imul_nn (408122149/10000000000) (750654901/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (6550156533/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1900494797/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7887682237/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1042159961/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp111 rp112 h1 h2
  have hx11r : (154567130336886196923/2944000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (107754219873780481431/2048000000000000000) := imul_nn (154567130336886196923/2944000000000000000) (107754219873780481431/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2345595/1048576) (2463109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (587/256) (58757/1048576) (by norm_num) hx11
  have hc11r : (-7030634531/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-772414357/1250000000) := cos_encl2 _ (587/256) (isub (-7030634531/10000000000) (-772414357/1250000000) (imul_py (-132203271/200000000) (-6599785837/10000000000) pt84.1 hd11.1 (by norm_num)) (imul_px (-420470981/10000000000) (420470981/10000000000) pt84.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (712153359/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (492132233/625000000) := sin_encl2 _ (587/256) (iadd (712153359/1000000000) (492132233/625000000) (imul_nn (7491934381/10000000000) (7503714937/10000000000) pt84.2 hd11.1 (by norm_num)) (imul_nx (-370400791/10000000000) (370400791/10000000000) pt84.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-7030634531/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-772414357/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (712153359/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (492132233/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-15365437/78125000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-400956019/2500000000) := imul_px (-15365437/78125000) (-400956019/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (924187171/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2202734513/10000000000) := imul_nn (924187171/5000000000) (2202734513/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4583380597/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7898649909/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1207861579/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-752016323/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp113 rp114 h1 h2
  have hx12r : (320351680383898374897/5888000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (111664250121563484741/2048000000000000000) := imul_nn (320351680383898374897/5888000000000000000) (111664250121563484741/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (4343271/1048576) (4465177/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (4301/1024) (60953/1048576) (by norm_num) hx12
  have hc12r : (-168987577/312500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4385929061/10000000000) := cos_encl2 _ (4301/1024) (isub (-168987577/312500000) (-4385929061/10000000000) (imul_py (-153153307/312500000) (-4892625701/10000000000) pt87.1 hd12.1 (by norm_num)) (imul_nx (-1583427/31250000) (1583427/31250000) pt87.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-281300043/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8417101857/10000000000) := sin_encl2 _ (4301/1024) (iadd (-281300043/312500000) (-8417101857/10000000000) (imul_py (-8716715099/10000000000) (-4350994067/5000000000) pt87.2 hd12.1 (by norm_num)) (imul_nx (-284886277/10000000000) (284886277/10000000000) pt87.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-168987577/312500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4385929061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-281300043/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8417101857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1444408203/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1354977/12500000) := imul_px (-1444408203/10000000000) (-1354977/12500000) hp12 hc12 (by norm_num)
  have hi12 : (-601097573/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2080285251/10000000000) := imul_px (-601097573/2500000000) (-2080285251/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1569486197/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (6814668309/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-8443698187/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-5088350543/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-319437577/1000000000) (-686650211/5000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-185270735073/10000000000) (-55705253367/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-4333224609/2500000000) (-4064931/3125000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-205798009279/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-31447896589/2500000000) := iadd (-205798009279/10000000000) (-31447896589/2500000000) (iadd (-188465110843/10000000000) (-28195951789/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (68728461627/10000000000) (74763366651/5000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (1113076681/5000000000) (1978991763/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (-1803292719/625000000) (-6240855753/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (89733901113/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (44038315861/2500000000) := isub (89733901113/10000000000) (44038315861/2500000000) (isub (64770478101/10000000000) (7365028997/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (9484839/200000000) (338533173/5000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-263784391/50000000) (-22774141837/5000000000) hT hi12 (by norm_num)
  have hY := iadd (-41826109/8000000) (-2804451083/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-31693052451/10000000000) (-2966750677/1250000000) hT hr12 (by norm_num)
  have v2 := imul_nx (910124797/10000000000) (22541159/200000000) hM hi12 (by norm_num)
  have hYI := isub (-32820110401/10000000000) (-24644130213/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-963420814991/2000000000) (-4796326689981/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (13684506623/10000000000) (5485473633/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (32494561747/625000000) (695786464057/10000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-412163111/625000000) (-2846767729/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (8020599659/156250000) (86617462041/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3961631557/10000000000) (-741687669/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (498886383607/5000000000) (579109913669/5000000000) hw hi12 (by norm_num)
  have hZI := isub (-232436291779/2000000000) (-124907017819/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-22474711207/1250000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-47419093503/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (93985261643/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (92812019939/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (47419093503/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (47419093503/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (93985261643/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (17/32) (9/16) (44937/2048) (4481311/16777216) (47419093503/5000000000) (93985261643/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (44937/2048) ≤ t) (h4 : t ≤ (517875/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (44937/2048) ≤ t ∧ t ≤ (517875/23552) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp58 rp59 h1 h2
  have hx2r : (15573977426390206059/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1435854384531767631/94208000000000000) := imul_nn (15573977426390206059/1024000000000000000) (1435854384531767631/94208000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (692697/262144) (701223/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (5445/2048) (4263/262144) (by norm_num) hx2
  have hc2r : (-1116503439/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1097478817/1250000000) := cos_encl2 _ (5445/2048) (isub (-1116503439/1250000000) (-1097478817/1250000000) (imul_py (-8856514561/10000000000) (-8855343487/10000000000) pt115.1 hd2.1 (by norm_num)) (imul_px (-75512951/10000000000) (75512951/10000000000) pt115.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4498867081/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196882831/2500000000) := sin_encl2 _ (5445/2048) (iadd (4498867081/10000000000) (1196882831/2500000000) (imul_nn (4642892203/10000000000) (2321753101/5000000000) pt115.2 hd2.1 (by norm_num)) (imul_nx (-72012561/5000000000) (72012561/5000000000) pt115.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1116503439/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1097478817/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4498867081/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1196882831/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6315898713/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-379702863/625000000) := imul_px (-6315898713/10000000000) (-379702863/625000000) hp2 hc2 (by norm_num)
  have hi2 : (3113012633/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3385296663/10000000000) := imul_nn (3113012633/10000000000) (3385296663/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3684101287/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (245297137/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3113012633/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3385296663/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp61 rp62 h1 h2
  have hx3r : (24684170207918488893/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4551550711955662857/188416000000000000) := imul_nn (24684170207918488893/1024000000000000000) (4551550711955662857/188416000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1377849/262144) (1391303/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (10817/2048) (6727/262144) (by norm_num) hx3
  have hc3r : (2586465961/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5606975319/10000000000) := cos_encl2 _ (10817/2048) (isub (2586465961/5000000000) (5606975319/10000000000) (imul_nn (2694533069/5000000000) (5390841103/10000000000) pt116.1 hd3.1 (by norm_num)) (imul_nx (-27016777/1250000000) (27016777/1250000000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-8560856251/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8281409289/10000000000) := sin_encl2 _ (10817/2048) (iadd (-8560856251/10000000000) (-8281409289/10000000000) (imul_py (-8422519351/10000000000) (-8419746189/10000000000) pt116.2 hd3.1 (by norm_num)) (imul_px (-1383369/100000000) (1383369/100000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2586465961/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5606975319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-8560856251/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8281409289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (577159681/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (647437931/2000000000) := imul_nn (577159681/2000000000) (647437931/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-617826763/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-184796383/400000000) := imul_px (-617826763/1250000000) (-184796383/400000000) hp3 hs3 (by norm_num)
  have hS3 : (1642474923/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7161943847/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1829601471/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-77163307/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4r : (31147954852801307823/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (287170876906169577/9420800000000000) := imul_nn (31147954852801307823/1024000000000000000) (287170876906169577/9420800000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (692697/131072) (701223/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (5445/1024) (4263/131072) (by norm_num) hx4
  have hc4r : (1083409841/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5955082651/10000000000) := cos_encl2 _ (5445/1024) (isub (1083409841/2000000000) (5955082651/10000000000) (imul_nn (177642557/312500000) (355473127/625000000) pt117.1 hd4.1 (by norm_num)) (imul_nx (-267512619/10000000000) (267512619/10000000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1682007841/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8035722603/10000000000) := sin_encl2 _ (5445/1024) (iadd (-1682007841/2000000000) (-8035722603/10000000000) (imul_py (-8225056057/10000000000) (-8220705751/10000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-46245787/2500000000) (46245787/2500000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1083409841/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5955082651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1682007841/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8035722603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (324211403/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (744385509/2500000000) := imul_nn (324211403/1250000000) (744385509/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-2102510303/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1923757973/5000000000) := imul_px (-2102510303/5000000000) (-1923757973/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2290897729/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10139485883/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-6034622077/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2541064429/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp67 rp68 h1 h2
  have hx5r : (72323311471009225479/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (666790127121816357/18841600000000000) := imul_nn (72323311471009225479/2048000000000000000) (666790127121816357/18841600000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4087099/1048576) (4166341/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2015/512) (39621/1048576) (by norm_num) hx5
  have hc5r : (-909971193/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6735844509/10000000000) := cos_encl2 _ (2015/512) (isub (-909971193/1250000000) (-6735844509/10000000000) (imul_py (-7010309263/10000000000) (-700530479/1000000000) pt118.1 hd5.1 (by norm_num)) (imul_nx (-269460281/10000000000) (269460281/10000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-7396196971/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428833101/625000000) := sin_encl2 _ (2015/512) (iadd (-7396196971/10000000000) (-428833101/625000000) (imul_py (-7131308719/10000000000) (-1781554467/2500000000) pt118.2 hd5.1 (by norm_num)) (imul_nx (-66222063/2500000000) (66222063/2500000000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-909971193/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6735844509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-7396196971/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-428833101/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-130224527/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-44759383/156250000) := imul_px (-130224527/400000000) (-44759383/156250000) hp5 hc5 (by norm_num)
  have hi5 : (-826920281/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-364745807/1250000000) := imul_px (-826920281/2500000000) (-364745807/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (5907977741/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7274885371/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-9342303201/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4000047657/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp70 rp71 h1 h2
  have hx6r : (80516295268659136377/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1484651896203103827/37683200000000000) := imul_nn (80516295268659136377/2048000000000000000) (1484651896203103827/37683200000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (846889/524288) (890839/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1697/1024) (21975/524288) (by norm_num) hx6
  have hc6r : (-1280801987/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-444893113/10000000000) := cos_encl2 _ (1697/1024) (isub (-1280801987/10000000000) (-444893113/10000000000) (imul_py (-215806669/2500000000) (-107808553/1250000000) pt119.1 hd6.1 (by norm_num)) (imul_px (-417575311/10000000000) (417575311/10000000000) pt119.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9917739923/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998853589/10000000000) := sin_encl2 _ (1697/1024) (iadd (9917739923/10000000000) (9998853589/10000000000) (imul_nn (4976960597/5000000000) (4981336159/5000000000) pt119.2 hd6.1 (by norm_num)) (imul_nx (-36181271/10000000000) (36181271/10000000000) pt119.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1280801987/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-444893113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9917739923/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9998853589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-261442697/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-171736527/10000000000) := imul_px (-261442697/5000000000) (-171736527/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (59819081/156250000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (163280649/400000000) := imul_nn (59819081/156250000) (163280649/400000000) hp6 hs6 (by norm_num)
  have hS6 : (5385092347/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1775787211/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5513882017/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3918079089/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp73 rp74 h1 h2
  have hx7r : (87443364368056629123/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2015476436884963293/47104000000000000) := imul_nn (87443364368056629123/2048000000000000000) (2015476436884963293/47104000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2620307/524288) (2668141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (10329/2048) (23917/524288) (by norm_num) hx7
  have hc7r : (563148489/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3681940659/10000000000) := cos_encl2 _ (10329/2048) (isub (563148489/2000000000) (3681940659/10000000000) (imul_nn (405893807/1250000000) (406316581/1250000000) pt120.1 hd7.1 (by norm_num)) (imul_nx (-431408011/10000000000) (431408011/10000000000) pt120.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9605240081/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-145294283/156250000) := sin_encl2 _ (10329/2048) (iadd (-9605240081/10000000000) (-145294283/156250000) (imul_py (-1182119637/1250000000) (-9447117097/10000000000) pt120.2 hd7.1 (by norm_num)) (imul_px (-29656597/2000000000) (29656597/2000000000) pt120.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (563148489/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3681940659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9605240081/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-145294283/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1001461787/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1391643287/10000000000) := imul_nn (1001461787/10000000000) (1391643287/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1815220439/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-413409039/1250000000) := imul_px (-1815220439/5000000000) (-413409039/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (3193277067/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8494792131/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1828864579/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-7225351401/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp76 rp77 h1 h2
  have hx8r : (93443864558424774237/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (8615126307183251961/188416000000000000) := imul_nn (93443864558424774237/2048000000000000000) (8615126307183251961/188416000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (215559/131072) (228345/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (867/512) (6393/131072) (by norm_num) hx8
  have hc8r : (-1706652657/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92127709/1250000000) := cos_encl2 _ (867/512) (isub (-1706652657/10000000000) (-92127709/1250000000) (imul_py (-1222564277/10000000000) (-305277513/2500000000) pt121.1 hd8.1 (by norm_num)) (imul_px (-24204419/500000000) (24204419/500000000) pt121.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4926774801/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9984615701/10000000000) := sin_encl2 _ (867/512) (iadd (4926774801/5000000000) (9984615701/10000000000) (imul_nn (1239147479/1250000000) (9924985471/10000000000) pt121.2 hd8.1 (by norm_num)) (imul_nx (-5963023/1000000000) (5963023/1000000000) pt121.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1706652657/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-92127709/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4926774801/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9984615701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-301696539/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-30522741/1250000000) := imul_px (-301696539/5000000000) (-30522741/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (3264569867/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3530096163/10000000000) := imul_nn (3264569867/10000000000) (3530096163/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (180723783/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8250610203/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1469938257/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1847627619/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp79 rp80 h1 h2
  have hx9r : (24684170207928914277/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (9103101423907650873/188416000000000000) := imul_nn (24684170207928914277/512000000000000000) (9103101423907650873/188416000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2217197/524288) (2270995/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4383/1024) (26899/524288) (by norm_num) hx9
  have hc9r : (-2326913307/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-929129491/2500000000) := cos_encl2 _ (4383/1024) (isub (-2326913307/5000000000) (-929129491/2500000000) (imul_py (-2093964121/5000000000) (-261401021/625000000) pt122.1 hd9.1 (by norm_num)) (imul_nx (-116474593/2500000000) (116474593/2500000000) pt122.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-929568297/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8854001557/10000000000) := sin_encl2 _ (4383/1024) (iadd (-929568297/1000000000) (-8854001557/10000000000) (imul_py (-9080818083/10000000000) (-2267216611/2500000000) pt122.2 hd9.1 (by norm_num)) (imul_nx (-214864887/10000000000) (214864887/10000000000) pt122.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2326913307/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-929129491/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-929568297/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8854001557/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-775638139/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-578315269/5000000000) := imul_px (-775638139/5000000000) (-578315269/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-774640617/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1377742377/5000000000) := imul_px (-774640617/2500000000) (-1377742377/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2115942389/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1418795933/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1122289437/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-806342499/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp82 rp83 h1 h2
  have hx10r : (10347126632383138407/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (207382826962565829/4096000000000000) := imul_nn (10347126632383138407/204800000000000000) (207382826962565829/4096000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (33763/131072) (47901/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (319/1024) (7069/131072) (by norm_num) hx10
  have hc10r : (23348817/25000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1210498043/1250000000) := cos_encl2 _ (319/1024) (isub (23348817/25000000) (1210498043/1250000000) (imul_nn (594052117/625000000) (1189834659/1250000000) pt123.1 hd10.1 (by norm_num)) (imul_px (-2582923/156250000) (2582923/156250000) pt123.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2547270227/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3578454137/10000000000) := sin_encl2 _ (319/1024) (iadd (2547270227/10000000000) (3578454137/10000000000) (imul_nn (1530316669/5000000000) (1532545513/5000000000) pt123.2 hd10.1 (by norm_num)) (imul_px (-513363111/10000000000) (513363111/10000000000) pt123.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (23348817/25000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1210498043/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2547270227/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3578454137/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (687091573/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1531173079/5000000000) := imul_nn (687091573/2500000000) (1531173079/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (187397921/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (282901771/2500000000) := imul_nn (187397921/2500000000) (282901771/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (698025107/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (10156325823/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-2057180953/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1329783227/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11r : (53877109936849145829/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (9934480115207346609/188416000000000000) := imul_nn (53877109936849145829/1024000000000000000) (9934480115207346609/188416000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1231413/524288) (1290187/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4925/2048) (29387/524288) (by norm_num) hx11
  have hc11r : (-7782798043/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7017916963/10000000000) := cos_encl2 _ (4925/2048) (isub (-7782798043/10000000000) (-7017916963/10000000000) (imul_py (-3703087289/5000000000) (-1848635107/2500000000) pt124.1 hd11.1 (by norm_num)) (imul_px (-75324693/2000000000) (75324693/2000000000) pt124.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (3146794341/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3567197271/5000000000) := sin_encl2 _ (4925/2048) (iadd (3146794341/5000000000) (3567197271/5000000000) (imul_nn (6708714057/10000000000) (6719269167/10000000000) pt124.2 hd11.1 (by norm_num)) (imul_nx (-3321003/80000000) (3321003/80000000) pt124.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-7782798043/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7017916963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (3146794341/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3567197271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-586650713/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1963216183/10000000000) := imul_px (-586650713/2500000000) (-1963216183/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1760590103/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2151101761/10000000000) := imul_nn (1760590103/10000000000) (2151101761/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2316824109/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (204827741/250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-6468133709/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-3168031147/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp88 rp89 h1 h2
  have hx12r : (111664250121481250031/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (10294968250075383699/188416000000000000) := imul_nn (111664250121481250031/2048000000000000000) (10294968250075383699/188416000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (4464567/1048576) (4586569/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (8839/2048) (61001/1048576) (by norm_num) hx12
  have hc12r : (-1099569819/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1659248179/5000000000) := cos_encl2 _ (8839/2048) (isub (-1099569819/2500000000) (-1659248179/5000000000) (imul_py (-3861655107/10000000000) (-3855120527/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-536624169/10000000000) (536624169/10000000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9448947209/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1796806777/2000000000) := sin_encl2 _ (8839/2048) (iadd (-9448947209/10000000000) (-1796806777/2000000000) (imul_py (-9224295087/10000000000) (-9208686007/10000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-112326061/5000000000) (112326061/5000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1099569819/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1659248179/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9448947209/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1796806777/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-634837313/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-221598113/2500000000) := imul_px (-634837313/5000000000) (-221598113/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-681919437/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1199847607/5000000000) := imul_px (-681919437/2500000000) (-1199847607/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (420496699/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1826679297/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-9195811457/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-5567726361/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp91 rp92 h1 h2
  have hx13r : (115261129276206937263/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1062658518796684749/18841600000000000) := imul_nn (115261129276206937263/2048000000000000000) (1062658518796684749/18841600000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (3153235/524288) (3216045/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (1555/256) (31405/524288) (by norm_num) hx13
  have hc13r : (4820322861/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9906720809/10000000000) := cos_encl2 _ (1555/256) (isub (4820322861/5000000000) (9906720809/10000000000) (imul_nn (2441227073/2500000000) (9782458239/10000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-12426257/1000000000) (12426257/1000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1330231261/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1484796789/10000000000) := sin_encl2 _ (1555/256) (iadd (-1330231261/5000000000) (-1484796789/10000000000) (imul_py (-2074490497/10000000000) (-1035384407/5000000000) pt126.2 hd13.1 (by norm_num)) (imul_px (-23438881/400000000) (23438881/400000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (4820322861/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (9906720809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1330231261/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1484796789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (19280289/78125000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (2747631463/10000000000) := imul_nn (19280289/78125000) (2747631463/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-368939969/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-47511027/1250000000) := imul_px (-368939969/5000000000) (-47511027/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (728981323/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (10054348651/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1986738279/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-5947814577/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-2513587163/5000000000) (-2733679961/10000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-218427752683/10000000000) (-130506320139/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (250643757/78125000) (35719209019/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-191372526113/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-97520791081/10000000000) := iadd (-191372526113/10000000000) (-97520791081/10000000000) (iadd (-223454927009/10000000000) (-1332400001/100000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (31990462609/2500000000) (13817552139/625000000) hT hS13 (by norm_num)
  have f2 := imul_nx (1394019041/5000000000) (2483422849/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (-4796219597/5000000000) (-617643351/1250000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (63968075773/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (28485654417/1250000000) := isub (63968075773/5000000000) (28485654417/1250000000) (isub (61497502369/5000000000) (109146398071/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-343453933/2500000000) (-57840867/500000000) hM hr13 (by norm_num)
  have u2 := imul_px (-3244986183/2000000000) (-2084963887/2500000000) hT hi13 (by norm_num)
  have hY := iadd (-17598746647/10000000000) (-1187084111/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (27074948337/5000000000) (60416510017/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (178166351/10000000000) (368939969/10000000000) hM hi13 (by norm_num)
  have hYI := isub (10756191341/2000000000) (30119171833/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1209408019743/2500000000) (-1204202776551/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (13742861541/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-1329203010661/10000000000) (-1188729730381/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-1014058183/10000000000) (0) hwi hi13 (by norm_num)
  have hZ := iadd (-332554267211/2500000000) (-1188729730381/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (3776031877/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (5721291063/312500000) (7139183317/200000000) hw hi13 (by norm_num)
  have hZI := isub (-7139183317/200000000) (-179305282139/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-97575611081/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-96341480131/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (95528779931/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (3996907283/200000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (96341480131/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (96341480131/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (95528779931/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (1/2) (17/32) (517875/23552) (4653165/16777216) (96341480131/10000000000) (95528779931/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (44937/2048) ≤ t) (h4 : t ≤ (517875/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (44937/2048) ≤ t ∧ t ≤ (517875/23552) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp93 rp94 h1 h2
  have hx2r : (15573977426390206059/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1435854384531767631/94208000000000000) := imul_nn (15573977426390206059/1024000000000000000) (1435854384531767631/94208000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (692697/262144) (701223/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (5445/2048) (4263/262144) (by norm_num) hx2
  have hc2r : (-1116503439/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1097478817/1250000000) := cos_encl2 _ (5445/2048) (isub (-1116503439/1250000000) (-1097478817/1250000000) (imul_py (-8856514561/10000000000) (-8855343487/10000000000) pt115.1 hd2.1 (by norm_num)) (imul_px (-75512951/10000000000) (75512951/10000000000) pt115.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4498867081/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196882831/2500000000) := sin_encl2 _ (5445/2048) (iadd (4498867081/10000000000) (1196882831/2500000000) (imul_nn (4642892203/10000000000) (2321753101/5000000000) pt115.2 hd2.1 (by norm_num)) (imul_nx (-72012561/5000000000) (72012561/5000000000) pt115.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1116503439/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1097478817/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4498867081/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1196882831/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3090280949/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-743133197/1250000000) := imul_px (-3090280949/5000000000) (-743133197/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (3046307067/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3312756667/10000000000) := imul_nn (3046307067/10000000000) (3312756667/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1909719051/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (506866803/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3046307067/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3312756667/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp95 rp96 h1 h2
  have hx3r : (24684170207918488893/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4551550711955662857/188416000000000000) := imul_nn (24684170207918488893/1024000000000000000) (4551550711955662857/188416000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1377849/262144) (1391303/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (10817/2048) (6727/262144) (by norm_num) hx3
  have hc3r : (2586465961/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5606975319/10000000000) := cos_encl2 _ (10817/2048) (isub (2586465961/5000000000) (5606975319/10000000000) (imul_nn (2694533069/5000000000) (5390841103/10000000000) pt116.1 hd3.1 (by norm_num)) (imul_nx (-27016777/1250000000) (27016777/1250000000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-8560856251/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8281409289/10000000000) := sin_encl2 _ (10817/2048) (iadd (-8560856251/10000000000) (-8281409289/10000000000) (imul_py (-8422519351/10000000000) (-8419746189/10000000000) pt116.2 hd3.1 (by norm_num)) (imul_px (-1383369/100000000) (1383369/100000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2586465961/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5606975319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-8560856251/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8281409289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (348550707/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3127937759/10000000000) := imul_nn (348550707/1250000000) (3127937759/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4775805847/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2231996173/5000000000) := imul_px (-4775805847/10000000000) (-2231996173/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3303921879/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7182872183/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-86474939/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1151235679/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp97 rp98 h1 h2
  have hx4r : (31147954852801307823/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (287170876906169577/9420800000000000) := imul_nn (31147954852801307823/1024000000000000000) (287170876906169577/9420800000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (692697/131072) (701223/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (5445/1024) (4263/131072) (by norm_num) hx4
  have hc4r : (1083409841/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5955082651/10000000000) := cos_encl2 _ (5445/1024) (isub (1083409841/2000000000) (5955082651/10000000000) (imul_nn (177642557/312500000) (355473127/625000000) pt117.1 hd4.1 (by norm_num)) (imul_nx (-267512619/10000000000) (267512619/10000000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1682007841/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8035722603/10000000000) := sin_encl2 _ (5445/1024) (iadd (-1682007841/2000000000) (-8035722603/10000000000) (imul_py (-8225056057/10000000000) (-8220705751/10000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-46245787/2500000000) (46245787/2500000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1083409841/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5955082651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1682007841/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8035722603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2483727219/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (570260843/2000000000) := imul_nn (2483727219/10000000000) (570260843/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-20133709/50000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3684393883/10000000000) := imul_px (-20133709/50000000) (-3684393883/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9091570977/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5017088199/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-287812029/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2417814781/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp99 rp100 h1 h2
  have hx5r : (72323311471009225479/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (666790127121816357/18841600000000000) := imul_nn (72323311471009225479/2048000000000000000) (666790127121816357/18841600000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4087099/1048576) (4166341/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2015/512) (39621/1048576) (by norm_num) hx5
  have hc5r : (-909971193/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6735844509/10000000000) := cos_encl2 _ (2015/512) (isub (-909971193/1250000000) (-6735844509/10000000000) (imul_py (-7010309263/10000000000) (-700530479/1000000000) pt118.1 hd5.1 (by norm_num)) (imul_nx (-269460281/10000000000) (269460281/10000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-7396196971/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428833101/625000000) := sin_encl2 _ (2015/512) (iadd (-7396196971/10000000000) (-428833101/625000000) (imul_py (-7131308719/10000000000) (-1781554467/2500000000) pt118.2 hd5.1 (by norm_num)) (imul_nx (-66222063/2500000000) (66222063/2500000000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-909971193/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6735844509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-7396196971/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-428833101/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-193495097/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1362044339/5000000000) := imul_px (-193495097/625000000) (-1362044339/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3145435507/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2774836963/10000000000) := imul_px (-3145435507/10000000000) (-2774836963/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (239825977/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (182752193/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-8901676087/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-304418661/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp101 rp102 h1 h2
  have hx6r : (80516295268659136377/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1484651896203103827/37683200000000000) := imul_nn (80516295268659136377/2048000000000000000) (1484651896203103827/37683200000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (846889/524288) (890839/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1697/1024) (21975/524288) (by norm_num) hx6
  have hc6r : (-1280801987/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-444893113/10000000000) := cos_encl2 _ (1697/1024) (isub (-1280801987/10000000000) (-444893113/10000000000) (imul_py (-215806669/2500000000) (-107808553/1250000000) pt119.1 hd6.1 (by norm_num)) (imul_px (-417575311/10000000000) (417575311/10000000000) pt119.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9917739923/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998853589/10000000000) := sin_encl2 _ (1697/1024) (iadd (9917739923/10000000000) (9998853589/10000000000) (imul_nn (4976960597/5000000000) (4981336159/5000000000) pt119.2 hd6.1 (by norm_num)) (imul_nx (-36181271/10000000000) (36181271/10000000000) pt119.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1280801987/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-444893113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9917739923/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9998853589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-98882473/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-162384823/10000000000) := imul_px (-98882473/2000000000) (-162384823/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (904987289/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3859735459/10000000000) := imul_nn (904987289/2500000000) (3859735459/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (275061853/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7147702897/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5281726931/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1875365533/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7r : (87443364368056629123/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2015476436884963293/47104000000000000) := imul_nn (87443364368056629123/2048000000000000000) (2015476436884963293/47104000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2620307/524288) (2668141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (10329/2048) (23917/524288) (by norm_num) hx7
  have hc7r : (563148489/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3681940659/10000000000) := cos_encl2 _ (10329/2048) (isub (563148489/2000000000) (3681940659/10000000000) (imul_nn (405893807/1250000000) (406316581/1250000000) pt120.1 hd7.1 (by norm_num)) (imul_nx (-431408011/10000000000) (431408011/10000000000) pt120.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9605240081/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-145294283/156250000) := sin_encl2 _ (10329/2048) (iadd (-9605240081/10000000000) (-145294283/156250000) (imul_py (-1182119637/1250000000) (-9447117097/10000000000) pt120.2 hd7.1 (by norm_num)) (imul_px (-29656597/2000000000) (29656597/2000000000) pt120.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (563148489/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3681940659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9605240081/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-145294283/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (471188971/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (81846219/625000000) := imul_nn (471188971/5000000000) (81846219/625000000) hp7 hc7 (by norm_num)
  have hi7 : (-213515821/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-124486047/400000000) := imul_px (-213515821/625000000) (-124486047/400000000) hp7 hs7 (by norm_num)
  have hS7 : (3221807501/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8457242401/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8697980067/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-6862882241/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp105 rp106 h1 h2
  have hx8r : (93443864558424774237/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (8615126307183251961/188416000000000000) := imul_nn (93443864558424774237/2048000000000000000) (8615126307183251961/188416000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (215559/131072) (228345/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (867/512) (6393/131072) (by norm_num) hx8
  have hc8r : (-1706652657/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92127709/1250000000) := cos_encl2 _ (867/512) (isub (-1706652657/10000000000) (-92127709/1250000000) (imul_py (-1222564277/10000000000) (-305277513/2500000000) pt121.1 hd8.1 (by norm_num)) (imul_px (-24204419/500000000) (24204419/500000000) pt121.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4926774801/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9984615701/10000000000) := sin_encl2 _ (867/512) (iadd (4926774801/5000000000) (9984615701/10000000000) (imul_nn (1239147479/1250000000) (9924985471/10000000000) pt121.2 hd8.1 (by norm_num)) (imul_nx (-5963023/1000000000) (5963023/1000000000) pt121.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1706652657/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-92127709/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4926774801/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9984615701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-565429929/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-114409467/5000000000) := imul_px (-565429929/10000000000) (-114409467/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1529587801/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (51687441/156250000) := imul_nn (1529587801/5000000000) (51687441/156250000) hp8 hs8 (by norm_num)
  have hS8 : (5878185073/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8228423467/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1127760893/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3554886017/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp107 rp108 h1 h2
  have hx9r : (24684170207928914277/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (9103101423907650873/188416000000000000) := imul_nn (24684170207928914277/512000000000000000) (9103101423907650873/188416000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2217197/524288) (2270995/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4383/1024) (26899/524288) (by norm_num) hx9
  have hc9r : (-2326913307/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-929129491/2500000000) := cos_encl2 _ (4383/1024) (isub (-2326913307/5000000000) (-929129491/2500000000) (imul_py (-2093964121/5000000000) (-261401021/625000000) pt122.1 hd9.1 (by norm_num)) (imul_nx (-116474593/2500000000) (116474593/2500000000) pt122.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-929568297/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8854001557/10000000000) := sin_encl2 _ (4383/1024) (iadd (-929568297/1000000000) (-8854001557/10000000000) (imul_py (-9080818083/10000000000) (-2267216611/2500000000) pt122.2 hd9.1 (by norm_num)) (imul_nx (-214864887/10000000000) (214864887/10000000000) pt122.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2326913307/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-929129491/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-929568297/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8854001557/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-57933401/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-134984711/1250000000) := imul_px (-57933401/400000000) (-134984711/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-2892944741/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2572633531/10000000000) := imul_px (-2892944741/10000000000) (-2572633531/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (69216407/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7148545779/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4265874603/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1531879887/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp109 rp110 h1 h2
  have hx10r : (10347126632383138407/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (207382826962565829/4096000000000000) := imul_nn (10347126632383138407/204800000000000000) (207382826962565829/4096000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (33763/131072) (47901/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (319/1024) (7069/131072) (by norm_num) hx10
  have hc10r : (23348817/25000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1210498043/1250000000) := cos_encl2 _ (319/1024) (isub (23348817/25000000) (1210498043/1250000000) (imul_nn (594052117/625000000) (1189834659/1250000000) pt123.1 hd10.1 (by norm_num)) (imul_px (-2582923/156250000) (2582923/156250000) pt123.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2547270227/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3578454137/10000000000) := sin_encl2 _ (319/1024) (iadd (2547270227/10000000000) (3578454137/10000000000) (imul_nn (1530316669/5000000000) (1532545513/5000000000) pt123.2 hd10.1 (by norm_num)) (imul_px (-513363111/10000000000) (513363111/10000000000) pt123.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (23348817/25000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1210498043/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2547270227/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3578454137/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1278776407/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (356216697/1250000000) := imul_nn (1278776407/5000000000) (356216697/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (697549059/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (526520931/5000000000) := imul_nn (697549059/10000000000) (526520931/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3493701431/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1999655871/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7834200147/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2537238843/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp111 rp112 h1 h2
  have hx11r : (53877109936849145829/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (9934480115207346609/188416000000000000) := imul_nn (53877109936849145829/1024000000000000000) (9934480115207346609/188416000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1231413/524288) (1290187/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4925/2048) (29387/524288) (by norm_num) hx11
  have hc11r : (-7782798043/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7017916963/10000000000) := cos_encl2 _ (4925/2048) (isub (-7782798043/10000000000) (-7017916963/10000000000) (imul_py (-3703087289/5000000000) (-1848635107/2500000000) pt124.1 hd11.1 (by norm_num)) (imul_px (-75324693/2000000000) (75324693/2000000000) pt124.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (3146794341/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3567197271/5000000000) := sin_encl2 _ (4925/2048) (iadd (3146794341/5000000000) (3567197271/5000000000) (imul_nn (6708714057/10000000000) (6719269167/10000000000) pt124.2 hd11.1 (by norm_num)) (imul_nx (-3321003/80000000) (3321003/80000000) pt124.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-7782798043/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7017916963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (3146794341/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3567197271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2177188963/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1821480933/10000000000) := imul_px (-2177188963/10000000000) (-1821480933/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1633483531/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (498950537/2500000000) := imul_nn (1633483531/10000000000) (498950537/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (4810213899/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4088399211/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-775089577/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1539337769/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp113 rp114 h1 h2
  have hx12r : (111664250121481250031/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (10294968250075383699/188416000000000000) := imul_nn (111664250121481250031/2048000000000000000) (10294968250075383699/188416000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (4464567/1048576) (4586569/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (8839/2048) (61001/1048576) (by norm_num) hx12
  have hc12r : (-1099569819/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1659248179/5000000000) := cos_encl2 _ (8839/2048) (isub (-1099569819/2500000000) (-1659248179/5000000000) (imul_py (-3861655107/10000000000) (-3855120527/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-536624169/10000000000) (536624169/10000000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9448947209/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1796806777/2000000000) := sin_encl2 _ (8839/2048) (iadd (-9448947209/10000000000) (-1796806777/2000000000) (imul_py (-9224295087/10000000000) (-9208686007/10000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-112326061/5000000000) (112326061/5000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1099569819/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1659248179/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9448947209/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1796806777/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-293702741/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-410082897/5000000000) := imul_px (-293702741/2500000000) (-410082897/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-2523879473/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2220402403/10000000000) := imul_px (-2523879473/10000000000) (-2220402403/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (727080587/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1839158157/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-8724596089/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-5299077941/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-689684309/2000000000) (-99405549/625000000) hM hS12 (by norm_num)
  have e2 := imul_px (-47960366419/2500000000) (-58135904647/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-881108223/625000000) (-1230248691/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-209387618789/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-63852143803/5000000000) := iadd (-209387618789/10000000000) (-63852143803/5000000000) (iadd (-195289887221/10000000000) (-58931149039/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39883813889/5000000000) (161761893777/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (2318346599/10000000000) (4089654417/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (-7571638419/2500000000) (-6661207209/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (102322802197/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (94865050427/5000000000) := isub (102322802197/10000000000) (94865050427/5000000000) (isub (75677973361/10000000000) (79721773589/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (179411267/5000000000) (3441829/62500000) hM hr12 (by norm_num)
  have u2 := imul_px (-13874130457/2500000000) (-48719835343/10000000000) hT hi12 (by norm_num)
  have hY := iadd (-27568849647/5000000000) (-48169142703/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3229052883/1250000000) (-359919827/200000000) hT hr12 (by norm_num)
  have v2 := imul_nx (971426051/10000000000) (1183068503/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-27015491567/10000000000) (-18967417401/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2418806273861/5000000000) (-2408395787477/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6856842041/5000000000) (27485723081/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (19752838433/500000000) (113665605213/2000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-6937065229/10000000000) (-761247427/2500000000) hwi hi12 (by norm_num)
  have hZ := iadd (388119703431/10000000000) (565283036357/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3229052883/10000000000) (-1124749459/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (1069521558777/10000000000) (1220955100753/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-306046038409/2500000000) (-267661577059/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-4565194293/250000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-96209861317/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25826308013/2500000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (195802802831/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (96209861317/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (96209861317/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (25826308013/2500000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (17/32) (9/16) (517875/23552) (4481311/16777216) (96209861317/10000000000) (25826308013/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (128919/5888) ≤ t) (h4 : t ≤ (44937/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (128919/5888) ≤ t ∧ t ≤ (44937/2048) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp127 rp128 h1 h2
  have hx2r : (44679920685243762933/2944000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (15573977426431098729/1024000000000000000) := imul_nn (44679920685243762933/2944000000000000000) (15573977426431098729/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1368513/524288) (1385535/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5379/2048) (8511/524288) (by norm_num) hx2
  have hc2r : (-8782271071/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-431058879/500000000) := cos_encl2 _ (5379/2048) (isub (-8782271071/10000000000) (-431058879/500000000) (imul_py (-2175574411/2500000000) (-8701151007/10000000000) pt57.1 hd2.1 (by norm_num)) (imul_px (-79973427/10000000000) (79973427/10000000000) pt57.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2392271691/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2533864517/5000000000) := sin_encl2 _ (5379/2048) (iadd (2392271691/5000000000) (2533864517/5000000000) (imul_nn (2462905823/5000000000) (492646077/1000000000) pt57.2 hd2.1 (by norm_num)) (imul_nx (-17658533/1250000000) (17658533/1250000000) pt57.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8782271071/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-431058879/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2392271691/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2533864517/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1486680187/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2795070339/5000000000) := imul_px (-1486680187/2500000000) (-2795070339/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1551195897/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (857875177/2500000000) := imul_nn (1551195897/5000000000) (857875177/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1013319813/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2204929661/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1551195897/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (857875177/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp129 rp130 h1 h2
  have hx3r : (70815998821341960291/2944000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (49368340415918808063/2048000000000000000) := imul_nn (70815998821341960291/2944000000000000000) (49368340415918808063/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5457617/1048576) (5511471/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1339/256) (26927/1048576) (by norm_num) hx3
  have hc3r : (1181849571/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2587612549/5000000000) := cos_encl2 _ (1339/256) (isub (1181849571/2500000000) (2587612549/5000000000) (imul_nn (4950495281/10000000000) (4952128101/10000000000) pt60.1 hd3.1 (by norm_num)) (imul_nx (-223096997/10000000000) (223096997/10000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4407442823/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8557683903/10000000000) := sin_encl2 _ (1339/256) (iadd (-4407442823/5000000000) (-8557683903/10000000000) (imul_py (-1737543407/2000000000) (-4342426257/5000000000) pt60.2 hd3.1 (by norm_num)) (imul_px (-127168611/10000000000) (127168611/10000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1181849571/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2587612549/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4407442823/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8557683903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2379146887/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (697410827/2500000000) := imul_nn (2379146887/10000000000) (697410827/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-4751558877/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4306805941/10000000000) := imul_px (-4751558877/10000000000) (-4306805941/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6432426139/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (719950263/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1649167083/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-875305233/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp131 rp132 h1 h2
  have hx4r : (89359841370547473201/2944000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3114795485284224543/102400000000000000) := imul_nn (89359841370547473201/2944000000000000000) (3114795485284224543/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1368513/262144) (1385535/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (5379/1024) (8511/262144) (by norm_num) hx4
  have hc4r : (2432451819/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (135609447/250000000) := cos_encl2 _ (5379/1024) (isub (2432451819/5000000000) (135609447/250000000) (imul_nn (5143284661/10000000000) (5145996857/10000000000) pt63.1 hd4.1 (by norm_num)) (imul_nx (-278381023/10000000000) (278381023/10000000000) pt63.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-8741380097/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8402712001/10000000000) := sin_encl2 _ (5379/1024) (iadd (-8741380097/10000000000) (-8402712001/10000000000) (imul_py (-8574305591/10000000000) (-8569786507/10000000000) pt63.2 hd4.1 (by norm_num)) (imul_px (-83537253/5000000000) (83537253/5000000000) pt63.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2432451819/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (135609447/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-8741380097/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8402712001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (51135983/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (310886131/1250000000) := imul_nn (51135983/250000000) (310886131/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-2003970887/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3532903999/10000000000) := imul_px (-2003970887/5000000000) (-3532903999/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8477865459/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4843295839/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5657108857/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-275513077/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp133 rp134 h1 h2
  have hx5r : (207487126232971456473/5888000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7232331147109114563/204800000000000000) := imul_nn (207487126232971456473/5888000000000000000) (7232331147109114563/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (501095/131072) (511001/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7907/2048) (4953/131072) (by norm_num) hx5
  have hc5r : (-7771975993/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7268690859/10000000000) := cos_encl2 _ (7907/2048) (isub (-7771975993/10000000000) (-7268690859/10000000000) (imul_py (-3761509537/5000000000) (-3758823889/5000000000) pt66.1 hd5.1 (by norm_num)) (imul_nx (-248956919/10000000000) (248956919/10000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-6872467973/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1259839711/2000000000) := sin_encl2 _ (7907/2048) (iadd (-6872467973/10000000000) (-1259839711/2000000000) (imul_py (-1317637037/2000000000) (-6583481343/10000000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-71070697/2500000000) (71070697/2500000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-7771975993/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7268690859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-6872467973/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1259839711/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1571559987/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1329137119/5000000000) := imul_px (-1571559987/5000000000) (-1329137119/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2779343551/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1151857849/5000000000) := imul_px (-2779343551/10000000000) (-1151857849/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1066949097/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5490873/7812500) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1054556551/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-671192493/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp135 rp136 h1 h2
  have hx6r : (230991839013291212199/5888000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (16103259053748220293/409600000000000000) := imul_nn (230991839013291212199/5888000000000000000) (16103259053748220293/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1606245/1048576) (1694107/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3223/2048) (43931/1048576) (by norm_num) hx6
  have hc6r : (-448298239/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (77928247/2000000000) := cos_encl2 _ (3223/2048) (isub (-448298239/10000000000) (77928247/2000000000) (imul_py (-14670689/5000000000) (-14657813/5000000000) pt69.1 hd6.1 (by norm_num)) (imul_px (-418956861/10000000000) (418956861/10000000000) pt69.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (998995139/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000593119/5000000000) := sin_encl2 _ (3223/2048) (iadd (998995139/1000000000) (5000593119/5000000000) (imul_nn (9991180673/10000000000) (1999991391/2000000000) pt69.2 hd6.1 (by norm_num)) (imul_nx (-1229283/10000000000) (1229283/10000000000) pt69.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-448298239/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (77928247/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (998995139/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000593119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-8181391/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (142218149/10000000000) := imul_px (-8181391/500000000) (142218149/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1630003899/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (114075307/312500000) := imul_nn (1630003899/5000000000) (114075307/312500000) hp6 hs6 (by norm_num)
  have hS6 : (1034223533/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7170535589/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-517644461/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1530757553/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp137 rp138 h1 h2
  have hx7r : (250864790505941486301/5888000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (21860841092034659787/512000000000000000) := imul_nn (250864790505941486301/5888000000000000000) (21860841092034659787/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2572679/524288) (2620537/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (10143/2048) (23929/524288) (by norm_num) hx7
  have hc7r : (1933653329/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1411366757/5000000000) := cos_encl2 _ (10143/2048) (isub (1933653329/10000000000) (1411366757/5000000000) (imul_nn (1188477137/5000000000) (2379432569/10000000000) pt72.1 hd7.1 (by norm_num)) (imul_nx (-88660189/2000000000) (88660189/2000000000) pt72.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9821390123/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4797037339/5000000000) := sin_encl2 _ (10143/2048) (iadd (-9821390123/10000000000) (-4797037339/5000000000) (imul_py (-971279057/1000000000) (-9702674231/10000000000) pt72.2 hd7.1 (by norm_num)) (imul_px (-108599553/10000000000) (108599553/10000000000) pt72.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1933653329/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1411366757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9821390123/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4797037339/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (573049463/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (944718569/10000000000) := imul_nn (573049463/10000000000) (944718569/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1643522063/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1421630047/5000000000) := imul_px (-1643522063/5000000000) (-1421630047/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (718020891/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4057627079/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-264484023/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-7380969/12500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp139 rp140 h1 h2
  have hx8r : (268079524111702238019/5888000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (93443864558506829199/2048000000000000000) := imul_nn (268079524111702238019/5888000000000000000) (93443864558506829199/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (202835/131072) (215597/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (3269/2048) (6381/131072) (by norm_num) hx8
  have hc8r : (-740598193/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2330521/100000000) := cos_encl2 _ (3269/2048) (isub (-740598193/10000000000) (2330521/100000000) (imul_py (-507847/20000000) (-253622593/10000000000) pt75.1 hd8.1 (by norm_num)) (imul_px (-486674693/10000000000) (486674693/10000000000) pt75.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2493141847/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (625571089/625000000) := sin_encl2 _ (3269/2048) (iadd (2493141847/2500000000) (625571089/625000000) (imul_nn (9984929189/10000000000) (9996775623/10000000000) pt75.2 hd8.1 (by norm_num)) (imul_nx (-12361801/10000000000) (12361801/10000000000) pt75.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-740598193/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2330521/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2493141847/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (625571089/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-229929537/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (565269/78125000) := imul_px (-229929537/10000000000) (565269/78125000) hp8 hc8 (by norm_num)
  have hi8 : (339848589/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3107483053/10000000000) := imul_nn (339848589/1250000000) (3107483053/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5514237591/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (818760859/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-718087503/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2797292147/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp141 rp142 h1 h2
  have hx9r : (70815998821371869499/1472000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (98736680831797757007/2048000000000000000) := imul_nn (70815998821371869499/1472000000000000000) (98736680831797757007/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1081709/262144) (1108627/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2139/512) (13459/262144) (by norm_num) hx9
  have hc9r : (-1107441673/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323476689/5000000000) := cos_encl2 _ (2139/512) (isub (-1107441673/2000000000) (-2323476689/5000000000) (imul_py (-5095438769/10000000000) (-2544361487/5000000000) pt78.1 hd9.1 (by norm_num)) (imul_nx (-110442399/2500000000) (110442399/2500000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1773211363/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4165748001/5000000000) := sin_encl2 _ (2139/512) (iadd (-1773211363/2000000000) (-4165748001/5000000000) (imul_py (-1075555843/1250000000) (-8593106073/10000000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-261610071/10000000000) (261610071/10000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1107441673/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2323476689/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1773211363/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4165748001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-804451097/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-47078923/400000000) := imul_px (-804451097/5000000000) (-47078923/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-2576138971/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1055094131/5000000000) := imul_px (-2576138971/10000000000) (-1055094131/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (3905335397/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1402127103/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1664167799/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4907480409/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp143 rp144 h1 h2
  have hx10r : (29684696760357874809/588800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51735633161956764453/1024000000000000000) := imul_nn (29684696760357874809/588800000000000000) (51735633161956764453/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (156887/1048576) (270121/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (417/2048) (56617/1048576) (by norm_num) hx10
  have hc10r : (9669966359/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9902604577/10000000000) := cos_encl2 _ (417/2048) (isub (9669966359/10000000000) (9902604577/10000000000) (imul_nn (9779147601/10000000000) (1958684667/2000000000) pt81.1 hd10.1 (by norm_num)) (imul_px (-54590621/5000000000) (54590621/5000000000) pt81.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (372589349/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (102035227/400000000) := sin_encl2 _ (417/2048) (iadd (372589349/2500000000) (102035227/400000000) (imul_nn (2019145247/10000000000) (252761603/1250000000) pt81.2 hd10.1 (by norm_num)) (imul_px (-528787851/10000000000) (528787851/10000000000) pt81.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9669966359/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9902604577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (372589349/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (102035227/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2293108731/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2711749997/10000000000) := imul_nn (2293108731/10000000000) (2711749997/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (353419177/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (43658657/625000000) := imul_nn (353419177/10000000000) (43658657/625000000) hp10 hs10 (by norm_num)
  have hS10 : (193701379/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1215298189/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3983709909/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-4208941897/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp145 rp146 h1 h2
  have hx11r : (154567130336886196923/2944000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (107754219873780481431/2048000000000000000) := imul_nn (154567130336886196923/2944000000000000000) (107754219873780481431/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2345595/1048576) (2463109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (587/256) (58757/1048576) (by norm_num) hx11
  have hc11r : (-7030634531/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-772414357/1250000000) := cos_encl2 _ (587/256) (isub (-7030634531/10000000000) (-772414357/1250000000) (imul_py (-132203271/200000000) (-6599785837/10000000000) pt84.1 hd11.1 (by norm_num)) (imul_px (-420470981/10000000000) (420470981/10000000000) pt84.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (712153359/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (492132233/625000000) := sin_encl2 _ (587/256) (iadd (712153359/1000000000) (492132233/625000000) (imul_nn (7491934381/10000000000) (7503714937/10000000000) pt84.2 hd11.1 (by norm_num)) (imul_nx (-370400791/10000000000) (370400791/10000000000) pt84.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-7030634531/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-772414357/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (712153359/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (492132233/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1824783839/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-345151377/2500000000) := imul_px (-1824783839/10000000000) (-345151377/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (795559761/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2043707301/10000000000) := imul_nn (795559761/5000000000) (2043707301/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4373660289/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2085445001/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-797037537/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-541308649/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp147 rp148 h1 h2
  have hx12r : (320351680383898374897/5888000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (111664250121563484741/2048000000000000000) := imul_nn (320351680383898374897/5888000000000000000) (111664250121563484741/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (4343271/1048576) (4465177/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (4301/1024) (60953/1048576) (by norm_num) hx12
  have hc12r : (-168987577/312500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4385929061/10000000000) := cos_encl2 _ (4301/1024) (isub (-168987577/312500000) (-4385929061/10000000000) (imul_py (-153153307/312500000) (-4892625701/10000000000) pt87.1 hd12.1 (by norm_num)) (imul_nx (-1583427/31250000) (1583427/31250000) pt87.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-281300043/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8417101857/10000000000) := sin_encl2 _ (4301/1024) (iadd (-281300043/312500000) (-8417101857/10000000000) (imul_py (-8716715099/10000000000) (-4350994067/5000000000) pt87.2 hd12.1 (by norm_num)) (imul_nx (-284886277/10000000000) (284886277/10000000000) pt87.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-168987577/312500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4385929061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-281300043/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8417101857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-267297923/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-116006683/1250000000) := imul_px (-267297923/2000000000) (-116006683/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-2224746889/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-44526031/250000000) := imul_px (-2224746889/10000000000) (-44526031/250000000) hp12 hs12 (by norm_num)
  have hS12 : (1518585337/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (370686327/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1720209437/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-986568959/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp149 rp150 h1 h2
  have hx13r : (330670706214462962481/5888000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (11526112927628921691/204800000000000000) := imul_nn (330670706214462962481/5888000000000000000) (11526112927628921691/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (6180955/1048576) (6306725/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (12195/2048) (62885/1048576) (by norm_num) hx13
  have hc13r : (289200221/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4829251403/5000000000) := cos_encl2 _ (12195/2048) (isub (289200221/312500000) (4829251403/5000000000) (imul_nn (1180993059/1250000000) (4732482703/5000000000) pt90.1 hd13.1 (by norm_num)) (imul_nx (-967687/50000000) (967687/50000000) pt90.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-948692671/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663426271/2500000000) := sin_encl2 _ (12195/2048) (iadd (-948692671/2500000000) (-663426271/2500000000) (imul_py (-1613569791/5000000000) (-1610668093/5000000000) pt90.2 hd13.1 (by norm_num)) (imul_px (-283815551/5000000000) (283815551/5000000000) pt90.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (289200221/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (4829251403/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-948692671/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-663426271/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1862660291/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (570501769/2500000000) := imul_nn (1862660291/10000000000) (570501769/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-896587569/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-267059307/5000000000) := imul_px (-896587569/10000000000) (-267059307/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (979966193/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (605983351/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-4748817377/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-89607889/200000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-4241883457/10000000000) (-1837436611/10000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-208396100069/10000000000) (-24524795011/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (24214583783/10000000000) (7416522997/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-188423399743/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-70270524667/10000000000) := iadd (-188423399743/10000000000) (-70270524667/10000000000) (iadd (-106318991763/5000000000) (-19987323331/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13410353859/1250000000) (106371382203/5000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (840073959/5000000000) (831043041/2000000000) hM hI13 (by norm_num)
  have f3 := icmul (-11655638397/10000000000) (-3471770991/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (110071157649/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (44543650977/2000000000) := isub (110071157649/10000000000) (44543650977/2000000000) (isub (103127615667/10000000000) (26382827061/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-62398631/625000000) (-698497609/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-9836414939/5000000000) (-11694639537/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-10335603987/5000000000) (-6196568573/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (40783339343/10000000000) (25035779291/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (2503681/125000000) (196128531/5000000000) hM hi13 (by norm_num)
  have hYI := isub (40391082281/10000000000) (24935632051/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-963440346241/2000000000) (-4796111846231/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (27369013247/10000000000) (54854736329/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-1099288843713/10000000000) (-223338177179/2500000000) hw hr13 (by norm_num)
  have g2 := imul_px (-491820747/1000000000) (-730914971/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (-1104207051183/10000000000) (-447407269329/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5097917417/10000000000) (6258944823/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (256169261189/10000000000) (431904318957/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-21340320077/500000000) (-243651371543/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-189305081499/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-4104431957/625000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (41199793563/5000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (200960845979/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4104431957/625000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (4104431957/625000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (41199793563/5000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (9/16) (5/8) (44937/2048) (990985/4194304) (4104431957/625000000) (41199793563/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (44937/2048) ≤ t) (h4 : t ≤ (517875/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (44937/2048) ≤ t ∧ t ≤ (517875/23552) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp127 rp128 h1 h2
  have hx2r : (15573977426390206059/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1435854384531767631/94208000000000000) := imul_nn (15573977426390206059/1024000000000000000) (1435854384531767631/94208000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (692697/262144) (701223/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (5445/2048) (4263/262144) (by norm_num) hx2
  have hc2r : (-1116503439/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1097478817/1250000000) := cos_encl2 _ (5445/2048) (isub (-1116503439/1250000000) (-1097478817/1250000000) (imul_py (-8856514561/10000000000) (-8855343487/10000000000) pt115.1 hd2.1 (by norm_num)) (imul_px (-75512951/10000000000) (75512951/10000000000) pt115.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4498867081/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196882831/2500000000) := sin_encl2 _ (5445/2048) (iadd (4498867081/10000000000) (1196882831/2500000000) (imul_nn (4642892203/10000000000) (2321753101/5000000000) pt115.2 hd2.1 (by norm_num)) (imul_nx (-72012561/5000000000) (72012561/5000000000) pt115.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1116503439/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1097478817/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4498867081/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1196882831/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1512031253/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5693014367/10000000000) := imul_px (-1512031253/2500000000) (-5693014367/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (729288419/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3241771021/10000000000) := imul_nn (729288419/2500000000) (3241771021/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (987968747/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4306985633/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (729288419/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3241771021/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp129 rp130 h1 h2
  have hx3r : (24684170207918488893/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4551550711955662857/188416000000000000) := imul_nn (24684170207918488893/1024000000000000000) (4551550711955662857/188416000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1377849/262144) (1391303/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (10817/2048) (6727/262144) (by norm_num) hx3
  have hc3r : (2586465961/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5606975319/10000000000) := cos_encl2 _ (10817/2048) (isub (2586465961/5000000000) (5606975319/10000000000) (imul_nn (2694533069/5000000000) (5390841103/10000000000) pt116.1 hd3.1 (by norm_num)) (imul_nx (-27016777/1250000000) (27016777/1250000000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-8560856251/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8281409289/10000000000) := sin_encl2 _ (10817/2048) (iadd (-8560856251/10000000000) (-8281409289/10000000000) (imul_py (-8422519351/10000000000) (-8419746189/10000000000) pt116.2 hd3.1 (by norm_num)) (imul_px (-1383369/100000000) (1383369/100000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2586465961/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5606975319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-8560856251/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8281409289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1301684789/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3022373111/10000000000) := imul_nn (1301684789/5000000000) (3022373111/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1153656841/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-83355317/200000000) := imul_px (-1153656841/2500000000) (-83355317/200000000) hp3 hs3 (by norm_num)
  have hS3 : (3277622283/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (916169843/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-212184211/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-925994829/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp131 rp132 h1 h2
  have hx4r : (31147954852801307823/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (287170876906169577/9420800000000000) := imul_nn (31147954852801307823/1024000000000000000) (287170876906169577/9420800000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (692697/131072) (701223/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (5445/1024) (4263/131072) (by norm_num) hx4
  have hc4r : (1083409841/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5955082651/10000000000) := cos_encl2 _ (5445/1024) (isub (1083409841/2000000000) (5955082651/10000000000) (imul_nn (177642557/312500000) (355473127/625000000) pt117.1 hd4.1 (by norm_num)) (imul_nx (-267512619/10000000000) (267512619/10000000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1682007841/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8035722603/10000000000) := sin_encl2 _ (5445/1024) (iadd (-1682007841/2000000000) (-8035722603/10000000000) (imul_py (-8225056057/10000000000) (-8220705751/10000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-46245787/2500000000) (46245787/2500000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1083409841/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5955082651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1682007841/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8035722603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (455517571/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2730418339/10000000000) := imul_nn (455517571/2000000000) (2730418339/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-771204251/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3378604017/10000000000) := imul_px (-771204251/2000000000) (-3378604017/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8832832421/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10059777083/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5553494943/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2152299423/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp133 rp134 h1 h2
  have hx5r : (72323311471009225479/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (666790127121816357/18841600000000000) := imul_nn (72323311471009225479/2048000000000000000) (666790127121816357/18841600000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4087099/1048576) (4166341/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2015/512) (39621/1048576) (by norm_num) hx5
  have hc5r : (-909971193/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6735844509/10000000000) := cos_encl2 _ (2015/512) (isub (-909971193/1250000000) (-6735844509/10000000000) (imul_py (-7010309263/10000000000) (-700530479/1000000000) pt118.1 hd5.1 (by norm_num)) (imul_nx (-269460281/10000000000) (269460281/10000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-7396196971/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428833101/625000000) := sin_encl2 _ (2015/512) (iadd (-7396196971/10000000000) (-428833101/625000000) (imul_py (-7131308719/10000000000) (-1781554467/2500000000) pt118.2 hd5.1 (by norm_num)) (imul_nx (-66222063/2500000000) (66222063/2500000000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-909971193/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6735844509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-7396196971/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-428833101/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-294406327/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2463403971/10000000000) := imul_px (-294406327/1000000000) (-2463403971/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2991148513/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2509295843/10000000000) := imul_px (-2991148513/10000000000) (-2509295843/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (5888769151/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (949546639/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-66755027/78125000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6813894689/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp135 rp136 h1 h2
  have hx6r : (80516295268659136377/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1484651896203103827/37683200000000000) := imul_nn (80516295268659136377/2048000000000000000) (1484651896203103827/37683200000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (846889/524288) (890839/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1697/1024) (21975/524288) (by norm_num) hx6
  have hc6r : (-1280801987/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-444893113/10000000000) := cos_encl2 _ (1697/1024) (isub (-1280801987/10000000000) (-444893113/10000000000) (imul_py (-215806669/2500000000) (-107808553/1250000000) pt119.1 hd6.1 (by norm_num)) (imul_px (-417575311/10000000000) (417575311/10000000000) pt119.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9917739923/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998853589/10000000000) := sin_encl2 _ (1697/1024) (iadd (9917739923/10000000000) (9998853589/10000000000) (imul_nn (4976960597/5000000000) (4981336159/5000000000) pt119.2 hd6.1 (by norm_num)) (imul_nx (-36181271/10000000000) (36181271/10000000000) pt119.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1280801987/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-444893113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9917739923/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9998853589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-467489761/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-36295347/2500000000) := imul_px (-467489761/10000000000) (-36295347/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (809110781/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3649558413/10000000000) := imul_nn (809110781/2500000000) (3649558413/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (542127939/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1862797931/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1327050083/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-791084069/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp137 rp138 h1 h2
  have hx7r : (87443364368056629123/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2015476436884963293/47104000000000000) := imul_nn (87443364368056629123/2048000000000000000) (2015476436884963293/47104000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2620307/524288) (2668141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (10329/2048) (23917/524288) (by norm_num) hx7
  have hc7r : (563148489/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3681940659/10000000000) := cos_encl2 _ (10329/2048) (isub (563148489/2000000000) (3681940659/10000000000) (imul_nn (405893807/1250000000) (406316581/1250000000) pt120.1 hd7.1 (by norm_num)) (imul_nx (-431408011/10000000000) (431408011/10000000000) pt120.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9605240081/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-145294283/156250000) := sin_encl2 _ (10329/2048) (iadd (-9605240081/10000000000) (-145294283/156250000) (imul_py (-1182119637/1250000000) (-9447117097/10000000000) pt120.2 hd7.1 (by norm_num)) (imul_px (-29656597/2000000000) (29656597/2000000000) pt120.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (563148489/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3681940659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9605240081/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-145294283/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (834461727/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1232279877/10000000000) := imul_nn (834461727/10000000000) (1232279877/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3214702561/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2755763827/10000000000) := imul_px (-3214702561/10000000000) (-2755763827/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (6255741117/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8683471601/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8522902893/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5920100103/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp139 rp140 h1 h2
  have hx8r : (93443864558424774237/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (8615126307183251961/188416000000000000) := imul_nn (93443864558424774237/2048000000000000000) (8615126307183251961/188416000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (215559/131072) (228345/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (867/512) (6393/131072) (by norm_num) hx8
  have hc8r : (-1706652657/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92127709/1250000000) := cos_encl2 _ (867/512) (isub (-1706652657/10000000000) (-92127709/1250000000) (imul_py (-1222564277/10000000000) (-305277513/2500000000) pt121.1 hd8.1 (by norm_num)) (imul_px (-24204419/500000000) (24204419/500000000) pt121.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4926774801/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9984615701/10000000000) := sin_encl2 _ (867/512) (iadd (4926774801/5000000000) (9984615701/10000000000) (imul_nn (1239147479/1250000000) (9924985471/10000000000) pt121.2 hd8.1 (by norm_num)) (imul_nx (-5963023/1000000000) (5963023/1000000000) pt121.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1706652657/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-92127709/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4926774801/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9984615701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-52985527/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-50232957/2500000000) := imul_px (-52985527/1000000000) (-50232957/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2686341279/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1549934963/5000000000) := imul_nn (2686341279/10000000000) (1549934963/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (5725885847/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8482539773/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2918280807/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2820230177/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp141 rp142 h1 h2
  have hx9r : (24684170207928914277/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (9103101423907650873/188416000000000000) := imul_nn (24684170207928914277/512000000000000000) (9103101423907650873/188416000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2217197/524288) (2270995/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4383/1024) (26899/524288) (by norm_num) hx9
  have hc9r : (-2326913307/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-929129491/2500000000) := cos_encl2 _ (4383/1024) (isub (-2326913307/5000000000) (-929129491/2500000000) (imul_py (-2093964121/5000000000) (-261401021/625000000) pt122.1 hd9.1 (by norm_num)) (imul_nx (-116474593/2500000000) (116474593/2500000000) pt122.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-929568297/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8854001557/10000000000) := sin_encl2 _ (4383/1024) (iadd (-929568297/1000000000) (-8854001557/10000000000) (imul_py (-9080818083/10000000000) (-2267216611/2500000000) pt122.2 hd9.1 (by norm_num)) (imul_nx (-214864887/10000000000) (214864887/10000000000) pt122.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2326913307/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-929129491/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-929568297/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8854001557/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-169028131/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-18826277/200000000) := imul_px (-169028131/1250000000) (-18826277/200000000) hp9 hc9 (by norm_num)
  have hi9 : (-1350485997/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2242527651/10000000000) := imul_px (-1350485997/5000000000) (-2242527651/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4373660799/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7541225923/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1067191701/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1265689457/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp143 rp144 h1 h2
  have hx10r : (10347126632383138407/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (207382826962565829/4096000000000000) := imul_nn (10347126632383138407/204800000000000000) (207382826962565829/4096000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (33763/131072) (47901/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (319/1024) (7069/131072) (by norm_num) hx10
  have hc10r : (23348817/25000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1210498043/1250000000) := cos_encl2 _ (319/1024) (isub (23348817/25000000) (1210498043/1250000000) (imul_nn (594052117/625000000) (1189834659/1250000000) pt123.1 hd10.1 (by norm_num)) (imul_px (-2582923/156250000) (2582923/156250000) pt123.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2547270227/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3578454137/10000000000) := sin_encl2 _ (319/1024) (iadd (2547270227/10000000000) (3578454137/10000000000) (imul_nn (1530316669/5000000000) (1532545513/5000000000) pt123.2 hd10.1 (by norm_num)) (imul_px (-513363111/10000000000) (513363111/10000000000) pt123.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (23348817/25000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1210498043/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2547270227/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3578454137/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (110737461/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1325941287/5000000000) := imul_nn (110737461/500000000) (1325941287/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (24162101/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (979931383/10000000000) := imul_nn (24162101/400000000) (979931383/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (6588410019/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (10193108497/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7933481083/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-816565289/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp145 rp146 h1 h2
  have hx11r : (53877109936849145829/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (9934480115207346609/188416000000000000) := imul_nn (53877109936849145829/1024000000000000000) (9934480115207346609/188416000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1231413/524288) (1290187/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4925/2048) (29387/524288) (by norm_num) hx11
  have hc11r : (-7782798043/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7017916963/10000000000) := cos_encl2 _ (4925/2048) (isub (-7782798043/10000000000) (-7017916963/10000000000) (imul_py (-3703087289/5000000000) (-1848635107/2500000000) pt124.1 hd11.1 (by norm_num)) (imul_px (-75324693/2000000000) (75324693/2000000000) pt124.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (3146794341/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3567197271/5000000000) := sin_encl2 _ (4925/2048) (iadd (3146794341/5000000000) (3567197271/5000000000) (imul_nn (6708714057/10000000000) (6719269167/10000000000) pt124.2 hd11.1 (by norm_num)) (imul_nx (-3321003/80000000) (3321003/80000000) pt124.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-7782798043/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7017916963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (3146794341/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3567197271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1010003011/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-156796911/1000000000) := imul_px (-1010003011/5000000000) (-156796911/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (1406136991/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1851714493/10000000000) := imul_nn (1406136991/10000000000) (1851714493/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4568403997/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (8625139387/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1631836023/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-139444497/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp147 rp148 h1 h2
  have hx12r : (111664250121481250031/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (10294968250075383699/188416000000000000) := imul_nn (111664250121481250031/2048000000000000000) (10294968250075383699/188416000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (4464567/1048576) (4586569/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (8839/2048) (61001/1048576) (by norm_num) hx12
  have hc12r : (-1099569819/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1659248179/5000000000) := cos_encl2 _ (8839/2048) (isub (-1099569819/2500000000) (-1659248179/5000000000) (imul_py (-3861655107/10000000000) (-3855120527/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-536624169/10000000000) (536624169/10000000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9448947209/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1796806777/2000000000) := sin_encl2 _ (8839/2048) (iadd (-9448947209/10000000000) (-1796806777/2000000000) (imul_py (-9224295087/10000000000) (-9208686007/10000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-112326061/5000000000) (112326061/5000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1099569819/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1659248179/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9448947209/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1796806777/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-217407053/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-28087477/400000000) := imul_px (-217407053/2000000000) (-28087477/400000000) hp12 hc12 (by norm_num)
  have hi12 : (-2335308467/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-950501439/5000000000) := imul_px (-2335308467/10000000000) (-950501439/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (870342183/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3961476231/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-8862652559/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-413211483/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-3466291703/10000000000) (-652756637/5000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-194877131199/10000000000) (-9066642779/1000000000) hT hI12 (by norm_num)
  have e3 := icmul (-652221159/500000000) (-84262431/100000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-105693923041/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-25099546041/2500000000) := iadd (-105693923041/5000000000) (-25099546041/2500000000) (iadd (-99171711451/5000000000) (-11496492633/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (76387825541/10000000000) (174214461883/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (1549543061/10000000000) (775482099/2000000000) hM hI12 (by norm_num)
  have f3 := icmul (-7005925401/2500000000) (-2851504317/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (47661224791/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (100344310213/5000000000) := isub (47661224791/5000000000) (100344310213/5000000000) (isub (36255207523/5000000000) (86332459411/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (8228753/312500000) (475577929/10000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-25675056733/5000000000) (-10427901163/2500000000) hT hi12 (by norm_num)
  have hY := iadd (-5108679337/1000000000) (-41236026723/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-23902360219/10000000000) (-15407311449/10000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (712876079/10000000000) (204339491/2000000000) hM hi12 (by norm_num)
  have hYI := isub (-12462028837/5000000000) (-2015023441/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1209427550993/2500000000) (-1204144182801/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (6856842041/2500000000) (27485723081/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (338213720391/10000000000) (525876159357/10000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-12837528367/10000000000) (-5213950581/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (40672024003/1250000000) (65082776097/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1195118011/2000000000) (-1925913931/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (228908155703/2500000000) (1129754560023/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-567865075039/5000000000) (-917558536743/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-23563784479/1250000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-14247815539/2000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (47747764207/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (206778714981/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14247815539/2000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (14247815539/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (47747764207/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (9/16) (5/8) (517875/23552) (4146491/16777216) (14247815539/2000000000) (47747764207/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

end RB2_H2_c10
end EM

#print axioms EM.RB2_H2_c10.tile0
#print axioms EM.RB2_H2_c10.tile1
#print axioms EM.RB2_H2_c10.tile2
#print axioms EM.RB2_H2_c10.tile3
#print axioms EM.RB2_H2_c10.tile4
#print axioms EM.RB2_H2_c10.tile5
#print axioms EM.RB2_H2_c10.tile6
#print axioms EM.RB2_H2_c10.tile7
