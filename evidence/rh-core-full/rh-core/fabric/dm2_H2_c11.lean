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
namespace RB2_H2_c11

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

theorem pt0 : ((-1125191791/1250000000) ≤ Real.cos (5511/2048) ∧ Real.cos (5511/2048) ≤ (-9001534327/10000000000)) ∧ ((435572953/1000000000) ≤ Real.sin (5511/2048) ∧ Real.sin (5511/2048) ≤ (4355729531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((5815387033/10000000000) ≤ Real.cos (5461/1024) ∧ Real.cos (5461/1024) ≤ (2907693517/5000000000)) ∧ ((-8135187377/10000000000) ≤ Real.sin (5461/1024) ∧ Real.sin (5461/1024) ≤ (-508449211/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((6209352241/10000000000) ≤ Real.cos (11023/2048) ∧ Real.cos (11023/2048) ≤ (3104676121/5000000000)) ∧ ((-1959654701/2500000000) ≤ Real.sin (11023/2048) ∧ Real.sin (11023/2048) ≤ (-7838618803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-6454763499/10000000000) ≤ Real.cos (4107/1024) ∧ Real.cos (4107/1024) ≤ (-3227381749/5000000000)) ∧ ((-477362661/625000000) ≤ Real.sin (4107/1024) ∧ Real.sin (4107/1024) ≤ (-305512103/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1691097401/10000000000) ≤ Real.cos (3565/2048) ∧ Real.cos (3565/2048) ≤ (-8455487/50000000)) ∧ ((9855972279/10000000000) ≤ Real.sin (3565/2048) ∧ Real.sin (3565/2048) ≤ (246399307/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((4094839687/10000000000) ≤ Real.cos (10515/2048) ∧ Real.cos (10515/2048) ≤ (511854961/1250000000)) ∧ ((-9123173129/10000000000) ≤ Real.sin (10515/2048) ∧ Real.sin (10515/2048) ≤ (-1140396641/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2174905483/10000000000) ≤ Real.cos (1833/1024) ∧ Real.cos (1833/1024) ≤ (-1087452741/5000000000)) ∧ ((976062427/1000000000) ≤ Real.sin (1833/1024) ∧ Real.sin (1833/1024) ≤ (9760624271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-3236423319/10000000000) ≤ Real.cos (561/128) ∧ Real.cos (561/128) ≤ (-1618211659/5000000000)) ∧ ((-9461794973/10000000000) ≤ Real.sin (561/128) ∧ Real.sin (561/128) ≤ (-2365448743/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4567592461/5000000000) ≤ Real.cos (429/1024) ∧ Real.cos (429/1024) ≤ (9135184923/10000000000)) ∧ ((4067972029/10000000000) ≤ Real.sin (429/1024) ∧ Real.sin (429/1024) ≤ (406797203/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 9 16 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 8 16 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8109683321/10000000000) ≤ Real.cos (2577/1024) ∧ Real.cos (2577/1024) ≤ (-202742083/250000000)) ∧ ((5850900481/10000000000) ≤ Real.sin (2577/1024) ∧ Real.sin (2577/1024) ≤ (2925450241/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 9 16 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 8 16 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2766055849/10000000000) ≤ Real.cos (9077/2048) ∧ Real.cos (9077/2048) ≤ (-345756981/1250000000)) ∧ ((-9609835329/10000000000) ≤ Real.sin (9077/2048) ∧ Real.sin (9077/2048) ≤ (-150153677/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 9 16 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 8 16 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((1992024091/2000000000) ≤ Real.cos (12685/2048) ∧ Real.cos (12685/2048) ≤ (1245015057/1250000000)) ∧ ((-223047153/2500000000) ≤ Real.sin (12685/2048) ∧ Real.sin (12685/2048) ≤ (-892188611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 9 16 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 8 16 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((72000391/2500000000) ≤ Real.cos (1579/1024) ∧ Real.cos (1579/1024) ≤ (57600313/2000000000)) ∧ ((4997925947/5000000000) ≤ Real.sin (1579/1024) ∧ Real.sin (1579/1024) ≤ (1999170379/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 9 16 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 8 16 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-4983587941/5000000000) ≤ Real.cos (1567/512) ∧ Real.cos (1567/512) ≤ (-9967175881/10000000000)) ∧ ((809570839/10000000000) ≤ Real.sin (1567/512) ∧ Real.sin (1567/512) ≤ (20239271/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 9 16 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 8 16 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9139189357/10000000000) ≤ Real.cos (2789/1024) ∧ Real.cos (2789/1024) ≤ (-2284797339/2500000000)) ∧ ((507370949/1250000000) ≤ Real.sin (2789/1024) ∧ Real.sin (2789/1024) ≤ (4058967593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((622465019/1000000000) ≤ Real.cos (11027/2048) ∧ Real.cos (11027/2048) ≤ (6224650191/10000000000)) ∧ ((-7826476219/10000000000) ≤ Real.sin (11027/2048) ∧ Real.sin (11027/2048) ≤ (-3913238109/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((6701332993/10000000000) ≤ Real.cos (11155/2048) ∧ Real.cos (11155/2048) ≤ (3350666497/5000000000)) ∧ ((-7422407703/10000000000) ≤ Real.sin (11155/2048) ∧ Real.sin (11155/2048) ≤ (-3711203851/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-5862737533/10000000000) ≤ Real.cos (523/128) ∧ Real.cos (523/128) ≤ (-1465684383/2500000000)) ∧ ((-2025282521/2500000000) ≤ Real.sin (523/128) ∧ Real.sin (523/128) ≤ (-8101130083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-2511911879/10000000000) ≤ Real.cos (3737/2048) ∧ Real.cos (3737/2048) ≤ (-1255955939/5000000000)) ∧ ((9679374913/10000000000) ≤ Real.sin (3737/2048) ∧ Real.sin (3737/2048) ≤ (4839687457/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((4905394351/10000000000) ≤ Real.cos (10701/2048) ∧ Real.cos (10701/2048) ≤ (306587147/625000000)) ∧ ((-4357094969/5000000000) ≤ Real.sin (10701/2048) ∧ Real.sin (10701/2048) ≤ (-8714189937/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-388946819/1250000000) ≤ Real.cos (3865/2048) ∧ Real.cos (3865/2048) ≤ (-3111574551/10000000000)) ∧ ((4751791867/5000000000) ≤ Real.sin (3865/2048) ∧ Real.sin (3865/2048) ≤ (1900716747/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-2250919607/10000000000) ≤ Real.cos (4593/1024) ∧ Real.cos (4593/1024) ≤ (-1125459803/5000000000)) ∧ ((-9743375233/10000000000) ≤ Real.sin (4593/1024) ∧ Real.sin (4593/1024) ≤ (-76120119/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((8646378809/10000000000) ≤ Real.cos (539/1024) ∧ Real.cos (539/1024) ≤ (864637881/1000000000)) ∧ ((5023955959/10000000000) ≤ Real.sin (539/1024) ∧ Real.sin (539/1024) ≤ (125598899/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-871429919/1000000000) ≤ Real.cos (673/256) ∧ Real.cos (673/256) ≤ (-8714299189/10000000000)) ∧ ((981040053/2000000000) ≤ Real.sin (673/256) ∧ Real.sin (673/256) ≤ (2452600133/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-81898007/500000000) ≤ Real.cos (4657/1024) ∧ Real.cos (4657/1024) ≤ (-1637960139/10000000000)) ∧ ((-98649423/100000000) ≤ Real.sin (4657/1024) ∧ Real.sin (4657/1024) ≤ (-9864942299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((4997631737/5000000000) ≤ Real.cos (12931/2048) ∧ Real.cos (12931/2048) ≤ (399810539/400000000)) ∧ ((19234173/625000000) ≤ Real.sin (12931/2048) ∧ Real.sin (12931/2048) ≤ (307746769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-470516459/5000000000) ≤ Real.cos (1705/1024) ∧ Real.cos (1705/1024) ≤ (-941032917/10000000000)) ∧ ((1244453049/1250000000) ≤ Real.sin (1705/1024) ∧ Real.sin (1705/1024) ≤ (9955624393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 10 16 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 9 16 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 10 16 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 9 16 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-8780545959/10000000000) ≤ Real.cos (1353/512) ∧ Real.cos (1353/512) ≤ (-4390272979/5000000000)) ∧ ((2392802367/5000000000) ≤ Real.sin (1353/512) ∧ Real.sin (1353/512) ≤ (957120947/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((1292773693/2500000000) ≤ Real.cos (2691/512) ∧ Real.cos (2691/512) ≤ (5171094773/10000000000)) ∧ ((-8559192653/10000000000) ≤ Real.sin (2691/512) ∧ Real.sin (2691/512) ≤ (-2139798163/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((1083919493/2000000000) ≤ Real.cos (1353/256) ∧ Real.cos (1353/256) ≤ (2709798733/5000000000)) ∧ ((-4202022231/5000000000) ≤ Real.sin (1353/256) ∧ Real.sin (1353/256) ≤ (-8404044461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-7273412347/10000000000) ≤ Real.cos (7983/2048) ∧ Real.cos (7983/2048) ≤ (-3636706173/5000000000)) ∧ ((-428922491/625000000) ≤ Real.sin (7983/2048) ∧ Real.sin (7983/2048) ≤ (-1372551971/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-22455609/500000000) ≤ Real.cos (3309/2048) ∧ Real.cos (3309/2048) ≤ (-449112179/10000000000)) ∧ ((9989909821/10000000000) ≤ Real.sin (3309/2048) ∧ Real.sin (3309/2048) ≤ (4994954911/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((1408943733/5000000000) ≤ Real.cos (2559/512) ∧ Real.cos (2559/512) ≤ (2817887467/10000000000)) ∧ ((-9594764731/10000000000) ≤ Real.sin (2559/512) ∧ Real.sin (2559/512) ≤ (-959476473/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-736681273/10000000000) ≤ Real.cos (421/256) ∧ Real.cos (421/256) ≤ (-92085159/1250000000)) ∧ ((9972828119/10000000000) ≤ Real.sin (421/256) ∧ Real.sin (421/256) ≤ (249320703/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 11 16 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 10 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-4647790677/10000000000) ≤ Real.cos (8661/2048) ∧ Real.cos (8661/2048) ≤ (-1161947669/2500000000)) ∧ ((-1106783359/1250000000) ≤ Real.sin (8661/2048) ∧ Real.sin (8661/2048) ≤ (-8854266871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 11 16 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 10 16 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((2417375073/2500000000) ≤ Real.cos (33/128) ∧ Real.cos (33/128) ≤ (9669500293/10000000000)) ∧ ((637414901/2500000000) ≤ Real.sin (33/128) ∧ Real.sin (33/128) ≤ (509931921/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 11 16 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 10 16 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((-7020874871/10000000000) ≤ Real.cos (4811/2048) ∧ Real.cos (4811/2048) ≤ (-702087487/1000000000)) ∧ ((890113371/1250000000) ≤ Real.sin (4811/2048) ∧ Real.sin (4811/2048) ≤ (7120906969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 11 16 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 10 16 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-4386430961/10000000000) ≤ Real.cos (8721/2048) ∧ Real.cos (8721/2048) ≤ (-54830387/125000000)) ∧ ((-8986613569/10000000000) ≤ Real.sin (8721/2048) ∧ Real.sin (8721/2048) ≤ (-140415837/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 11 16 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 10 16 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((2410076153/2500000000) ≤ Real.cos (12317/2048) ∧ Real.cos (12317/2048) ≤ (9640304613/10000000000)) ∧ ((-265791779/1000000000) ≤ Real.sin (12317/2048) ∧ Real.sin (12317/2048) ≤ (-2657917789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (11/16) 11 16 (1438313/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 10 16 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((2117590249/10000000000) ≤ Real.cos (695/512) ∧ Real.cos (695/512) ≤ (8470361/40000000)) ∧ ((9773219097/10000000000) ≤ Real.sin (695/512) ∧ Real.sin (695/512) ≤ (4886609549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (11/16) 11 16 (2733735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 10 16 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((-1204547129/1250000000) ≤ Real.cos (735/256) ∧ Real.cos (735/256) ≤ (-9636377031/10000000000)) ∧ ((1336061161/5000000000) ≤ Real.sin (735/256) ∧ Real.sin (735/256) ≤ (2672122323/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (11/16) 11 16 (1303547/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 10 16 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 12 16 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 11 16 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 12 16 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 11 16 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 12 16 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 11 16 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 12 16 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 11 16 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 12 16 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 11 16 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 12 16 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 11 16 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((-4536301243/5000000000) ≤ Real.cos (5545/2048) ∧ Real.cos (5545/2048) ≤ (-1814520497/2000000000)) ∧ ((1051424157/2500000000) ≤ Real.sin (5545/2048) ∧ Real.sin (5545/2048) ≤ (4205696629/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((6023946061/10000000000) ≤ Real.cos (10975/2048) ∧ Real.cos (10975/2048) ≤ (3011973031/5000000000)) ∧ ((-7981984331/10000000000) ≤ Real.sin (10975/2048) ∧ Real.sin (10975/2048) ≤ (-798198433/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((6458696171/10000000000) ≤ Real.cos (11089/2048) ∧ Real.cos (11089/2048) ≤ (1614674043/2500000000)) ∧ ((-7634477309/10000000000) ≤ Real.sin (11089/2048) ∧ Real.sin (11089/2048) ≤ (-1908619327/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-1540776509/2500000000) ≤ Real.cos (8291/2048) ∧ Real.cos (8291/2048) ≤ (-1232621207/2000000000)) ∧ ((-7875031683/10000000000) ≤ Real.sin (8291/2048) ∧ Real.sin (8291/2048) ≤ (-3937515841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-52583971/250000000) ≤ Real.cos (3651/2048) ∧ Real.cos (3651/2048) ≤ (-2103358839/10000000000)) ∧ ((9776291811/10000000000) ≤ Real.sin (3651/2048) ∧ Real.sin (3651/2048) ≤ (2444072953/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((2252380407/5000000000) ≤ Real.cos (663/128) ∧ Real.cos (663/128) ≤ (900952163/2000000000)) ∧ ((-1115985621/1250000000) ≤ Real.sin (663/128) ∧ Real.sin (663/128) ≤ (-8927884967/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-2648716933/10000000000) ≤ Real.cos (1883/1024) ∧ Real.cos (1883/1024) ≤ (-662179233/2500000000)) ∧ ((9642836647/10000000000) ≤ Real.sin (1883/1024) ∧ Real.sin (1883/1024) ≤ (1205354581/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-85852543/312500000) ≤ Real.cos (9081/2048) ∧ Real.cos (9081/2048) ≤ (-21978251/80000000)) ∧ ((-9615219449/10000000000) ≤ Real.sin (9081/2048) ∧ Real.sin (9081/2048) ≤ (-1201902431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((8903621651/10000000000) ≤ Real.cos (121/256) ∧ Real.cos (121/256) ≤ (2225905413/2500000000)) ∧ ((4552529131/10000000000) ≤ Real.sin (121/256) ∧ Real.sin (121/256) ≤ (1138132283/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-4212635283/5000000000) ≤ Real.cos (5269/2048) ∧ Real.cos (5269/2048) ≤ (-1685054113/2000000000)) ∧ ((5386540253/10000000000) ≤ Real.sin (5269/2048) ∧ Real.sin (5269/2048) ≤ (2693270127/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-2203317889/10000000000) ≤ Real.cos (2299/512) ∧ Real.cos (2299/512) ≤ (-17213421/78125000)) ∧ ((-4877124929/5000000000) ≤ Real.sin (2299/512) ∧ Real.sin (2299/512) ≤ (-9754249857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (517875/23552) ≤ t) (h4 : t ≤ (1037949/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (517875/23552) ≤ t ∧ t ≤ (1037949/47104) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1435854384527997501/94208000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (359725711457968544733/23552000000000000000) := imul_nn (1435854384527997501/94208000000000000) (359725711457968544733/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2804441/1048576) (2838823/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5511/2048) (17191/1048576) (by norm_num) hx2
  have hc2r : (-4536472419/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1785782817/2000000000) := cos_encl2 _ (5511/2048) (isub (-4536472419/5000000000) (-1785782817/2000000000) (imul_py (-1125191791/1250000000) (-1800064919/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-7141051/1000000000) (7141051/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (525945933/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503306223/10000000000) := sin_encl2 _ (5511/2048) (iadd (525945933/1250000000) (4503306223/10000000000) (imul_nn (1088786039/2500000000) (4355729531/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-36894173/2500000000) (36894173/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4536472419/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1785782817/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (525945933/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4503306223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6415542333/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3023007081/5000000000) := imul_px (-6415542333/10000000000) (-3023007081/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2849060057/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3184319119/10000000000) := imul_nn (2849060057/10000000000) (3184319119/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3584457667/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1976992919/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2849060057/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3184319119/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (2275775355974059227/94208000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1140303526411698843051/47104000000000000000) := imul_nn (2275775355974059227/94208000000000000) (1140303526411698843051/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5565167/1048576) (5618961/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5461/1024) (26897/1048576) (by norm_num) hx3
  have hc3r : (43787487/78125000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1506015637/2500000000) := cos_encl2 _ (5461/1024) (isub (43787487/78125000) (1506015637/2500000000) (imul_nn (116269477/200000000) (2907693517/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-104337757/5000000000) (104337757/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-8284357743/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1995835161/2500000000) := sin_encl2 _ (5461/1024) (iadd (-8284357743/10000000000) (-1995835161/2500000000) (imul_py (-8135187377/10000000000) (-813251101/1000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-74585183/5000000000) (74585183/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (43787487/78125000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1506015637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-8284357743/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1995835161/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (3021197963/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3477995149/10000000000) := imul_nn (3021197963/10000000000) (3477995149/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4782977569/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-430332209/1000000000) := imul_px (-4782977569/10000000000) (-430332209/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (660565563/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7431980987/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-241739689/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1119002971/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2871708769057921497/94208000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (71945142291547624011/2355200000000000000) := imul_nn (2871708769057921497/94208000000000000) (71945142291547624011/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2804887/524288) (2838889/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (11023/2048) (17001/524288) (by norm_num) hx4
  have hc4r : (5951906083/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3231766917/5000000000) := cos_encl2 _ (11023/2048) (isub (5951906083/10000000000) (3231766917/5000000000) (imul_nn (248243507/400000000) (3104676121/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-31772699/1250000000) (31772699/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-200999211/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3816574007/5000000000) := sin_encl2 _ (11023/2048) (iadd (-200999211/250000000) (-3816574007/5000000000) (imul_py (-1959654701/2500000000) (-156689953/200000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-50337409/2500000000) (50337409/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (5951906083/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3231766917/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-200999211/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3816574007/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2728960101/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (403970961/1250000000) := imul_nn (2728960101/10000000000) (403970961/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-4019985179/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3499812679/10000000000) := imul_px (-4019985179/10000000000) (-3499812679/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9334615731/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (426549947/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5953902691/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-92376313/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (6667901271210610881/188416000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (167051447177398543551/4710400000000000000) := imul_nn (6667901271210610881/188416000000000000) (167051447177398543551/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (2083005/524288) (2122563/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (4107/1024) (19779/524288) (by norm_num) hx5
  have hc5r : (-1685725757/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-770253841/1250000000) := cos_encl2 _ (4107/1024) (isub (-1685725757/2500000000) (-770253841/1250000000) (imul_py (-6454763499/10000000000) (-6450170257/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-288139529/10000000000) (288139529/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-315252457/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7388858629/10000000000) := sin_encl2 _ (4107/1024) (iadd (-315252457/400000000) (-7388858629/10000000000) (imul_py (-477362661/625000000) (-3816183739/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-243508849/10000000000) (243508849/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1685725757/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-770253841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-315252457/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7388858629/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3015519077/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-498405749/2000000000) := imul_px (-3015519077/10000000000) (-498405749/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3524630987/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2988178559/10000000000) := imul_px (-3524630987/10000000000) (-2988178559/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3159548327/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (817171993/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4739266839/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7606994209/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (7423259481007962303/188416000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (371950989865342846761/9420800000000000000) := imul_nn (7423259481007962303/188416000000000000) (371950989865342846761/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1781173/1048576) (1869387/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3565/2048) (44107/1048576) (by norm_num) hx6
  have hc6r : (-65802381/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-318755633/2500000000) := cos_encl2 _ (3565/2048) (isub (-65802381/312500000) (-318755633/2500000000) (imul_py (-1691097401/10000000000) (-1689601323/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-414578791/10000000000) (414578791/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9776119081/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2481776529/2500000000) := sin_encl2 _ (3565/2048) (iadd (9776119081/10000000000) (2481776529/2500000000) (imul_nn (9847252917/10000000000) (246399307/250000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-17783459/2500000000) (17783459/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-65802381/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-318755633/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9776119081/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2481776529/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-214909747/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-116344973/2500000000) := imul_px (-214909747/2500000000) (-116344973/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1784128959/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (506590679/1250000000) := imul_nn (1784128959/5000000000) (506590679/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2729728833/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3853170019/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-73878447/125000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3554268777/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (8061905747532292197/188416000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (504938873325684471399/11776000000000000000) := imul_nn (8061905747532292197/188416000000000000) (504938873325684471399/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5335869/1048576) (5431491/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (10515/2048) (47811/1048576) (by norm_num) hx7
  have hc7r : (1837300883/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (451082101/1000000000) := cos_encl2 _ (10515/2048) (isub (1837300883/5000000000) (451082101/1000000000) (imul_nn (255661443/625000000) (511854961/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-207990661/5000000000) (207990661/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9309881943/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4463490373/5000000000) := sin_encl2 _ (10515/2048) (iadd (-9309881943/10000000000) (-4463490373/5000000000) (imul_py (-9123173129/10000000000) (-227842239/250000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-93354407/5000000000) (93354407/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1837300883/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (451082101/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9309881943/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4463490373/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (245964517/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1704930731/10000000000) := imul_nn (245964517/2000000000) (1704930731/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-54981343/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-746924649/2500000000) := imul_px (-54981343/156250000) (-746924649/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (6689280251/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9411270769/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-589317607/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-6541967373/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (8615126307175686843/188416000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2158354268745968908923/47104000000000000000) := imul_nn (8615126307175686843/188416000000000000) (2158354268745968908923/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (228239/131072) (241009/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1833/1024) (6385/131072) (by norm_num) hx8
  have hc8r : (-2650381451/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1696848963/10000000000) := cos_encl2 _ (1833/1024) (isub (-2650381451/10000000000) (-1696848963/10000000000) (imul_py (-2174905483/10000000000) (-2172324931/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-464332/9765625) (464332/9765625) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9643095517/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (986657193/1000000000) := sin_encl2 _ (1833/1024) (iadd (9643095517/10000000000) (986657193/1000000000) (imul_nn (1218630397/1250000000) (9760624271/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-105947659/10000000000) (105947659/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2650381451/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1696848963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9643095517/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (986657193/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-58565733/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-526811063/10000000000) := imul_px (-58565733/625000000) (-526811063/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2993837117/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (348836137/1000000000) := imul_nn (2993837117/10000000000) (348836137/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (5752228523/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4442229853/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1287048919/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3053606003/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (2275775355975020403/47104000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2280607052822477025339/47104000000000000000) := imul_nn (2275775355975020403/47104000000000000) (2280607052822477025339/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4541899/1048576) (4649525/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (561/128) (53813/1048576) (by norm_num) hx9
  have hc9r : (-3722003357/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1373290657/5000000000) := cos_encl2 _ (561/128) (isub (-3722003357/10000000000) (-1373290657/5000000000) (imul_py (-3236423319/10000000000) (-404020169/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-242790019/5000000000) (242790019/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-601743029/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4641620739/5000000000) := sin_encl2 _ (561/128) (iadd (-601743029/625000000) (-4641620739/5000000000) (imul_py (-9461794973/10000000000) (-9449334969/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-166093491/10000000000) (166093491/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-3722003357/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1373290657/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-601743029/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4641620739/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-620334189/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-798051269/10000000000) := imul_px (-620334189/5000000000) (-798051269/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-641859537/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1348677101/5000000000) := imul_px (-641859537/2000000000) (-1348677101/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (902312029/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8086408437/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-241113557/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1150192041/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (953961004027045473/18841600000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51955780319326150047/1024000000000000000) := imul_nn (953961004027045473/18841600000000000) (51955780319326150047/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (382819/1048576) (495773/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (429/1024) (56477/1048576) (by norm_num) hx10
  have hc10r : (890283079/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (46771443/50000000) := cos_encl2 _ (429/1024) (isub (890283079/1000000000) (46771443/50000000) (imul_nn (9121934467/10000000000) (9135184923/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-219103677/10000000000) (219103677/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (892511091/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (113999979/250000000) := sin_encl2 _ (429/1024) (iadd (892511091/2500000000) (113999979/250000000) (imul_nn (2031035747/5000000000) (406797203/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-49202713/1000000000) (49202713/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (890283079/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (46771443/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (892511091/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (113999979/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2437967193/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2958087161/10000000000) := imul_nn (2437967193/10000000000) (2958087161/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (122203421/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (720999509/5000000000) := imul_nn (122203421/1250000000) (720999509/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3474763669/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5522247799/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-270841091/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-4308961187/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (4967240057599884531/94208000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2488893000506722231587/47104000000000000000) := imul_nn (4967240057599884531/94208000000000000) (2488893000506722231587/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2579941/1048576) (2697755/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2577/1024) (58907/1048576) (by norm_num) hx11
  have hc11r : (-8438375753/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-971024237/1250000000) := cos_encl2 _ (2577/1024) (isub (-8438375753/10000000000) (-971024237/1250000000) (imul_py (-8109683321/10000000000) (-1012110791/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-20543277/625000000) (20543277/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1051969/1953125) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3153243513/5000000000) := sin_encl2 _ (2577/1024) (iadd (1051969/1953125) (3153243513/5000000000) (imul_nn (365104239/625000000) (2925450241/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-28474159/625000000) (28474159/625000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-8438375753/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-971024237/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1051969/1953125) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3153243513/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2544267049/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-403242647/2000000000) := imul_px (-2544267049/10000000000) (-403242647/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (43685703/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (237684769/1250000000) := imul_nn (43685703/312500000) (237684769/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (4405260289/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (9028282363/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-56788847/78125000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-481496607/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (10294968250067802009/188416000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2579206372241731700457/47104000000000000000) := imul_nn (10294968250067802009/188416000000000000) (2579206372241731700457/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (573319/131072) (588537/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (9077/2048) (7609/131072) (by norm_num) hx12
  have hc12r : (-664785323/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2203524219/10000000000) := cos_encl2 _ (9077/2048) (isub (-664785323/2000000000) (-2203524219/10000000000) (imul_py (-2766055849/10000000000) (-552278997/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-278935383/5000000000) (278935383/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4885205289/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1179133413/1250000000) := sin_encl2 _ (9077/2048) (iadd (-4885205289/5000000000) (-1179133413/1250000000) (imul_py (-9609835329/10000000000) (-9593642553/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-160575249/10000000000) (160575249/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-664785323/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2203524219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4885205289/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1179133413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-959535541/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-871361/16000000) := imul_px (-959535541/10000000000) (-871361/16000000) hp12 hc12 (by norm_num)
  have hi12 : (-1410238143/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1165690467/5000000000) := imul_px (-1410238143/5000000000) (-1165690467/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (861431187/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4241840869/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5044724351/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-4738863969/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (10626585187959261657/188416000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (266228662062877175607/4710400000000000000) := imul_nn (10626585187959261657/188416000000000000) (266228662062877175607/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (401987/65536) (409853/65536) hx13r (by norm_num)
  have hd13 := dtrig _ (12685/2048) (3933/65536) (by norm_num) hx13
  have hc13r : (309020057/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10013663209/10000000000) := cos_encl2 _ (12685/2048) (isub (309020057/312500000) (10013663209/10000000000) (imul_nn (9942184577/10000000000) (1245015057/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-53542753/10000000000) (53542753/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1489923503/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-146423547/5000000000) := sin_encl2 _ (12685/2048) (iadd (-1489923503/10000000000) (-146423547/5000000000) (imul_py (-223047153/2500000000) (-178116397/2000000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-597734891/10000000000) (597734891/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (309020057/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (10013663209/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1489923503/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-146423547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (2336378897/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (694322991/2500000000) := imul_nn (2336378897/10000000000) (694322991/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-103307663/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-69190671/10000000000) := imul_px (-103307663/2500000000) (-69190671/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (1156420729/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (5630486851/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-5251339677/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-60100683/125000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (136670181457401597/2355200000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (342400864527219419031/5888000000000000000) := imul_nn (136670181457401597/2355200000000000) (342400864527219419031/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (1552227/1048576) (1681565/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1579/1024) (64669/1048576) (by norm_num) hx14
  have hc14r : (-82255493/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (452238691/5000000000) := cos_encl2 _ (1579/1024) (isub (-82255493/2500000000) (452238691/5000000000) (imul_nn (57490769/2000000000) (57600313/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-616475817/10000000000) (616475817/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (4979539959/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (10013613863/10000000000) := sin_encl2 _ (1579/1024) (iadd (4979539959/5000000000) (10013613863/10000000000) (imul_nn (4988420943/5000000000) (1999170379/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-1110123/625000000) (1110123/625000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-82255493/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (452238691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (4979539959/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (10013613863/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-87934869/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (241731879/10000000000) := imul_px (-87934869/10000000000) (241731879/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (90278001/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (16726577/62500000) := imul_nn (90278001/400000000) (16726577/62500000) hp14 hs14 (by norm_num)
  have hS14 : (711771097/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (11502705581/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-8245729329/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-26647529/125000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (11219451983162565753/188416000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (10979757805409240991/184000000000000000) := imul_nn (11219451983162565753/188416000000000000) (10979757805409240991/184000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1571371/524288) (1637845/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (1567/512) (33237/524288) (by norm_num) hx15
  have hc15r : (-10018498259/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9895825119/10000000000) := cos_encl2 _ (1567/512) (isub (-10018498259/10000000000) (-9895825119/10000000000) (imul_py (-4983587941/5000000000) (-1243393437/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-51322377/10000000000) (51322377/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176079463/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (360358859/2500000000) := sin_encl2 _ (1567/512) (iadd (176079463/10000000000) (360358859/2500000000) (imul_nn (807944059/10000000000) (20239271/250000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-157966149/2500000000) (157966149/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-10018498259/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9895825119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176079463/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (360358859/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-1293383297/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-431449943/2000000000) := imul_px (-1293383297/5000000000) (-431449943/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (1199519/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (372177241/10000000000) := imul_nn (1199519/312500000) (372177241/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1553701091/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (4672727933/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-8207344721/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1759625079/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-4672727933/10000000000) (-679744227/5000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-180850994519/10000000000) (-38691654117/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-3880149891/1000000000) (-1294349829/400000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-112162610681/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-9051236037/1250000000) := iadd (-112162610681/5000000000) (-9051236037/1250000000) (iadd (-46380930613/2500000000) (-40051142571/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (683273567/100000000) (102964786119/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (192458993/2500000000) (4103672361/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (3598557/62500000) (1116531723/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (14660256431/2500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (102291983573/5000000000) := isub (14660256431/2500000000) (102291983573/5000000000) (isub (64223684339/10000000000) (102579868133/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (3775187/40000000) (1293383297/10000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (211005741/2500000000) (1640204633/2000000000) hT hi15 (by norm_num)
  have hY := iadd (893909857/5000000000) (4747203231/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-28500040331/5000000000) (-23717427313/5000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-186088621/10000000000) (-8396633/5000000000) hM hi15 (by norm_num)
  have hYI := isub (-14245821849/2500000000) (-9449753201/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4858340389531/10000000000) (-4837163328971/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (13772038999/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1043496921283/10000000000) (78546203887/625000000) hw hr15 (by norm_num)
  have g2 := imul_nn (0) (128140987/1250000000) hwi hi15 (by norm_num)
  have hZ := iadd (1043496921283/10000000000) (157220548761/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7125010083/10000000000) (0) hwi hr15 (by norm_num)
  have g4 := imul_py (-90408186101/5000000000) (-18567261821/10000000000) hw hi15 (by norm_num)
  have hZI := isub (5721125869/5000000000) (90408186101/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-8931008779/400000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-2072381819/312500000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (82328976791/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (117040073123/5000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2072381819/312500000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (2072381819/312500000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (82328976791/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (1/2) (9/16) (1037949/47104) (4331861/16777216) (2072381819/312500000) (82328976791/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1037949/47104) ≤ t) (h4 : t ≤ (260037/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1037949/47104) ≤ t ∧ t ≤ (260037/11776) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (359725711457024011143/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (90121956695748795429/5888000000000000000) := imul_nn (359725711457024011143/23552000000000000000) (90121956695748795429/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1419409/524288) (1436527/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2789/1024) (8559/524288) (by norm_num) hx2
  have hc2r : (-9205451991/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9071708899/10000000000) := cos_encl2 _ (2789/1024) (isub (-9205451991/10000000000) (-9071708899/10000000000) (imul_py (-9139189357/10000000000) (-9137971533/10000000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-33131317/5000000000) (33131317/5000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (977307371/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (131505151/312500000) := sin_encl2 _ (2789/1024) (iadd (977307371/2500000000) (131505151/312500000) (imul_nn (4058426723/10000000000) (4058967593/10000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-149197239/10000000000) (149197239/10000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9205451991/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9071708899/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (977307371/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (131505151/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3254619531/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-767838059/1250000000) := imul_px (-3254619531/5000000000) (-767838059/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (2647047177/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2975622591/10000000000) := imul_nn (2647047177/10000000000) (2975622591/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1745380469/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (482161941/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2647047177/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2975622591/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (570151763204904368961/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (285679843708620492963/11776000000000000000) := imul_nn (570151763204904368961/23552000000000000000) (285679843708620492963/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1404727/262144) (1418185/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (11027/2048) (6729/262144) (by norm_num) hx3
  have hc3r : (1204340177/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (803193597/1250000000) := cos_encl2 _ (11027/2048) (isub (1204340177/2000000000) (803193597/1250000000) (imul_nn (622259947/1000000000) (6224650191/10000000000) pt43.1 hd3.1 (by norm_num)) (imul_nx (-40179717/2000000000) (40179717/2000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-63890059/80000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7664116619/10000000000) := sin_encl2 _ (11027/2048) (iadd (-63890059/80000000) (-7664116619/10000000000) (imul_py (-7826476219/10000000000) (-312955911/400000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-39945289/2500000000) (39945289/2500000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1204340177/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (803193597/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-63890059/80000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7664116619/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (162296209/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1854896699/5000000000) := imul_nn (162296209/500000000) (1854896699/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4610869191/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-826249657/2000000000) := imul_px (-4610869191/10000000000) (-826249657/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (3368342559/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3783544463/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-981911007/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-577812847/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (719451422914530668571/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (18024391339138213443/588800000000000000) := imul_nn (719451422914530668571/23552000000000000000) (18024391339138213443/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5677213/1048576) (5745507/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11155/2048) (34147/1048576) (by norm_num) hx4
  have hc4r : (80700851/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6943044569/10000000000) := cos_encl2 _ (11155/2048) (isub (80700851/125000000) (6943044569/10000000000) (imul_nn (1339555931/2000000000) (3350666497/5000000000) pt44.1 hd4.1 (by norm_num)) (imul_nx (-9668463/400000000) (9668463/400000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1910159349/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3600121163/5000000000) := sin_encl2 _ (11155/2048) (iadd (-1910159349/2500000000) (-3600121163/5000000000) (imul_py (-7422407703/10000000000) (-7418472019/10000000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-218229693/10000000000) (218229693/10000000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (80700851/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6943044569/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1910159349/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3600121163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1480059661/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3471523113/10000000000) := imul_nn (1480059661/5000000000) (3471523113/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3820319609/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3301324609/10000000000) := imul_px (-3820319609/10000000000) (-3301324609/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (242420111/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11038612039/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5784141623/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4456950303/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1670514471772093254483/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41851340643585749463/1177600000000000000) := imul_nn (1670514471772093254483/47104000000000000000) (41851340643585749463/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (2122461/524288) (2161955/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (523/128) (19747/524288) (by norm_num) hx5
  have hc5r : (-3083930923/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1110690951/2000000000) := cos_encl2 _ (523/128) (isub (-3083930923/5000000000) (-1110690951/2000000000) (imul_py (-5862737533/10000000000) (-1464644767/2500000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-305124313/10000000000) (305124313/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1664389331/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7874567347/10000000000) := sin_encl2 _ (523/128) (iadd (-1664389331/2000000000) (-7874567347/10000000000) (imul_py (-2025282521/2500000000) (-4047691959/5000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-220816571/10000000000) (220816571/10000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-3083930923/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1110690951/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1664389331/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7874567347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2758352743/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1122955199/5000000000) := imul_px (-2758352743/10000000000) (-1122955199/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3721689129/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-796151831/2500000000) := imul_px (-3721689129/10000000000) (-796151831/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (6938451697/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8792701641/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-297057211/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7641557627/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1859754949324821014829/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (93184751419977434193/2355200000000000000) := imul_nn (1859754949324821014829/47104000000000000000) (93184751419977434193/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (934687/524288) (978657/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3737/2048) (21985/524288) (by norm_num) hx6
  have hc6r : (-1458898843/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2103817621/10000000000) := cos_encl2 _ (3737/2048) (isub (-1458898843/5000000000) (-2103817621/10000000000) (imul_py (-2511911879/10000000000) (-627425857/2500000000) pt46.1 hd6.1 (by norm_num)) (imul_px (-405885807/10000000000) (405885807/10000000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1913106549/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1956941413/2000000000) := sin_encl2 _ (3737/2048) (iadd (1913106549/2000000000) (1956941413/2000000000) (imul_nn (9444204/9765625) (4839687457/5000000000) pt46.2 hd6.1 (by norm_num)) (imul_nx (-105332151/10000000000) (105332151/10000000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1458898843/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2103817621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1913106549/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1956941413/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1191186309/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-383943967/5000000000) := imul_px (-1191186309/10000000000) (-383943967/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (436424307/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (998647811/2500000000) := imul_nn (436424307/1250000000) (998647811/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1436816347/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8024813707/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-751804537/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3646966383/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (2019755493300843628671/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (126502159357532029887/2944000000000000000) := imul_nn (2019755493300843628671/47104000000000000000) (126502159357532029887/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5431125/1048576) (5526699/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (10701/2048) (47787/1048576) (by norm_num) hx7
  have hc7r : (562895809/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (212101127/400000000) := cos_encl2 _ (10701/2048) (isub (562895809/1250000000) (212101127/400000000) (imul_nn (980060059/2000000000) (306587147/625000000) pt47.1 hd7.1 (by norm_num)) (imul_nx (-397133823/10000000000) (397133823/10000000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-4468872313/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1060198239/1250000000) := sin_encl2 _ (10701/2048) (iadd (-4468872313/5000000000) (-1060198239/1250000000) (imul_py (-4357094969/5000000000) (-43525703/50000000) pt47.2 hd7.1 (by norm_num)) (imul_px (-1746521/78125000) (1746521/78125000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (562895809/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (212101127/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-4468872313/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1060198239/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1507128169/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (80166721/400000000) := imul_nn (1507128169/10000000000) (80166721/400000000) hp7 hc7 (by norm_num)
  have hi7 : (-1689075607/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2838633021/10000000000) := imul_px (-1689075607/5000000000) (-2838633021/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (7254393557/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2507245433/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-939258751/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1621399851/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2158354268744073614049/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (540731740174031206899/11776000000000000000) := imul_nn (2158354268744073614049/47104000000000000000) (540731740174031206899/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (240987/131072) (253733/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (3865/2048) (6373/131072) (by norm_num) hx8
  have hc8r : (-3573659049/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2645811999/10000000000) := cos_encl2 _ (3865/2048) (isub (-3573659049/10000000000) (-2645811999/10000000000) (imul_py (-388946819/1250000000) (-194243531/625000000) pt48.1 hd8.1 (by norm_num)) (imul_px (-462084497/10000000000) (462084497/10000000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (467052929/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827437561/5000000000) := sin_encl2 _ (3865/2048) (iadd (467052929/500000000) (4827437561/5000000000) (imul_nn (9492349967/10000000000) (1900716747/2000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-151291387/10000000000) (151291387/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3573659049/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2645811999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (467052929/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4827437561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-252695957/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-821430229/10000000000) := imul_px (-252695957/2000000000) (-821430229/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (181254089/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (213344701/625000000) := imul_nn (181254089/625000000) (213344701/625000000) hp8 hs8 (by norm_num)
  have hS8 : (1497728443/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9207551503/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-3246261043/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-768021047/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (570151763205145173129/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (571359687417010333107/11776000000000000000) := imul_nn (570151763205145173129/11776000000000000000) (571359687417010333107/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4649381/1048576) (4757083/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4593/1024) (53851/1048576) (by norm_num) hx9
  have hc9r : (-2751303461/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-218445923/1250000000) := cos_encl2 _ (4593/1024) (isub (-2751303461/10000000000) (-218445923/1250000000) (imul_py (-2250919607/10000000000) (-1123975619/5000000000) pt49.1 hd9.1 (by norm_num)) (imul_nx (-250191927/5000000000) (250191927/5000000000) pt49.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9858974171/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4807463679/5000000000) := sin_encl2 _ (4593/1024) (iadd (-9858974171/10000000000) (-4807463679/5000000000) (imul_py (-9743375233/10000000000) (-1216315787/1250000000) pt49.2 hd9.1 (by norm_num)) (imul_nx (-57799469/5000000000) (57799469/5000000000) pt49.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2751303461/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-218445923/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9858974171/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4807463679/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-917101591/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-126944027/2500000000) := imul_px (-917101591/10000000000) (-126944027/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-3286326291/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-21826011/78125000) := imul_px (-3286326291/10000000000) (-21826011/78125000) hp9 hs9 (by norm_num)
  have hS9 : (5073812181/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1739955079/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9778848377/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1466453399/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (238996589468710553139/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13016463474502710711/256000000000000000) := imul_nn (238996589468710553139/4710400000000000000) (13016463474502710711/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (247767/524288) (304169/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (539/1024) (28201/524288) (by norm_num) hx10
  have hc10r : (8363636383/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (356664523/400000000) := cos_encl2 _ (539/1024) (isub (8363636383/10000000000) (356664523/400000000) (imul_nn (1079233831/1250000000) (864637881/1000000000) pt50.1 hd10.1 (by norm_num)) (imul_px (-54046853/2000000000) (54046853/2000000000) pt50.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2275803427/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (548903723/1000000000) := sin_encl2 _ (539/1024) (iadd (2275803427/5000000000) (548903723/1000000000) (imul_nn (1254172031/2500000000) (125598899/250000000) pt50.2 hd10.1 (by norm_num)) (imul_px (-46508127/1000000000) (46508127/1000000000) pt50.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8363636383/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (356664523/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2275803427/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (548903723/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2290313227/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2819681943/10000000000) := imul_nn (2290313227/10000000000) (2819681943/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (623210103/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (433946697/2500000000) := imul_nn (623210103/5000000000) (433946697/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (230128919/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5759728669/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-8532428171/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-516253351/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1244446500252411911433/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (623541493052901952731/11776000000000000000) := imul_nn (1244446500252411911433/23552000000000000000) (623541493052901952731/11776000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1348869/524288) (1407739/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (673/256) (29435/524288) (by norm_num) hx11
  have hc11r : (-4494845451/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8425173677/10000000000) := cos_encl2 _ (673/256) (isub (-4494845451/5000000000) (-8425173677/10000000000) (imul_py (-871429919/1000000000) (-8700565389/10000000000) pt51.1 hd11.1 (by norm_num)) (imul_px (-8605991/312500000) (8605991/312500000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (881644883/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1348611371/2500000000) := sin_encl2 _ (673/256) (iadd (881644883/2000000000) (1348611371/2500000000) (imul_nn (4897469633/10000000000) (2452600133/5000000000) pt51.2 hd11.1 (by norm_num)) (imul_nx (-244622609/5000000000) (244622609/5000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4494845451/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8425173677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (881644883/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1348611371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-338811861/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-54668263/250000000) := imul_px (-338811861/1250000000) (-54668263/250000000) hp11 hc11 (by norm_num)
  have hi11 : (1144142451/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1626487169/10000000000) := imul_nn (1144142451/10000000000) (1626487169/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (116340763/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4666363409/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-184707143/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2503539639/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (2579206372239832253787/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (646167670491154369041/11776000000000000000) := imul_nn (2579206372239832253787/47104000000000000000) (646167670491154369041/11776000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (2353843/524288) (2414925/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (4657/1024) (30541/524288) (by norm_num) hx12
  have hc12r : (-110630803/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-212105029/2000000000) := cos_encl2 _ (4657/1024) (isub (-110630803/500000000) (-212105029/2000000000) (imul_py (-81898007/500000000) (-327036213/2000000000) pt52.1 hd12.1 (by norm_num)) (imul_nx (-7183199/125000000) (7183199/125000000) pt52.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9960357303/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752789771/10000000000) := sin_encl2 _ (4657/1024) (iadd (-9960357303/10000000000) (-9752789771/10000000000) (imul_py (-98649423/100000000) (-4924102387/5000000000) pt52.2 hd12.1 (by norm_num)) (imul_nx (-95415003/10000000000) (95415003/10000000000) pt52.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-110630803/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-212105029/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9960357303/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752789771/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-79840953/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-65527151/2500000000) := imul_px (-79840953/1250000000) (-65527151/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-575061843/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1205200143/5000000000) := imul_px (-575061843/2000000000) (-1205200143/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (250931431/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4535309107/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2052718987/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-196557597/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (2662286620626871271451/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (66698173606645790991/1177600000000000000) := imul_nn (2662286620626871271451/47104000000000000000) (66698173606645790991/1177600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (3278815/524288) (3341857/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (12931/2048) (31521/524288) (by norm_num) hx13
  have hc13r : (9958696829/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2503441421/2500000000) := cos_encl2 _ (12931/2048) (isub (9958696829/10000000000) (2503441421/2500000000) (imul_nn (4988599519/5000000000) (399810539/400000000) pt53.1 hd13.1 (by norm_num)) (imul_px (-18502209/10000000000) (18502209/10000000000) pt53.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-293740019/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (181735473/2000000000) := sin_encl2 _ (12931/2048) (iadd (-293740019/10000000000) (181735473/2000000000) (imul_nn (307190577/10000000000) (307746769/10000000000) pt53.2 hd13.1 (by norm_num)) (imul_px (-150232649/2500000000) (150232649/2500000000) pt53.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (9958696829/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (2503441421/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-293740019/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (181735473/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (2352930719/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (555464077/2000000000) := imul_nn (2352930719/10000000000) (555464077/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-81468867/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (63005473/2500000000) := imul_px (-81468867/10000000000) (63005473/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (1273566723/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (11847938599/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-5172531901/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-4661918033/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (34240086452698172871/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (85781568852674414703/1472000000000000000) := imul_nn (34240086452698172871/588800000000000000) (85781568852674414703/1472000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (1681089/1048576) (1810751/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1705/1024) (64831/1048576) (by norm_num) hx14
  have hc14r : (-12452527/80000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-64740267/2000000000) := cos_encl2 _ (1705/1024) (isub (-12452527/80000000) (-64740267/2000000000) (imul_py (-470516459/5000000000) (-234808573/2500000000) pt54.1 hd14.1 (by norm_num)) (imul_px (-615532957/10000000000) (615532957/10000000000) pt54.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (9878414047/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (625862891/625000000) := sin_encl2 _ (1705/1024) (iadd (9878414047/10000000000) (625862891/625000000) (imul_nn (993659591/1000000000) (9955624393/10000000000) pt54.2 hd14.1 (by norm_num)) (imul_nx (-58181863/10000000000) (58181863/10000000000) pt54.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-12452527/80000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-64740267/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (9878414047/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (625862891/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-208004977/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-36678977/5000000000) := imul_px (-208004977/5000000000) (-36678977/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (2238669337/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (2676303739/10000000000) := imul_nn (2238669337/10000000000) (2676303739/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (5951823661/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2354916129/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1621278893/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-992807147/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-5887290323/10000000000) (-2603922851/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-179004967519/10000000000) (-43753531989/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-1456034839/2500000000) (-256752839/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-95358198599/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-11846116549/2500000000) := iadd (-95358198599/5000000000) (-11846116549/2500000000) (iadd (-92446128921/5000000000) (-1158936371/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (131149996117/10000000000) (6500141447/250000000) hT hS14 (by norm_num)
  have f2 := imul_nx (868706253/10000000000) (4053197233/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (15670685359/5000000000) (18734126173/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (44814273269/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (227795580909/10000000000) := isub (44814273269/5000000000) (227795580909/10000000000) (isub (31774199721/2500000000) (259136951627/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4011763/1250000000) (208004977/10000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (49329666263/10000000000) (14774498883/2500000000) hT hi14 (by norm_num)
  have hY := iadd (49361760367/10000000000) (59306000509/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4593154739/5000000000) (-323292353/2000000000) hT hr14 (by norm_num)
  have v2 := imul_py (-133815187/1000000000) (-489708917/5000000000) hM hi14 (by norm_num)
  have hYI := isub (-2051722911/2500000000) (-55661979/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4878936037883/10000000000) (-485771538953/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (5520486583/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (35635206209/10000000000) (202968595669/10000000000) hw hr14 (by norm_num)
  have g2 := imul_nn (0) (3693624721/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (35635206209/10000000000) (210355845111/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-229657737/2000000000) (0) hwi hr14 (by norm_num)
  have g4 := imul_py (-1305751476053/10000000000) (-1087481849041/10000000000) hw hi14 (by norm_num)
  have hZI := isub (271583390089/2500000000) (1305751476053/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-220157283131/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-70813228253/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (96233972677/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (119835678473/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (70813228253/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (70813228253/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (96233972677/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (1/2) (9/16) (260037/11776) (2241951/8388608) (70813228253/10000000000) (96233972677/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (517875/23552) ≤ t) (h4 : t ≤ (1037949/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (517875/23552) ≤ t ∧ t ≤ (1037949/47104) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (1435854384527997501/94208000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (359725711457968544733/23552000000000000000) := imul_nn (1435854384527997501/94208000000000000) (359725711457968544733/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2804441/1048576) (2838823/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5511/2048) (17191/1048576) (by norm_num) hx2
  have hc2r : (-4536472419/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1785782817/2000000000) := cos_encl2 _ (5511/2048) (isub (-4536472419/5000000000) (-1785782817/2000000000) (imul_py (-1125191791/1250000000) (-1800064919/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-7141051/1000000000) (7141051/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (525945933/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503306223/10000000000) := sin_encl2 _ (5511/2048) (iadd (525945933/1250000000) (4503306223/10000000000) (imul_nn (1088786039/2500000000) (4355729531/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-36894173/2500000000) (36894173/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4536472419/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1785782817/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (525945933/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4503306223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1228708813/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1157936613/2000000000) := imul_px (-1228708813/2000000000) (-1157936613/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (272826929/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (762328569/2500000000) := imul_nn (272826929/1000000000) (762328569/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (771291187/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (842063387/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (272826929/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (762328569/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3r : (2275775355974059227/94208000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1140303526411698843051/47104000000000000000) := imul_nn (2275775355974059227/94208000000000000) (1140303526411698843051/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5565167/1048576) (5618961/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5461/1024) (26897/1048576) (by norm_num) hx3
  have hc3r : (43787487/78125000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1506015637/2500000000) := cos_encl2 _ (5461/1024) (isub (43787487/78125000) (1506015637/2500000000) (imul_nn (116269477/200000000) (2907693517/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-104337757/5000000000) (104337757/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-8284357743/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1995835161/2500000000) := sin_encl2 _ (5461/1024) (iadd (-8284357743/10000000000) (-1995835161/2500000000) (imul_py (-8135187377/10000000000) (-813251101/1000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-74585183/5000000000) (74585183/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (43787487/78125000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1506015637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-8284357743/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1995835161/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1410356999/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1623599501/5000000000) := imul_nn (1410356999/5000000000) (1623599501/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-279099009/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4017757527/10000000000) := imul_px (-279099009/625000000) (-4017757527/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6677169933/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7457515937/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-868657427/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-968443251/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4r : (2871708769057921497/94208000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (71945142291547624011/2355200000000000000) := imul_nn (2871708769057921497/94208000000000000) (71945142291547624011/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2804887/524288) (2838889/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (11023/2048) (17001/524288) (by norm_num) hx4
  have hc4r : (5951906083/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3231766917/5000000000) := cos_encl2 _ (11023/2048) (isub (5951906083/10000000000) (3231766917/5000000000) (imul_nn (248243507/400000000) (3104676121/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-31772699/1250000000) (31772699/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-200999211/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3816574007/5000000000) := sin_encl2 _ (11023/2048) (iadd (-200999211/250000000) (-3816574007/5000000000) (imul_py (-1959654701/2500000000) (-156689953/200000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-50337409/2500000000) (50337409/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (5951906083/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3231766917/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-200999211/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3816574007/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1251233697/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2963544311/10000000000) := imul_nn (1251233697/5000000000) (2963544311/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-921585751/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-320934231/1000000000) := imul_px (-921585751/2500000000) (-320934231/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (9179637327/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1302632531/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2711828929/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4177785561/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (6667901271210610881/188416000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (167051447177398543551/4710400000000000000) := imul_nn (6667901271210610881/188416000000000000) (167051447177398543551/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (2083005/524288) (2122563/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (4107/1024) (19779/524288) (by norm_num) hx5
  have hc5r : (-1685725757/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-770253841/1250000000) := cos_encl2 _ (4107/1024) (isub (-1685725757/2500000000) (-770253841/1250000000) (imul_py (-6454763499/10000000000) (-6450170257/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-288139529/10000000000) (288139529/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-315252457/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7388858629/10000000000) := sin_encl2 _ (4107/1024) (iadd (-315252457/400000000) (-7388858629/10000000000) (imul_py (-477362661/625000000) (-3816183739/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-243508849/10000000000) (243508849/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1685725757/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-770253841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-315252457/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7388858629/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-340868159/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2253551273/10000000000) := imul_px (-340868159/1250000000) (-2253551273/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-796834273/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-675555369/2500000000) := imul_px (-796834273/2500000000) (-675555369/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1290538411/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (326700359/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-172219899/200000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6880007037/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6r : (7423259481007962303/188416000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (371950989865342846761/9420800000000000000) := imul_nn (7423259481007962303/188416000000000000) (371950989865342846761/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1781173/1048576) (1869387/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3565/2048) (44107/1048576) (by norm_num) hx6
  have hc6r : (-65802381/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-318755633/2500000000) := cos_encl2 _ (3565/2048) (isub (-65802381/312500000) (-318755633/2500000000) (imul_py (-1691097401/10000000000) (-1689601323/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-414578791/10000000000) (414578791/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9776119081/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2481776529/2500000000) := sin_encl2 _ (3565/2048) (iadd (9776119081/10000000000) (2481776529/2500000000) (imul_nn (9847252917/10000000000) (246399307/250000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-17783459/2500000000) (17783459/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-65802381/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-318755633/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9776119081/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2481776529/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-96070867/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-208038219/5000000000) := imul_px (-96070867/1250000000) (-208038219/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (159511409/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3623370751/10000000000) := imul_nn (159511409/500000000) (3623370751/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (5684125119/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7751432537/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-542076677/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1628318143/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7r : (8061905747532292197/188416000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (504938873325684471399/11776000000000000000) := imul_nn (8061905747532292197/188416000000000000) (504938873325684471399/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5335869/1048576) (5431491/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (10515/2048) (47811/1048576) (by norm_num) hx7
  have hc7r : (1837300883/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (451082101/1000000000) := cos_encl2 _ (10515/2048) (isub (1837300883/5000000000) (451082101/1000000000) (imul_nn (255661443/625000000) (511854961/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-207990661/5000000000) (207990661/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9309881943/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4463490373/5000000000) := sin_encl2 _ (10515/2048) (iadd (-9309881943/10000000000) (-4463490373/5000000000) (imul_py (-9123173129/10000000000) (-227842239/250000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-93354407/5000000000) (93354407/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1837300883/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (451082101/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9309881943/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4463490373/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (544494853/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1509691349/10000000000) := imul_nn (544494853/5000000000) (1509691349/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-155792573/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2645562909/10000000000) := imul_px (-155792573/500000000) (-2645562909/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (270924593/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4630561943/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-853661823/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1180439839/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (8615126307175686843/188416000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2158354268745968908923/47104000000000000000) := imul_nn (8615126307175686843/188416000000000000) (2158354268745968908923/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (228239/131072) (241009/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1833/1024) (6385/131072) (by norm_num) hx8
  have hc8r : (-2650381451/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1696848963/10000000000) := cos_encl2 _ (1833/1024) (isub (-2650381451/10000000000) (-1696848963/10000000000) (imul_py (-2174905483/10000000000) (-2172324931/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-464332/9765625) (464332/9765625) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9643095517/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (986657193/1000000000) := sin_encl2 _ (1833/1024) (iadd (9643095517/10000000000) (986657193/1000000000) (imul_nn (1218630397/1250000000) (9760624271/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-105947659/10000000000) (105947659/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2650381451/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1696848963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9643095517/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (986657193/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-102856209/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-46260643/1000000000) := imul_px (-102856209/1250000000) (-46260643/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (328620733/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3063221511/10000000000) := imul_nn (328620733/1250000000) (3063221511/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5950265153/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (549907341/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2953826183/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-709744421/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9r : (2275775355975020403/47104000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2280607052822477025339/47104000000000000000) := imul_nn (2275775355975020403/47104000000000000) (2280607052822477025339/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4541899/1048576) (4649525/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (561/128) (53813/1048576) (by norm_num) hx9
  have hc9r : (-3722003357/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1373290657/5000000000) := cos_encl2 _ (561/128) (isub (-3722003357/10000000000) (-1373290657/5000000000) (imul_py (-3236423319/10000000000) (-404020169/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-242790019/5000000000) (242790019/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-601743029/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4641620739/5000000000) := sin_encl2 _ (561/128) (iadd (-601743029/625000000) (-4641620739/5000000000) (imul_py (-9461794973/10000000000) (-9449334969/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-166093491/10000000000) (166093491/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-3722003357/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1373290657/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-601743029/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4641620739/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1081472643/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-347824907/5000000000) := imul_px (-1081472643/10000000000) (-347824907/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2797498279/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1175622433/5000000000) := imul_px (-2797498279/10000000000) (-1175622433/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (486879251/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4051433821/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1741030129/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-103804451/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp71 rp72 h1 h2
  have hx10r : (953961004027045473/18841600000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51955780319326150047/1024000000000000000) := imul_nn (953961004027045473/18841600000000000) (51955780319326150047/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (382819/1048576) (495773/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (429/1024) (56477/1048576) (by norm_num) hx10
  have hc10r : (890283079/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (46771443/50000000) := cos_encl2 _ (429/1024) (isub (890283079/1000000000) (46771443/50000000) (imul_nn (9121934467/10000000000) (9135184923/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-219103677/10000000000) (219103677/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (892511091/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (113999979/250000000) := sin_encl2 _ (429/1024) (iadd (892511091/2500000000) (113999979/250000000) (imul_nn (2031035747/5000000000) (406797203/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-49202713/1000000000) (49202713/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (890283079/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (46771443/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (892511091/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (113999979/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2111192351/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1280799/5000000) := imul_nn (2111192351/10000000000) (1280799/5000000) hp10 hc10 (by norm_num)
  have hi10 : (423295159/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (124871973/1000000000) := imul_nn (423295159/5000000000) (124871973/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (6979984861/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5332232821/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7858560327/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-197075141/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp73 rp74 h1 h2
  have hx11r : (4967240057599884531/94208000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2488893000506722231587/47104000000000000000) := imul_nn (4967240057599884531/94208000000000000) (2488893000506722231587/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2579941/1048576) (2697755/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2577/1024) (58907/1048576) (by norm_num) hx11
  have hc11r : (-8438375753/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-971024237/1250000000) := cos_encl2 _ (2577/1024) (isub (-8438375753/10000000000) (-971024237/1250000000) (imul_py (-8109683321/10000000000) (-1012110791/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-20543277/625000000) (20543277/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1051969/1953125) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3153243513/5000000000) := sin_encl2 _ (2577/1024) (iadd (1051969/1953125) (3153243513/5000000000) (imul_nn (365104239/625000000) (2925450241/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-28474159/625000000) (28474159/625000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-8438375753/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-971024237/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1051969/1953125) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3153243513/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1095079799/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1735598773/10000000000) := imul_px (-1095079799/5000000000) (-1735598773/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (150422289/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1636833141/10000000000) := imul_nn (150422289/1250000000) (1636833141/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4789825263/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (8928866869/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1331036403/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2304669679/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp75 rp76 h1 h2
  have hx12r : (10294968250067802009/188416000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2579206372241731700457/47104000000000000000) := imul_nn (10294968250067802009/188416000000000000) (2579206372241731700457/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (573319/131072) (588537/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (9077/2048) (7609/131072) (by norm_num) hx12
  have hc12r : (-664785323/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2203524219/10000000000) := cos_encl2 _ (9077/2048) (isub (-664785323/2000000000) (-2203524219/10000000000) (imul_py (-2766055849/10000000000) (-552278997/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-278935383/5000000000) (278935383/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4885205289/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1179133413/1250000000) := sin_encl2 _ (9077/2048) (iadd (-4885205289/5000000000) (-1179133413/1250000000) (imul_py (-9609835329/10000000000) (-9593642553/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-160575249/10000000000) (160575249/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-664785323/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2203524219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4885205289/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1179133413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-821508873/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-23313057/500000000) := imul_px (-821508873/10000000000) (-23313057/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-1207379089/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-399203483/2000000000) := imul_px (-1207379089/5000000000) (-399203483/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (396831639/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (8462605729/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-9069940193/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2150343547/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-3702390007/10000000000) (-744059323/5000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-24982314011/1250000000) (-47282997809/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-2464526619/2500000000) (-69939171/125000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-213419008571/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-12706155993/1250000000) := iadd (-213419008571/10000000000) (-12706155993/1250000000) (iadd (-40712180419/2000000000) (-12006764283/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (43628818157/5000000000) (186475737811/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (80637883/500000000) (793619767/2000000000) hM hI12 (by norm_num)
  have f3 := icmul (-3622137267/1250000000) (-1197610449/500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (107241746459/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (213840078287/10000000000) := isub (107241746459/10000000000) (213840078287/10000000000) (isub (83289537479/10000000000) (184862980151/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (174847927/10000000000) (89852533/2500000000) hM hr12 (by norm_num)
  have u2 := imul_px (-53209830081/10000000000) (-21944792773/5000000000) hT hi12 (by norm_num)
  have hY := iadd (-26517491077/5000000000) (-21765087707/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-18102163579/10000000000) (-10252419661/10000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (74850653/1000000000) (1056456703/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-9579310141/5000000000) (-11000926191/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4858262264531/10000000000) (-4837085203971/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (687143077/250000000) (13772038999/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (56383621537/2500000000) (49888819471/1250000000) hw hr12 (by norm_num)
  have g2 := imul_px (-13302457521/10000000000) (-5486198193/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (212232028627/10000000000) (15744974303/400000000) g1 g2 (by norm_num)
  have g3 := imul_px (-905108179/2000000000) (-1281552457/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (30171582203/312500000) (234630570683/2000000000) hw hi12 (by norm_num)
  have hZI := isub (-117767839431/1000000000) (-966772182953/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-47545021833/2500000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-72398254383/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (104563887371/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (108352846357/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (72398254383/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (72398254383/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (104563887371/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (9/16) (5/8) (1037949/47104) (4146491/16777216) (72398254383/10000000000) (104563887371/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1037949/47104) ≤ t) (h4 : t ≤ (260037/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1037949/47104) ≤ t ∧ t ≤ (260037/11776) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (359725711457024011143/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (90121956695748795429/5888000000000000000) := imul_nn (359725711457024011143/23552000000000000000) (90121956695748795429/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1419409/524288) (1436527/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2789/1024) (8559/524288) (by norm_num) hx2
  have hc2r : (-9205451991/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9071708899/10000000000) := cos_encl2 _ (2789/1024) (isub (-9205451991/10000000000) (-9071708899/10000000000) (imul_py (-9139189357/10000000000) (-9137971533/10000000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-33131317/5000000000) (33131317/5000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (977307371/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (131505151/312500000) := sin_encl2 _ (2789/1024) (iadd (977307371/2500000000) (131505151/312500000) (imul_nn (4058426723/10000000000) (4058967593/10000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-149197239/10000000000) (149197239/10000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9205451991/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9071708899/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (977307371/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (131505151/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1246653671/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-735284253/1250000000) := imul_px (-1246653671/2000000000) (-735284253/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (2534821091/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2849465807/10000000000) := imul_nn (2534821091/10000000000) (2849465807/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (753346329/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (514715747/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2534821091/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2849465807/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3r : (570151763204904368961/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (285679843708620492963/11776000000000000000) := imul_nn (570151763204904368961/23552000000000000000) (285679843708620492963/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1404727/262144) (1418185/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (11027/2048) (6729/262144) (by norm_num) hx3
  have hc3r : (1204340177/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (803193597/1250000000) := cos_encl2 _ (11027/2048) (isub (1204340177/2000000000) (803193597/1250000000) (imul_nn (622259947/1000000000) (6224650191/10000000000) pt43.1 hd3.1 (by norm_num)) (imul_nx (-40179717/2000000000) (40179717/2000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-63890059/80000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7664116619/10000000000) := sin_encl2 _ (11027/2048) (iadd (-63890059/80000000) (-7664116619/10000000000) (imul_py (-7826476219/10000000000) (-312955911/400000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-39945289/2500000000) (39945289/2500000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1204340177/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (803193597/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-63890059/80000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7664116619/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (3030527587/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3463615361/10000000000) := imul_nn (3030527587/10000000000) (3463615361/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4304896699/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-771420477/2000000000) := imul_px (-4304896699/10000000000) (-771420477/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (212414351/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7581341337/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-221259451/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-503818289/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4r : (719451422914530668571/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (18024391339138213443/588800000000000000) := imul_nn (719451422914530668571/23552000000000000000) (18024391339138213443/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5677213/1048576) (5745507/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11155/2048) (34147/1048576) (by norm_num) hx4
  have hc4r : (80700851/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6943044569/10000000000) := cos_encl2 _ (11155/2048) (isub (80700851/125000000) (6943044569/10000000000) (imul_nn (1339555931/2000000000) (3350666497/5000000000) pt44.1 hd4.1 (by norm_num)) (imul_nx (-9668463/400000000) (9668463/400000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1910159349/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3600121163/5000000000) := sin_encl2 _ (11155/2048) (iadd (-1910159349/2500000000) (-3600121163/5000000000) (imul_py (-7422407703/10000000000) (-7418472019/10000000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-218229693/10000000000) (218229693/10000000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (80700851/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6943044569/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1910159349/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3600121163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (271444133/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1591700513/5000000000) := imul_nn (271444133/1000000000) (1591700513/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3503248853/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-189207997/625000000) := imul_px (-3503248853/10000000000) (-189207997/625000000) hp4 hs4 (by norm_num)
  have hS4 : (4755850281/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10764742363/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5273324461/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-403496453/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (1670514471772093254483/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41851340643585749463/1177600000000000000) := imul_nn (1670514471772093254483/47104000000000000000) (41851340643585749463/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (2122461/524288) (2161955/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (523/128) (19747/524288) (by norm_num) hx5
  have hc5r : (-3083930923/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1110690951/2000000000) := cos_encl2 _ (523/128) (isub (-3083930923/5000000000) (-1110690951/2000000000) (imul_py (-5862737533/10000000000) (-1464644767/2500000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-305124313/10000000000) (305124313/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1664389331/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7874567347/10000000000) := sin_encl2 _ (523/128) (iadd (-1664389331/2000000000) (-7874567347/10000000000) (imul_py (-2025282521/2500000000) (-4047691959/5000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-220816571/10000000000) (220816571/10000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-3083930923/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1110690951/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1664389331/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7874567347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1247194393/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-406197099/2000000000) := imul_px (-1247194393/5000000000) (-406197099/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3365537513/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2879852771/10000000000) := imul_px (-3365537513/10000000000) (-2879852771/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (219290993/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2183439217/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4319430987/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6914817301/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6r : (1859754949324821014829/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (93184751419977434193/2355200000000000000) := imul_nn (1859754949324821014829/47104000000000000000) (93184751419977434193/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (934687/524288) (978657/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3737/2048) (21985/524288) (by norm_num) hx6
  have hc6r : (-1458898843/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2103817621/10000000000) := cos_encl2 _ (3737/2048) (isub (-1458898843/5000000000) (-2103817621/10000000000) (imul_py (-2511911879/10000000000) (-627425857/2500000000) pt46.1 hd6.1 (by norm_num)) (imul_px (-405885807/10000000000) (405885807/10000000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1913106549/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1956941413/2000000000) := sin_encl2 _ (3737/2048) (iadd (1913106549/2000000000) (1956941413/2000000000) (imul_nn (9444204/9765625) (4839687457/5000000000) pt46.2 hd6.1 (by norm_num)) (imul_nx (-105332151/10000000000) (105332151/10000000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1458898843/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2103817621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1913106549/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1956941413/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1064989401/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-343268029/5000000000) := imul_px (-1064989401/10000000000) (-343268029/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (624301563/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3571395427/10000000000) := imul_nn (624301563/2000000000) (3571395427/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (47618579/80000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (804722081/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5517354159/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1671710937/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7r : (2019755493300843628671/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (126502159357532029887/2944000000000000000) := imul_nn (2019755493300843628671/47104000000000000000) (126502159357532029887/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5431125/1048576) (5526699/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (10701/2048) (47787/1048576) (by norm_num) hx7
  have hc7r : (562895809/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (212101127/400000000) := cos_encl2 _ (10701/2048) (isub (562895809/1250000000) (212101127/400000000) (imul_nn (980060059/2000000000) (306587147/625000000) pt47.1 hd7.1 (by norm_num)) (imul_nx (-397133823/10000000000) (397133823/10000000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-4468872313/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1060198239/1250000000) := sin_encl2 _ (10701/2048) (iadd (-4468872313/5000000000) (-1060198239/1250000000) (imul_py (-4357094969/5000000000) (-43525703/50000000) pt47.2 hd7.1 (by norm_num)) (imul_px (-1746521/78125000) (1746521/78125000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (562895809/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (212101127/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-4468872313/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1060198239/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (667269849/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (887330809/5000000000) := imul_nn (667269849/5000000000) (887330809/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-373912967/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2513567547/10000000000) := imul_px (-373912967/1250000000) (-2513567547/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (7286862073/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2455470607/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1701731579/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5856989421/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (2158354268744073614049/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (540731740174031206899/11776000000000000000) := imul_nn (2158354268744073614049/47104000000000000000) (540731740174031206899/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (240987/131072) (253733/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (3865/2048) (6373/131072) (by norm_num) hx8
  have hc8r : (-3573659049/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2645811999/10000000000) := cos_encl2 _ (3865/2048) (isub (-3573659049/10000000000) (-2645811999/10000000000) (imul_py (-388946819/1250000000) (-194243531/625000000) pt48.1 hd8.1 (by norm_num)) (imul_px (-462084497/10000000000) (462084497/10000000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (467052929/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827437561/5000000000) := sin_encl2 _ (3865/2048) (iadd (467052929/500000000) (4827437561/5000000000) (imul_nn (9492349967/10000000000) (1900716747/2000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-151291387/10000000000) (151291387/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3573659049/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2645811999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (467052929/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4827437561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1109494701/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-360659573/5000000000) := imul_px (-1109494701/10000000000) (-360659573/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2546622513/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1498748571/5000000000) := imul_nn (2546622513/10000000000) (1498748571/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1544341843/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4550281641/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2981017691/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2859492279/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9r : (570151763205145173129/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (571359687417010333107/11776000000000000000) := imul_nn (570151763205145173129/11776000000000000000) (571359687417010333107/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4649381/1048576) (4757083/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4593/1024) (53851/1048576) (by norm_num) hx9
  have hc9r : (-2751303461/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-218445923/1250000000) := cos_encl2 _ (4593/1024) (isub (-2751303461/10000000000) (-218445923/1250000000) (imul_py (-2250919607/10000000000) (-1123975619/5000000000) pt49.1 hd9.1 (by norm_num)) (imul_nx (-250191927/5000000000) (250191927/5000000000) pt49.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9858974171/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4807463679/5000000000) := sin_encl2 _ (4593/1024) (iadd (-9858974171/10000000000) (-4807463679/5000000000) (imul_py (-9743375233/10000000000) (-1216315787/1250000000) pt49.2 hd9.1 (by norm_num)) (imul_nx (-57799469/5000000000) (57799469/5000000000) pt49.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2751303461/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-218445923/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9858974171/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4807463679/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-159884833/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-44262113/1000000000) := imul_px (-159884833/2000000000) (-44262113/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1432321499/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1217626873/5000000000) := imul_px (-1432321499/5000000000) (-1217626873/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (5377943207/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1082242769/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-441333919/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-211789841/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp71 rp72 h1 h2
  have hx10r : (238996589468710553139/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13016463474502710711/256000000000000000) := imul_nn (238996589468710553139/4710400000000000000) (13016463474502710711/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (247767/524288) (304169/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (539/1024) (28201/524288) (by norm_num) hx10
  have hc10r : (8363636383/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (356664523/400000000) := cos_encl2 _ (539/1024) (isub (8363636383/10000000000) (356664523/400000000) (imul_nn (1079233831/1250000000) (864637881/1000000000) pt50.1 hd10.1 (by norm_num)) (imul_px (-54046853/2000000000) (54046853/2000000000) pt50.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2275803427/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (548903723/1000000000) := sin_encl2 _ (539/1024) (iadd (2275803427/5000000000) (548903723/1000000000) (imul_nn (1254172031/2500000000) (125598899/250000000) pt50.2 hd10.1 (by norm_num)) (imul_px (-46508127/1000000000) (46508127/1000000000) pt50.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8363636383/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (356664523/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2275803427/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (548903723/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (19833293/100000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2441744017/10000000000) := imul_nn (19833293/100000000) (2441744017/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1079355297/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (751564731/5000000000) := imul_nn (1079355297/10000000000) (751564731/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (7361272507/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (11099686169/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7747323083/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-3791616563/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp73 rp74 h1 h2
  have hx11r : (1244446500252411911433/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (623541493052901952731/11776000000000000000) := imul_nn (1244446500252411911433/23552000000000000000) (623541493052901952731/11776000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1348869/524288) (1407739/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (673/256) (29435/524288) (by norm_num) hx11
  have hc11r : (-4494845451/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8425173677/10000000000) := cos_encl2 _ (673/256) (isub (-4494845451/5000000000) (-8425173677/10000000000) (imul_py (-871429919/1000000000) (-8700565389/10000000000) pt51.1 hd11.1 (by norm_num)) (imul_px (-8605991/312500000) (8605991/312500000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (881644883/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1348611371/2500000000) := sin_encl2 _ (673/256) (iadd (881644883/2000000000) (1348611371/2500000000) (imul_nn (4897469633/10000000000) (2452600133/5000000000) pt51.2 hd11.1 (by norm_num)) (imul_nx (-244622609/5000000000) (244622609/5000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4494845451/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8425173677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (881644883/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1348611371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-583313021/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1882383639/10000000000) := imul_px (-583313021/2500000000) (-1882383639/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (492450947/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (140011501/1000000000) := imul_nn (492450947/5000000000) (140011501/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (5028020423/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (921730253/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-6762421189/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2391501553/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-4032569857/10000000000) (-942753829/5000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-149327421767/10000000000) (-10539472849/2000000000) hT hI11 (by norm_num)
  have e3 := icmul (-6416443231/2500000000) (-20706220029/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-44756441137/2500000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-18822272983/2500000000) := iadd (-44756441137/2500000000) (-18822272983/2500000000) (iadd (-19169998953/1250000000) (-54582871903/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (110793749363/10000000000) (203535979789/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (448406541/5000000000) (2958559271/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (5416960417/5000000000) (1540126511/1000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (46216962491/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (191805245873/10000000000) := isub (46216962491/5000000000) (191805245873/10000000000) (isub (26958797523/2500000000) (202639166707/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (88236733/1250000000) (1020797787/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (2170257167/1000000000) (30917264509/10000000000) hT hi11 (by norm_num)
  have hY := iadd (11204232767/5000000000) (3992257787/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-51522747297/10000000000) (-41478817419/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-612550317/10000000000) (-36933821/1000000000) hM hi11 (by norm_num)
  have hYI := isub (-51153409087/10000000000) (-20433133551/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4878857912883/10000000000) (-485763726453/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (27544077997/10000000000) (55204865829/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (457196845547/5000000000) (569180269639/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (1356410729/5000000000) (241541129/312500000) hwi hi11 (by norm_num)
  have hZ := iadd (114638314069/1250000000) (573044927703/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-515227473/400000000) (-5184852177/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-683096219549/10000000000) (-23921480711/500000000) hw hi11 (by norm_num)
  have hZI := isub (93109785479/2000000000) (169477841843/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-94023509543/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-38905412897/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (58196972173/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (44503528519/2000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (38905412897/5000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (38905412897/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (58196972173/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (9/16) (5/8) (260037/11776) (4354485/16777216) (38905412897/5000000000) (58196972173/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (128919/5888) ≤ t) (h4 : t ≤ (517875/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (128919/5888) ≤ t ∧ t ≤ (517875/23552) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2r : (44679920685243762933/2944000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1435854384531767631/94208000000000000) := imul_nn (44679920685243762933/2944000000000000000) (1435854384531767631/94208000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (684249/262144) (701223/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1353/512) (8487/262144) (by norm_num) hx2
  have hc2r : (-8935481519/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8621008679/10000000000) := cos_encl2 _ (1353/512) (isub (-8935481519/10000000000) (-8621008679/10000000000) (imul_py (-8780545959/10000000000) (-8775944239/10000000000) pt77.1 hd2.1 (by norm_num)) (imul_px (-3873389/250000000) (3873389/250000000) pt77.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (899764713/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2534938929/5000000000) := sin_encl2 _ (1353/512) (iadd (899764713/2000000000) (2534938929/5000000000) (imul_nn (298943543/625000000) (957120947/2000000000) pt77.2 hd2.1 (by norm_num)) (imul_nx (-284273123/10000000000) (284273123/10000000000) pt77.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8935481519/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8621008679/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (899764713/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2534938929/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2896972091/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2676516133/5000000000) := imul_px (-2896972091/5000000000) (-2676516133/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2793448957/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3287409779/10000000000) := imul_nn (2793448957/10000000000) (3287409779/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2103027909/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2323483867/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2793448957/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3287409779/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (70815998821341960291/2944000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4551550711955662857/188416000000000000) := imul_nn (70815998821341960291/2944000000000000000) (4551550711955662857/188416000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2728577/524288) (2782591/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2691/512) (27007/524288) (by norm_num) hx3
  have hc3r : (4723335003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (561199389/1000000000) := cos_encl2 _ (2691/512) (isub (4723335003/10000000000) (561199389/1000000000) (imul_nn (129105853/250000000) (5171094773/10000000000) pt80.1 hd3.1 (by norm_num)) (imul_nx (-440899117/10000000000) (440899117/10000000000) pt80.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-882556487/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8281464689/10000000000) := sin_encl2 _ (2691/512) (iadd (-882556487/1000000000) (-8281464689/10000000000) (imul_py (-8559192653/10000000000) (-4273918453/5000000000) pt80.2 hd3.1 (by norm_num)) (imul_px (-266372217/10000000000) (266372217/10000000000) pt80.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4723335003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (561199389/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-882556487/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8281464689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1109680019/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2824336961/10000000000) := imul_nn (1109680019/5000000000) (2824336961/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1110406103/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1945611711/5000000000) := imul_px (-1110406103/2500000000) (-1945611711/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (401588491/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1494260939/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-329635091/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-603813643/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp84 rp85 h1 h2
  have hx4r : (89359841370547473201/2944000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (287170876906169577/9420800000000000) := imul_nn (89359841370547473201/2944000000000000000) (287170876906169577/9420800000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (684249/131072) (701223/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (1353/256) (8487/131072) (by norm_num) hx4
  have hc4r : (2432034353/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1490941247/2500000000) := cos_encl2 _ (1353/256) (isub (2432034353/5000000000) (1490941247/2500000000) (imul_nn (1352059057/2500000000) (2709798733/5000000000) pt83.1 hd4.1 (by norm_num)) (imul_nx (-272083761/5000000000) (272083761/5000000000) pt83.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-8754967037/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8035504279/10000000000) := sin_encl2 _ (1353/256) (iadd (-8754967037/10000000000) (-8035504279/10000000000) (imul_py (-4202022231/5000000000) (-4193213427/5000000000) pt83.2 hd4.1 (by norm_num)) (imul_px (-14036903/400000000) (14036903/400000000) pt83.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2432034353/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1490941247/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-8754967037/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8035504279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1875354263/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1253727613/5000000000) := imul_nn (1875354263/10000000000) (1253727613/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1840505779/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3098109447/10000000000) := imul_px (-1840505779/5000000000) (-3098109447/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8300770119/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9978759921/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5329187013/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-370192309/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp87 rp88 h1 h2
  have hx5r : (207487126232971456473/5888000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (666790127121816357/18841600000000000) := imul_nn (207487126232971456473/5888000000000000000) (666790127121816357/18841600000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4008251/1048576) (4166341/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7983/2048) (79045/1048576) (by norm_num) hx5
  have hc5r : (-7790749053/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6735409603/10000000000) := cos_encl2 _ (7983/2048) (isub (-7790749053/10000000000) (-6735409603/10000000000) (imul_py (-7273412347/10000000000) (-7252746309/10000000000) pt86.1 hd5.1 (by norm_num)) (imul_nx (-258668353/5000000000) (258668353/5000000000) pt86.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1482210571/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6294967611/10000000000) := sin_encl2 _ (7983/2048) (iadd (-1482210571/2000000000) (-6294967611/10000000000) (imul_py (-428922491/625000000) (-684326061/1000000000) pt86.2 hd5.1 (by norm_num)) (imul_nx (-548292999/10000000000) (548292999/10000000000) pt86.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-7790749053/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6735409603/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1482210571/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6294967611/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2849201429/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2227521867/10000000000) := imul_px (-2849201429/10000000000) (-2227521867/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1355170231/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-130116233/625000000) := imul_px (-1355170231/5000000000) (-130116233/625000000) hp5 hs5 (by norm_num)
  have hS5 : (545156869/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3875619027/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-321581099/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2891891409/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp90 rp91 h1 h2
  have hx6r : (230991839013291212199/5888000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1484651896203103827/37683200000000000) := imul_nn (230991839013291212199/5888000000000000000) (1484651896203103827/37683200000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1606245/1048576) (1782171/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3309/2048) (87963/1048576) (by norm_num) hx6
  have hc6r : (-643573137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (390502163/10000000000) := cos_encl2 _ (3309/2048) (isub (-643573137/5000000000) (390502163/10000000000) (imul_py (-22455609/500000000) (-447531931/10000000000) pt89.1 hd6.1 (by norm_num)) (imul_px (-419017047/5000000000) (419017047/5000000000) pt89.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9917084149/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10027584969/10000000000) := sin_encl2 _ (3309/2048) (iadd (9917084149/10000000000) (10027584969/10000000000) (imul_nn (77771557/78125000) (4994954911/5000000000) pt89.2 hd6.1 (by norm_num)) (imul_nx (-37675147/10000000000) (37675147/10000000000) pt89.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-643573137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (390502163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9917084149/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (10027584969/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-105008287/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (63716089/5000000000) := imul_px (-105008287/2500000000) (63716089/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2893375641/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (409036463/1250000000) := imul_nn (2893375641/10000000000) (409036463/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2515767771/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (984833779/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2573075917/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1255745557/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp93 rp94 h1 h2
  have hx7r : (250864790505941486301/5888000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2015476436884963293/47104000000000000) := imul_nn (250864790505941486301/5888000000000000000) (2015476436884963293/47104000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2572679/524288) (2668153/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2559/512) (47737/524288) (by norm_num) hx7
  have hc7r : (386518599/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3691501367/10000000000) := cos_encl2 _ (2559/512) (isub (386518599/2000000000) (3691501367/10000000000) (imul_nn (561241379/2000000000) (2817887467/10000000000) pt92.1 hd7.1 (by norm_num)) (imul_nx (-8736139/100000000) (8736139/100000000) pt92.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-985133649/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9298421217/10000000000) := sin_encl2 _ (2559/512) (iadd (-985133649/1000000000) (-9298421217/10000000000) (imul_py (-9594764731/10000000000) (-597187061/625000000) pt92.2 hd7.1 (by norm_num)) (imul_px (-256571759/10000000000) (256571759/10000000000) pt92.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (386518599/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3691501367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-985133649/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9298421217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (63393579/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (546999551/5000000000) := imul_nn (63393579/1250000000) (546999551/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-364938009/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-610020011/2500000000) := imul_px (-364938009/1250000000) (-610020011/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2769342087/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4486334667/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4032827953/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2475785579/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8r : (268079524111702238019/5888000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (8615126307183251961/188416000000000000) := imul_nn (268079524111702238019/5888000000000000000) (8615126307183251961/188416000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (202819/131072) (228285/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (421/256) (12733/131072) (by norm_num) hx8
  have hc8r : (-341098493/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (58901503/2500000000) := cos_encl2 _ (421/256) (isub (-341098493/2000000000) (58901503/2500000000) (imul_py (-736681273/10000000000) (-36660259/500000000) pt95.1 hd8.1 (by norm_num)) (imul_px (-121101399/1250000000) (121101399/1250000000) pt95.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (307943923/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5022196541/5000000000) := sin_encl2 _ (421/256) (iadd (307943923/312500000) (5022196541/5000000000) (imul_nn (4962885249/5000000000) (249320703/250000000) pt95.2 hd8.1 (by norm_num)) (imul_nx (-35782481/5000000000) (35782481/5000000000) pt95.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-341098493/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (58901503/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (307943923/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (5022196541/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-46496339/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (32116287/5000000000) := imul_px (-46496339/1000000000) (32116287/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2359103553/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (42787083/156250000) := imul_nn (2359103553/10000000000) (42787083/156250000) hp8 hs8 (by norm_num)
  have hS8 : (317107549/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2259225477/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5706552353/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1106598923/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp99 rp100 h1 h2
  have hx9r : (70815998821371869499/1472000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (9103101423907650873/188416000000000000) := imul_nn (70815998821371869499/1472000000000000000) (9103101423907650873/188416000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1081709/262144) (1135507/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (8661/2048) (26899/262144) (by norm_num) hx9
  have hc9r : (-1389085163/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928693027/2500000000) := cos_encl2 _ (8661/2048) (isub (-1389085163/2500000000) (-928693027/2500000000) (imul_py (-4647790677/10000000000) (-4623322083/10000000000) pt98.1 hd9.1 (by norm_num)) (imul_nx (-36341999/400000000) (36341999/400000000) pt98.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-58319899/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4165368023/5000000000) := sin_encl2 _ (8661/2048) (iadd (-58319899/62500000) (-4165368023/5000000000) (imul_py (-1106783359/1250000000) (-4403826507/5000000000) pt98.2 hd9.1 (by norm_num)) (imul_nx (-59614621/1250000000) (59614621/1250000000) pt98.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1389085163/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-928693027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-58319899/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4165368023/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1407302917/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-20503603/250000000) := imul_px (-1407302917/10000000000) (-20503603/250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1181695207/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-91962629/500000000) := imul_px (-1181695207/5000000000) (-91962629/500000000) hp9 hs9 (by norm_num)
  have hS9 : (3666417867/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2054189447/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-8069942767/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2026225213/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp102 rp103 h1 h2
  have hx10r : (29684696760357874809/588800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (207382826962565829/4096000000000000) := imul_nn (29684696760357874809/588800000000000000) (207382826962565829/4096000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (39347/262144) (95821/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (33/128) (28237/262144) (by norm_num) hx10
  have hc10r : (2334691559/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (397765537/400000000) := cos_encl2 _ (33/128) (isub (2334691559/2500000000) (397765537/400000000) (imul_nn (600837773/625000000) (9669500293/10000000000) pt101.1 hd10.1 (by norm_num)) (imul_px (-68659533/2500000000) (68659533/2500000000) pt101.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (746656053/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (224450981/625000000) := sin_encl2 _ (33/128) (iadd (746656053/5000000000) (224450981/625000000) (imul_nn (2534868197/10000000000) (509931921/2000000000) pt101.2 hd10.1 (by norm_num)) (imul_px (-1041556091/10000000000) (1041556091/10000000000) pt101.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2334691559/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (397765537/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (746656053/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (224450981/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1917737741/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2358128091/10000000000) := imul_nn (1917737741/10000000000) (2358128091/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (153327587/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (8516119/100000000) := imul_nn (153327587/5000000000) (8516119/100000000) hp10 hs10 (by norm_num)
  have hS10 : (698019451/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (10574885879/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7763287593/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1600419263/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp105 rp106 h1 h2
  have hx11r : (154567130336886196923/2944000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (9934480115207346609/188416000000000000) := imul_nn (154567130336886196923/2944000000000000000) (9934480115207346609/188416000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2345595/1048576) (2580869/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4811/2048) (117637/1048576) (by norm_num) hx11
  have hc11r : (-7819750807/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1235563307/2000000000) := cos_encl2 _ (4811/2048) (isub (-7819750807/10000000000) (-1235563307/2000000000) (imul_py (-7020874871/10000000000) (-6976692471/10000000000) pt104.1 hd11.1 (by norm_num)) (imul_px (-24964873/312500000) (24964873/312500000) pt104.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (6288441469/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3954280283/5000000000) := sin_encl2 _ (4811/2048) (iadd (6288441469/10000000000) (3954280283/5000000000) (imul_nn (3538047533/5000000000) (7120906969/10000000000) pt104.2 hd11.1 (by norm_num)) (imul_nx (-787653597/10000000000) (787653597/10000000000) pt104.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-7819750807/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1235563307/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (6288441469/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3954280283/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1747120141/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-237633243/2000000000) := imul_px (-1747120141/10000000000) (-237633243/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1209442471/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (883481187/5000000000) := imul_nn (1209442471/10000000000) (883481187/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3837035467/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (586669979/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-3276922561/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-179234519/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp108 rp109 h1 h2
  have hx12r : (320351680383898374897/5888000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (10294968250075383699/188416000000000000) := imul_nn (320351680383898374897/5888000000000000000) (10294968250075383699/188416000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (4343271/1048576) (4587033/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (8721/2048) (121881/1048576) (by norm_num) hx12
  have hc12r : (-5430988007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3312242423/10000000000) := cos_encl2 _ (8721/2048) (isub (-5430988007/10000000000) (-3312242423/10000000000) (imul_py (-4386430961/10000000000) (-4356799469/10000000000) pt107.1 hd12.1 (by norm_num)) (imul_nx (-522278523/5000000000) (522278523/5000000000) pt107.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2374117351/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2104012701/2500000000) := sin_encl2 _ (8721/2048) (iadd (-2374117351/2500000000) (-2104012701/2500000000) (imul_py (-8986613569/10000000000) (-8925906639/10000000000) pt107.2 hd12.1 (by norm_num)) (imul_nx (-101971167/2000000000) (101971167/2000000000) pt107.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5430988007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3312242423/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2374117351/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2104012701/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-574593691/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-600046143/10000000000) := imul_px (-574593691/5000000000) (-600046143/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-2009435999/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-76232627/500000000) := imul_px (-2009435999/10000000000) (-76232627/500000000) hp12 hs12 (by norm_num)
  have hS12 : (537569617/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (8786673521/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-8563281121/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-739632173/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp111 rp112 h1 h2
  have hx13r : (330670706214462962481/5888000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1062658518796684749/18841600000000000) := imul_nn (330670706214462962481/5888000000000000000) (1062658518796684749/18841600000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (3090259/524288) (3216045/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (12317/2048) (62893/524288) (by norm_num) hx13
  have hc13r : (9252101147/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1244893181/1250000000) := cos_encl2 _ (12317/2048) (isub (9252101147/10000000000) (1244893181/1250000000) (imul_nn (4785470991/5000000000) (9640304613/10000000000) pt110.1 hd13.1 (by norm_num)) (imul_nx (-63768167/2000000000) (63768167/2000000000) pt110.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3814357911/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1482353773/10000000000) := sin_encl2 _ (12317/2048) (iadd (-3814357911/10000000000) (-1482353773/10000000000) (imul_py (-265791779/1000000000) (-1319396947/5000000000) pt110.2 hd13.1 (by norm_num)) (imul_px (-1156440121/10000000000) (1156440121/10000000000) pt110.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (9252101147/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (1244893181/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3814357911/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1482353773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (198295971/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (501126979/2500000000) := imul_nn (198295971/1250000000) (501126979/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-38386379/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-254164779/10000000000) := imul_px (-38386379/500000000) (-254164779/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (4274215853/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (10791181437/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-9331008701/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-3212693471/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp114 rp115 h1 h2
  have hx14r : (4252807898456856501/73600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1366701814574964717/23552000000000000) := imul_nn (4252807898456856501/73600000000000000) (1366701814574964717/23552000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (646993/524288) (776367/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (695/512) (64687/524288) (by norm_num) hx14
  have hc14r : (447823101/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3323416483/10000000000) := cos_encl2 _ (695/512) (isub (447823101/5000000000) (3323416483/10000000000) (imul_nn (420294487/2000000000) (8470361/40000000) pt113.1 hd14.1 (by norm_num)) (imul_px (-1205826233/10000000000) (1205826233/10000000000) pt113.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (9437561593/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (10034488783/10000000000) := sin_encl2 _ (695/512) (iadd (9437561593/10000000000) (10034488783/10000000000) (imul_nn (4849415639/5000000000) (4886609549/5000000000) pt113.2 hd14.1 (by norm_num)) (imul_px (-52253937/2000000000) (52253937/2000000000) pt113.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (447823101/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3323416483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (9437561593/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (10034488783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (2918791/200000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (638638443/10000000000) := imul_nn (2918791/200000000) (638638443/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (1537787463/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (964129883/5000000000) := imul_nn (1537787463/10000000000) (964129883/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (4420155403/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (285745497/250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3896610619/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-256886741/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp117 rp118 h1 h2
  have hx15r : (349119123875774756049/5888000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (43825984309258437/736000000000000) := imul_nn (349119123875774756049/5888000000000000000) (43825984309258437/736000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (2877979/1048576) (3143141/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (735/256) (132581/1048576) (by norm_num) hx15
  have hc15r : (-31169493/31250000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9221488671/10000000000) := cos_encl2 _ (735/256) (isub (-31169493/31250000) (-9221488671/10000000000) (imul_py (-1204547129/1250000000) (-9559349399/10000000000) pt116.1 hd15.1 (by norm_num)) (imul_px (-42232591/1250000000) (42232591/1250000000) pt116.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (358087033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (389053711/1000000000) := sin_encl2 _ (735/256) (iadd (358087033/2500000000) (389053711/1000000000) (imul_nn (2650762919/10000000000) (2672122323/10000000000) pt116.2 hd15.1 (by norm_num)) (imul_nx (-1218414787/10000000000) (1218414787/10000000000) pt116.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-31169493/31250000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9221488671/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (358087033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (389053711/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-458947551/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-716486209/5000000000) := imul_px (-458947551/2500000000) (-716486209/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (222579611/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (358032869/5000000000) := imul_nn (222579611/10000000000) (358032869/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2584365199/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (4998423731/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-7570641627/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-568367967/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-3748817799/10000000000) (-201903531/2500000000) hM hS15 (by norm_num)
  have e2 := imul_px (-41616911861/2500000000) (-6222268167/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-1376842653/500000000) (-2149458627/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-197753318303/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-4343342091/1250000000) := iadd (-197753318303/10000000000) (-4343342091/1250000000) (iadd (-170216465243/10000000000) (-6626075229/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (56585220293/10000000000) (109908232409/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (177614989/10000000000) (2838990611/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (667738833/2000000000) (1074098607/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (10751310903/2500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (13518759729/625000000) := isub (10751310903/2500000000) (13518759729/625000000) (isub (26873114841/5000000000) (219638849829/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (11195097/250000000) (688421327/10000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (4873427457/10000000000) (7872633833/5000000000) hT hi15 (by norm_num)
  have hY := iadd (5321231337/10000000000) (16433688993/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20183208473/5000000000) (-3921904109/1250000000) hT hr15 (by norm_num)
  have v2 := imul_py (-67131163/2500000000) (-2173629/312500000) hM hi15 (by norm_num)
  have hYI := isub (-20148430409/5000000000) (-1555335411/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1209388488493/2500000000) (-4795955596231/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (27369013247/5000000000) (82457169243/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (137449441747/2000000000) (888073416003/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (9518413/78125000) (47235803/80000000) hwi hi15 (by norm_num)
  have hZ := iadd (688465565599/10000000000) (446988945689/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3027481271/2000000000) (-3921904109/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-346400664217/10000000000) (-53374096549/5000000000) hw hi15 (by norm_num)
  have hZI := isub (91610786743/10000000000) (338556855999/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-202145354103/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-6488161711/2000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (59067546537/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (29791182187/1250000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6488161711/2000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (6488161711/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (59067546537/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (5/8) (11/16) (517875/23552) (771975/4194304) (6488161711/2000000000) (59067546537/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (128919/5888) ≤ t) (h4 : t ≤ (517875/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (128919/5888) ≤ t ∧ t ≤ (517875/23552) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp119 rp120 h1 h2
  have hx2r : (44679920685243762933/2944000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1435854384531767631/94208000000000000) := imul_nn (44679920685243762933/2944000000000000000) (1435854384531767631/94208000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (684249/262144) (701223/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1353/512) (8487/262144) (by norm_num) hx2
  have hc2r : (-8935481519/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8621008679/10000000000) := cos_encl2 _ (1353/512) (isub (-8935481519/10000000000) (-8621008679/10000000000) (imul_py (-8780545959/10000000000) (-8775944239/10000000000) pt77.1 hd2.1 (by norm_num)) (imul_px (-3873389/250000000) (3873389/250000000) pt77.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (899764713/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2534938929/5000000000) := sin_encl2 _ (1353/512) (iadd (899764713/2000000000) (2534938929/5000000000) (imul_nn (298943543/625000000) (957120947/2000000000) pt77.2 hd2.1 (by norm_num)) (imul_nx (-284273123/10000000000) (284273123/10000000000) pt77.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8935481519/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8621008679/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (899764713/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2534938929/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2774150081/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2563040619/5000000000) := imul_px (-2774150081/5000000000) (-2563040619/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1337507937/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (629606901/2000000000) := imul_nn (1337507937/5000000000) (629606901/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (2225849919/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2436959381/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1337507937/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (629606901/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp121 rp122 h1 h2
  have hx3r : (70815998821341960291/2944000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4551550711955662857/188416000000000000) := imul_nn (70815998821341960291/2944000000000000000) (4551550711955662857/188416000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2728577/524288) (2782591/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2691/512) (27007/524288) (by norm_num) hx3
  have hc3r : (4723335003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (561199389/1000000000) := cos_encl2 _ (2691/512) (isub (4723335003/10000000000) (561199389/1000000000) (imul_nn (129105853/250000000) (5171094773/10000000000) pt80.1 hd3.1 (by norm_num)) (imul_nx (-440899117/10000000000) (440899117/10000000000) pt80.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-882556487/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8281464689/10000000000) := sin_encl2 _ (2691/512) (iadd (-882556487/1000000000) (-8281464689/10000000000) (imul_py (-8559192653/10000000000) (-4273918453/5000000000) pt80.2 hd3.1 (by norm_num)) (imul_px (-266372217/10000000000) (266372217/10000000000) pt80.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4723335003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (561199389/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-882556487/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8281464689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1036042747/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2636917109/10000000000) := imul_nn (1036042747/5000000000) (2636917109/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-129590099/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-454125709/1250000000) := imul_px (-129590099/312500000) (-454125709/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (1630946333/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7510835871/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-735933647/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-484971167/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp123 rp124 h1 h2
  have hx4r : (89359841370547473201/2944000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (287170876906169577/9420800000000000) := imul_nn (89359841370547473201/2944000000000000000) (287170876906169577/9420800000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (684249/131072) (701223/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (1353/256) (8487/131072) (by norm_num) hx4
  have hc4r : (2432034353/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1490941247/2500000000) := cos_encl2 _ (1353/256) (isub (2432034353/5000000000) (1490941247/2500000000) (imul_nn (1352059057/2500000000) (2709798733/5000000000) pt83.1 hd4.1 (by norm_num)) (imul_nx (-272083761/5000000000) (272083761/5000000000) pt83.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-8754967037/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8035504279/10000000000) := sin_encl2 _ (1353/256) (iadd (-8754967037/10000000000) (-8035504279/10000000000) (imul_py (-4202022231/5000000000) (-4193213427/5000000000) pt83.2 hd4.1 (by norm_num)) (imul_px (-14036903/400000000) (14036903/400000000) pt83.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2432034353/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1490941247/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-8754967037/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8035504279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (429926807/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1149673393/5000000000) := imul_nn (429926807/2500000000) (1149673393/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3375502783/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-355122317/1250000000) := imul_px (-3375502783/10000000000) (-355122317/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (103043657/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9810182657/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4847370077/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-3325949703/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp125 rp126 h1 h2
  have hx5r : (207487126232971456473/5888000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (666790127121816357/18841600000000000) := imul_nn (207487126232971456473/5888000000000000000) (666790127121816357/18841600000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4008251/1048576) (4166341/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7983/2048) (79045/1048576) (by norm_num) hx5
  have hc5r : (-7790749053/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6735409603/10000000000) := cos_encl2 _ (7983/2048) (isub (-7790749053/10000000000) (-6735409603/10000000000) (imul_py (-7273412347/10000000000) (-7252746309/10000000000) pt86.1 hd5.1 (by norm_num)) (imul_nx (-258668353/5000000000) (258668353/5000000000) pt86.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1482210571/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6294967611/10000000000) := sin_encl2 _ (7983/2048) (iadd (-1482210571/2000000000) (-6294967611/10000000000) (imul_py (-428922491/625000000) (-684326061/1000000000) pt86.2 hd5.1 (by norm_num)) (imul_nx (-548292999/10000000000) (548292999/10000000000) pt86.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-7790749053/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6735409603/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1482210571/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6294967611/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2576544047/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-125897259/625000000) := imul_px (-2576544047/10000000000) (-125897259/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-2450971529/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1882633341/10000000000) := imul_px (-2450971529/10000000000) (-1882633341/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (5666948513/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7795826513/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3649170803/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1302145761/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp127 rp128 h1 h2
  have hx6r : (230991839013291212199/5888000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1484651896203103827/37683200000000000) := imul_nn (230991839013291212199/5888000000000000000) (1484651896203103827/37683200000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1606245/1048576) (1782171/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3309/2048) (87963/1048576) (by norm_num) hx6
  have hc6r : (-643573137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (390502163/10000000000) := cos_encl2 _ (3309/2048) (isub (-643573137/5000000000) (390502163/10000000000) (imul_py (-22455609/500000000) (-447531931/10000000000) pt89.1 hd6.1 (by norm_num)) (imul_px (-419017047/5000000000) (419017047/5000000000) pt89.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9917084149/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10027584969/10000000000) := sin_encl2 _ (3309/2048) (iadd (9917084149/10000000000) (10027584969/10000000000) (imul_nn (77771557/78125000) (4994954911/5000000000) pt89.2 hd6.1 (by norm_num)) (imul_nx (-37675147/10000000000) (37675147/10000000000) pt89.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-643573137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (390502163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9917084149/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (10027584969/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-2347087/62500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (22786347/2000000000) := imul_px (-2347087/62500000) (22786347/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (2586844331/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (45712781/156250000) := imul_nn (2586844331/10000000000) (45712781/156250000) hp6 hs6 (by norm_num)
  have hS6 : (5291414593/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (988719781/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-188459891/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-114148253/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp129 rp130 h1 h2
  have hx7r : (250864790505941486301/5888000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2015476436884963293/47104000000000000) := imul_nn (250864790505941486301/5888000000000000000) (2015476436884963293/47104000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2572679/524288) (2668153/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2559/512) (47737/524288) (by norm_num) hx7
  have hc7r : (386518599/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3691501367/10000000000) := cos_encl2 _ (2559/512) (isub (386518599/2000000000) (3691501367/10000000000) (imul_nn (561241379/2000000000) (2817887467/10000000000) pt92.1 hd7.1 (by norm_num)) (imul_nx (-8736139/100000000) (8736139/100000000) pt92.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-985133649/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9298421217/10000000000) := sin_encl2 _ (2559/512) (iadd (-985133649/1000000000) (-9298421217/10000000000) (imul_py (-9594764731/10000000000) (-597187061/625000000) pt92.2 hd7.1 (by norm_num)) (imul_px (-256571759/10000000000) (256571759/10000000000) pt92.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (386518599/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3691501367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-985133649/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9298421217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (449072639/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (121090033/1250000000) := imul_nn (449072639/10000000000) (121090033/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (-1292589157/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-540163729/2500000000) := imul_px (-1292589157/5000000000) (-540163729/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (89695113/156250000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (554904907/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7296675589/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-555452497/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp131 rp132 h1 h2
  have hx8r : (268079524111702238019/5888000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (8615126307183251961/188416000000000000) := imul_nn (268079524111702238019/5888000000000000000) (8615126307183251961/188416000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (202819/131072) (228285/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (421/256) (12733/131072) (by norm_num) hx8
  have hc8r : (-341098493/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (58901503/2500000000) := cos_encl2 _ (421/256) (isub (-341098493/2000000000) (58901503/2500000000) (imul_py (-736681273/10000000000) (-36660259/500000000) pt95.1 hd8.1 (by norm_num)) (imul_px (-121101399/1250000000) (121101399/1250000000) pt95.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (307943923/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5022196541/5000000000) := sin_encl2 _ (421/256) (iadd (307943923/312500000) (5022196541/5000000000) (imul_nn (4962885249/5000000000) (249320703/250000000) pt95.2 hd8.1 (by norm_num)) (imul_nx (-35782481/5000000000) (35782481/5000000000) pt95.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-341098493/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (58901503/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (307943923/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (5022196541/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-408296573/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (56404311/10000000000) := imul_px (-408296573/10000000000) (56404311/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (517897559/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2404637577/10000000000) := imul_nn (517897559/2500000000) (2404637577/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5332190659/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8934882823/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5225085353/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2038982399/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp133 rp134 h1 h2
  have hx9r : (70815998821371869499/1472000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (9103101423907650873/188416000000000000) := imul_nn (70815998821371869499/1472000000000000000) (9103101423907650873/188416000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1081709/262144) (1135507/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (8661/2048) (26899/262144) (by norm_num) hx9
  have hc9r : (-1389085163/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928693027/2500000000) := cos_encl2 _ (8661/2048) (isub (-1389085163/2500000000) (-928693027/2500000000) (imul_py (-4647790677/10000000000) (-4623322083/10000000000) pt98.1 hd9.1 (by norm_num)) (imul_nx (-36341999/400000000) (36341999/400000000) pt98.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-58319899/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4165368023/5000000000) := sin_encl2 _ (8661/2048) (iadd (-58319899/62500000) (-4165368023/5000000000) (imul_py (-1106783359/1250000000) (-4403826507/5000000000) pt98.2 hd9.1 (by norm_num)) (imul_nx (-59614621/1250000000) (59614621/1250000000) pt98.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1389085163/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-928693027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-58319899/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4165368023/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1226725661/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-357453811/5000000000) := imul_px (-1226725661/10000000000) (-357453811/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2060133347/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-801624773/5000000000) := imul_px (-2060133347/10000000000) (-801624773/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2052732499/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8219975201/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-72852187/100000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-728446389/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp135 rp136 h1 h2
  have hx10r : (29684696760357874809/588800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (207382826962565829/4096000000000000) := imul_nn (29684696760357874809/588800000000000000) (207382826962565829/4096000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (39347/262144) (95821/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (33/128) (28237/262144) (by norm_num) hx10
  have hc10r : (2334691559/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (397765537/400000000) := cos_encl2 _ (33/128) (isub (2334691559/2500000000) (397765537/400000000) (imul_nn (600837773/625000000) (9669500293/10000000000) pt101.1 hd10.1 (by norm_num)) (imul_px (-68659533/2500000000) (68659533/2500000000) pt101.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (746656053/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (224450981/625000000) := sin_encl2 _ (33/128) (iadd (746656053/5000000000) (224450981/625000000) (imul_nn (2534868197/10000000000) (509931921/2000000000) pt101.2 hd10.1 (by norm_num)) (imul_px (-1041556091/10000000000) (1041556091/10000000000) pt101.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2334691559/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (397765537/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (746656053/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (224450981/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (66427681/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2042055317/10000000000) := imul_nn (66427681/400000000) (2042055317/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (265552369/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (737465711/10000000000) := imul_nn (265552369/10000000000) (737465711/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (5766157023/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5131015259/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7019666331/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1452383117/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-3206884537/10000000000) (-288307851/2000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-38588120979/2500000000) (-6360046843/1000000000) hT hI10 (by norm_num)
  have e3 := icmul (66427681/40000000) (2042055317/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-140952448203/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-8924290903/2000000000) := iadd (-140952448203/10000000000) (-8924290903/2000000000) (iadd (-157559368453/10000000000) (-13008401537/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (63125611179/5000000000) (56411865813/2500000000) hT hS10 (by norm_num)
  have f2 := imul_nx (363095779/5000000000) (2193645729/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (265552369/1000000000) (737465711/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (116682919519/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (55566437001/2500000000) := isub (116682919519/10000000000) (55566437001/2500000000) (isub (124057576629/10000000000) (112460635847/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-638142287/10000000000) (-207586503/5000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (1453581261/2500000000) (4053955663/2500000000) hT hi10 (by norm_num)
  have hY := iadd (5176182757/10000000000) (7900324823/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (290889613/80000000) (701592087/156250000) hT hr10 (by norm_num)
  have v2 := imul_py (-46091607/2000000000) (-16597023/2500000000) hM hi10 (by norm_num)
  have hYI := isub (36427589717/10000000000) (45132351603/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1209329894743/2500000000) (-4795721221231/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (82107039741/10000000000) (27485723081/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-987807416627/10000000000) (-398210799311/5000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (2180371891/10000000000) (4053955663/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-7700211287/78125000) (-3079350341/39062500) g1 g2 (by norm_num)
  have g3 := imul_nn (13635450609/10000000000) (701592087/312500000) hwi hr10 (by norm_num)
  have g4 := imul_py (-71347146453/2000000000) (-7959469571/625000000) hw hi10 (by norm_num)
  have hZI := isub (28197392749/2000000000) (379186679049/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-157066331733/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-2688941331/500000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (95291635081/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (207211842139/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2688941331/500000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (2688941331/500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (95291635081/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (11/16) (3/4) (517875/23552) (1722623/8388608) (2688941331/500000000) (95291635081/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (517875/23552) ≤ t) (h4 : t ≤ (260037/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (517875/23552) ≤ t ∧ t ≤ (260037/11776) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2r : (1435854384527997501/94208000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (90121956695748795429/5888000000000000000) := imul_nn (1435854384527997501/94208000000000000) (90121956695748795429/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2804887/1048576) (2873193/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5545/2048) (34153/1048576) (by norm_num) hx2
  have hc2r : (-4604792777/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4465403519/5000000000) := cos_encl2 _ (5545/2048) (isub (-4604792777/5000000000) (-4465403519/5000000000) (imul_py (-4536301243/5000000000) (-4533895053/5000000000) pt137.1 hd2.1 (by norm_num)) (imul_px (-34245767/2500000000) (34245767/2500000000) pt137.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1953981763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (562649863/1250000000) := sin_encl2 _ (5545/2048) (iadd (1953981763/5000000000) (562649863/1250000000) (imul_nn (4203465801/10000000000) (4205696629/10000000000) pt137.2 hd2.1 (by norm_num)) (imul_nx (-11820091/400000000) (11820091/400000000) pt137.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4604792777/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4465403519/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1953981763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (562649863/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2985839349/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2772697489/5000000000) := imul_px (-2985839349/5000000000) (-2772697489/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2426566963/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2918667019/10000000000) := imul_nn (2426566963/10000000000) (2918667019/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2014160651/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2227302511/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2426566963/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2918667019/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (2275775355974059227/94208000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (285679843708620492963/11776000000000000000) := imul_nn (2275775355974059227/94208000000000000) (285679843708620492963/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5565175/1048576) (5673225/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (10975/2048) (54025/1048576) (by norm_num) hx3
  have hc3r : (5604700817/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3217597947/5000000000) := cos_encl2 _ (10975/2048) (isub (5604700817/10000000000) (3217597947/5000000000) (imul_nn (6015950649/10000000000) (3011973031/5000000000) pt138.1 hd3.1 (by norm_num)) (imul_nx (-51406229/1250000000) (51406229/1250000000) pt138.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-64783997/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1532204557/2000000000) := sin_encl2 _ (10975/2048) (iadd (-64783997/78125000) (-1532204557/2000000000) (imul_py (-7981984331/10000000000) (-797139007/1000000000) pt138.2 hd3.1 (by norm_num)) (imul_px (-62073457/2000000000) (62073457/2000000000) pt138.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (5604700817/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3217597947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-64783997/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1532204557/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2633488629/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (323862819/1000000000) := imul_nn (2633488629/10000000000) (323862819/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2086637621/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-719939103/2000000000) := imul_px (-2086637621/5000000000) (-719939103/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (6661809931/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1923308303/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1746708279/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-42564281/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp84 rp85 h1 h2
  have hx4r : (2871708769057921497/94208000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (18024391339138213443/588800000000000000) := imul_nn (2871708769057921497/94208000000000000) (18024391339138213443/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5609629/1048576) (5745507/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11089/2048) (67939/1048576) (by norm_num) hx4
  have hc4r : (1487622221/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6953346779/10000000000) := cos_encl2 _ (11089/2048) (isub (1487622221/2500000000) (6953346779/10000000000) (imul_nn (6445139491/10000000000) (1614674043/2500000000) pt139.1 hd4.1 (by norm_num)) (imul_nx (-494650607/10000000000) (494650607/10000000000) pt139.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-8052947081/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3599991457/5000000000) := sin_encl2 _ (11089/2048) (iadd (-8052947081/10000000000) (-3599991457/5000000000) (imul_py (-7634477309/10000000000) (-3809226343/5000000000) pt139.2 hd4.1 (by norm_num)) (imul_px (-104617443/2500000000) (104617443/2500000000) pt139.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1487622221/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6953346779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-8052947081/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3599991457/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2294226371/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (292352327/1000000000) := imul_nn (2294226371/10000000000) (292352327/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3385848417/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-111038881/400000000) := imul_px (-3385848417/10000000000) (-111038881/400000000) hp4 hs4 (by norm_num)
  have hS4 : (4478018151/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5308378241/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-641569587/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-3457000521/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp87 rp88 h1 h2
  have hx5r : (6667901271210610881/188416000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41851340643585749463/1177600000000000000) := imul_nn (6667901271210610881/188416000000000000) (41851340643585749463/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (2083037/524288) (2161955/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (8291/2048) (39459/524288) (by norm_num) hx5
  have hc5r : (-337789861/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2776479883/5000000000) := cos_encl2 _ (8291/2048) (isub (-337789861/500000000) (-2776479883/5000000000) (imul_py (-1540776509/2500000000) (-122913019/200000000) pt140.1 hd5.1 (by norm_num)) (imul_nx (-37043199/625000000) (37043199/625000000) pt140.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-41694399/50000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3694439991/5000000000) := sin_encl2 _ (8291/2048) (iadd (-41694399/50000000) (-3694439991/5000000000) (imul_py (-7875031683/10000000000) (-7852728099/10000000000) pt140.2 hd5.1 (by norm_num)) (imul_nx (-463848117/10000000000) (463848117/10000000000) pt140.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-337789861/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2776479883/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-41694399/50000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3694439991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-494140601/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1836464303/10000000000) := imul_px (-494140601/2000000000) (-1836464303/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3049661603/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2443636349/10000000000) := imul_px (-3049661603/10000000000) (-2443636349/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (6485333297/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8780292179/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-8182218299/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-590063687/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp90 rp91 h1 h2
  have hx6r : (7423259481007962303/188416000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (93184751419977434193/2355200000000000000) := imul_nn (7423259481007962303/188416000000000000) (93184751419977434193/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1781527/1048576) (1957097/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3651/2048) (87785/1048576) (by norm_num) hx6
  have hc6r : (-292181337/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-638766673/5000000000) := cos_encl2 _ (3651/2048) (isub (-292181337/1000000000) (-638766673/5000000000) (imul_py (-52583971/250000000) (-523996969/2500000000) pt141.1 hd6.1 (by norm_num)) (imul_px (-81845453/1000000000) (81845453/1000000000) pt141.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9565942373/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9952381439/10000000000) := sin_encl2 _ (3651/2048) (iadd (9565942373/10000000000) (9952381439/10000000000) (imul_nn (608877/625000) (2444072953/2500000000) pt141.2 hd6.1 (by norm_num)) (imul_nx (-176089627/10000000000) (176089627/10000000000) pt141.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-292181337/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-638766673/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9565942373/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9952381439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-190694483/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-372728899/10000000000) := imul_px (-190694483/2000000000) (-372728899/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2790927679/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (811937653/2500000000) := imul_nn (2790927679/10000000000) (811937653/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2765930441/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (105094541/125000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-269564531/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1326443129/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp93 rp94 h1 h2
  have hx7r : (8061905747532292197/188416000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (126502159357532029887/2944000000000000000) := imul_nn (8061905747532292197/188416000000000000) (126502159357532029887/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5335869/1048576) (5526723/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (663/128) (95427/1048576) (by norm_num) hx7
  have hc7r : (1836806343/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2658627203/5000000000) := cos_encl2 _ (663/128) (isub (1836806343/5000000000) (2658627203/5000000000) (imul_nn (4486106277/10000000000) (900952163/2000000000) pt142.1 hd7.1 (by norm_num)) (imul_nx (-812493591/10000000000) (812493591/10000000000) pt142.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1167230811/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8480952437/10000000000) := sin_encl2 _ (663/128) (iadd (-1167230811/1250000000) (-8480952437/10000000000) (imul_py (-1115985621/1250000000) (-8890913957/10000000000) pt142.2 hd7.1 (by norm_num)) (imul_px (-5124519/125000000) (5124519/125000000) pt142.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1836806343/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2658627203/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1167230811/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8480952437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (964024837/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1575801/10000000) := imul_nn (964024837/10000000000) (1575801/10000000) hp7 hc7 (by norm_num)
  have hi7 : (-691832039/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2225560911/10000000000) := imul_px (-691832039/2500000000) (-2225560911/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (6495885719/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (249584107/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1019827347/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4878447169/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8r : (8615126307175686843/188416000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (540731740174031206899/11776000000000000000) := imul_nn (8615126307175686843/188416000000000000) (540731740174031206899/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (228283/131072) (253765/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1883/1024) (12741/131072) (by norm_num) hx8
  have hc8r : (-3586059629/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-849430167/5000000000) := cos_encl2 _ (1883/1024) (isub (-3586059629/10000000000) (-849430167/5000000000) (imul_py (-2648716933/10000000000) (-263620303/1000000000) pt143.1 hd8.1 (by norm_num)) (imul_px (-117167837/1250000000) (117167837/1250000000) pt143.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (116747593/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9900308133/10000000000) := sin_encl2 _ (1883/1024) (iadd (116747593/125000000) (9900308133/10000000000) (imul_nn (383891157/400000000) (1205354581/1250000000) pt143.2 hd8.1 (by norm_num)) (imul_nx (-51494297/2000000000) (51494297/2000000000) pt143.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3586059629/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-849430167/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (116747593/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9900308133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-977656879/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-406708327/10000000000) := imul_px (-977656879/10000000000) (-406708327/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2235956297/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2699091857/10000000000) := imul_nn (2235956297/10000000000) (2699091857/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (137955721/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9576655953/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5922662479/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-136209707/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp99 rp100 h1 h2
  have hx9r : (2275775355975020403/47104000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (571359687417010333107/11776000000000000000) := imul_nn (2275775355975020403/47104000000000000) (571359687417010333107/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4541861/1048576) (4757083/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9081/2048) (107611/1048576) (by norm_num) hx9
  have hc9r : (-746810283/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1746044063/10000000000) := cos_encl2 _ (9081/2048) (isub (-746810283/2000000000) (-1746044063/10000000000) (imul_py (-85852543/312500000) (-1366407051/5000000000) pt144.1 hd9.1 (by norm_num)) (imul_nx (-986770039/10000000000) (986770039/10000000000) pt144.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9897161527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4641321657/5000000000) := sin_encl2 _ (9081/2048) (iadd (-9897161527/10000000000) (-4641321657/5000000000) (imul_py (-9615219449/10000000000) (-597786587/625000000) pt144.2 hd9.1 (by norm_num)) (imul_nx (-140971039/5000000000) (140971039/5000000000) pt144.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-746810283/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1746044063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9897161527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4641321657/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-945755809/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-385490073/10000000000) := imul_px (-945755809/10000000000) (-385490073/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-100269621/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-204941383/1000000000) := imul_px (-100269621/400000000) (-204941383/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (4572473031/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (229779147/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2107350751/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2114384571/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp102 rp103 h1 h2
  have hx10r : (953961004027045473/18841600000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13016463474502710711/256000000000000000) := imul_nn (953961004027045473/18841600000000000) (13016463474502710711/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (382819/1048576) (608413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (121/256) (112797/1048576) (by norm_num) hx10
  have hc10r : (2090596001/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1174168063/1250000000) := cos_encl2 _ (121/256) (isub (2090596001/2500000000) (1174168063/1250000000) (imul_nn (1106513357/1250000000) (2225905413/2500000000) pt145.1 hd10.1 (by norm_num)) (imul_px (-122430713/2500000000) (122430713/2500000000) pt145.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3568412151/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (688788247/1250000000) := sin_encl2 _ (121/256) (iadd (3568412151/10000000000) (688788247/1250000000) (imul_nn (905237799/2000000000) (1138132283/2500000000) pt145.2 hd10.1 (by norm_num)) (imul_px (-239444211/2500000000) (239444211/2500000000) pt145.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2090596001/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1174168063/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3568412151/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (688788247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (85861767/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (11137571/50000000) := imul_nn (85861767/500000000) (11137571/50000000) hp10 hc10 (by norm_num)
  have hi10 : (732781877/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (326675041/2500000000) := imul_nn (732781877/10000000000) (326675041/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (6289708371/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (142733501/125000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7696621127/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1461034489/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp105 rp106 h1 h2
  have hx11r : (4967240057599884531/94208000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (623541493052901952731/11776000000000000000) := imul_nn (4967240057599884531/94208000000000000) (623541493052901952731/11776000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (80635/32768) (87973/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (5269/2048) (3669/32768) (by norm_num) hx11
  have hc11r : (-9028396061/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7769331027/10000000000) := cos_encl2 _ (5269/2048) (isub (-9028396061/10000000000) (-7769331027/10000000000) (imul_py (-4212635283/5000000000) (-4186228261/5000000000) pt146.1 hd11.1 (by norm_num)) (imul_px (-120625099/2000000000) (120625099/2000000000) pt146.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (68896961/156250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (253196373/400000000) := sin_encl2 _ (5269/2048) (iadd (68896961/156250000) (253196373/400000000) (imul_nn (214110983/400000000) (2693270127/5000000000) pt146.2 hd11.1 (by norm_num)) (imul_nx (-943369071/10000000000) (943369071/10000000000) pt146.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-9028396061/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7769331027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (68896961/156250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (253196373/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2017160519/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-747129393/5000000000) := imul_px (-2017160519/10000000000) (-747129393/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (848051511/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (353563443/2500000000) := imul_nn (848051511/10000000000) (353563443/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1068136963/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4962210647/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-428035601/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-753907603/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp108 rp109 h1 h2
  have hx12r : (10294968250067802009/188416000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (646167670491154369041/11776000000000000000) := imul_nn (10294968250067802009/188416000000000000) (646167670491154369041/11776000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (573319/131072) (603769/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (2299/512) (15225/131072) (by norm_num) hx12
  have hc12r : (-3336347477/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1055424087/10000000000) := cos_encl2 _ (2299/512) (isub (-3336347477/10000000000) (-1055424087/10000000000) (imul_py (-2203317889/10000000000) (-87538147/400000000) pt147.1 hd12.1 (by norm_num)) (imul_nx (-283257397/2500000000) (283257397/2500000000) pt147.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-5005090913/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294766029/312500000) := sin_encl2 _ (2299/512) (iadd (-5005090913/5000000000) (-294766029/312500000) (imul_py (-4877124929/5000000000) (-302763903/312500000) pt147.2 hd12.1 (by norm_num)) (imul_nx (-3998937/156250000) (3998937/156250000) pt147.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-3336347477/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1055424087/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-5005090913/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-294766029/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-35298259/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-7648029/400000000) := imul_px (-35298259/500000000) (-7648029/400000000) hp12 hc12 (by norm_num)
  have hi12 : (-264767079/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1708794913/10000000000) := imul_px (-264767079/1250000000) (-1708794913/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (222911417/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (9733220569/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1120838281/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-3216610119/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1824978857/5000000000) (-222911417/2000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-198002326139/10000000000) (-70728683991/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-105894777/125000000) (-22944087/100000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-210123866013/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-4633603111/625000000) := iadd (-210123866013/10000000000) (-4633603111/625000000) (iadd (-201652283853/10000000000) (-17960810269/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39212041467/5000000000) (107464227119/5000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (502595331/5000000000) (3362514843/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (-794301237/312500000) (-5126384739/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (95567107047/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5983522579/250000000) := isub (95567107047/10000000000) (5983522579/250000000) (isub (75061568091/10000000000) (26740407947/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (29875113/5000000000) (264736943/10000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-46772579431/10000000000) (-2348373189/625000000) hT hi12 (by norm_num)
  have hY := iadd (-9342565841/2000000000) (-37309234081/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-15589085217/10000000000) (-262764509/625000000) hT hr12 (by norm_num)
  have v2 := imul_nx (53399841/1000000000) (794301237/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-8191693227/5000000000) (-2369115277/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4878701662883/10000000000) (-4836928953971/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (54971446161/10000000000) (10350912343/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (92482432277/10000000000) (344419349761/10000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-17539717287/10000000000) (-2348373189/2500000000) hwi hi12 (by norm_num)
  have hZ := iadd (7494271499/1000000000) (67005171401/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5845906957/10000000000) (-262764509/2500000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (206632989777/2500000000) (258343917719/2500000000) hw hi12 (by norm_num)
  have hZI := isub (-1039221577833/10000000000) (-103447877143/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-190948813453/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-48454666721/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (90719405811/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (120892746051/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (48454666721/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (48454666721/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (90719405811/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (5/8) (11/16) (260037/11776) (3550029/16777216) (48454666721/10000000000) (90719405811/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (517875/23552) ≤ t) (h4 : t ≤ (260037/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (517875/23552) ≤ t ∧ t ≤ (260037/11776) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp119 rp120 h1 h2
  have hx2r : (1435854384527997501/94208000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (90121956695748795429/5888000000000000000) := imul_nn (1435854384527997501/94208000000000000) (90121956695748795429/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2804887/1048576) (2873193/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5545/2048) (34153/1048576) (by norm_num) hx2
  have hc2r : (-4604792777/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4465403519/5000000000) := cos_encl2 _ (5545/2048) (isub (-4604792777/5000000000) (-4465403519/5000000000) (imul_py (-4536301243/5000000000) (-4533895053/5000000000) pt137.1 hd2.1 (by norm_num)) (imul_px (-34245767/2500000000) (34245767/2500000000) pt137.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1953981763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (562649863/1250000000) := sin_encl2 _ (5545/2048) (iadd (1953981763/5000000000) (562649863/1250000000) (imul_nn (4203465801/10000000000) (4205696629/10000000000) pt137.2 hd2.1 (by norm_num)) (imul_nx (-11820091/400000000) (11820091/400000000) pt137.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4604792777/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4465403519/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1953981763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (562649863/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5718499323/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5310288401/10000000000) := imul_px (-5718499323/10000000000) (-5310288401/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (92947539/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (558985043/2000000000) := imul_nn (92947539/400000000) (558985043/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (4281500677/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4689711599/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (92947539/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (558985043/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp121 rp122 h1 h2
  have hx3r : (2275775355974059227/94208000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (285679843708620492963/11776000000000000000) := imul_nn (2275775355974059227/94208000000000000) (285679843708620492963/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5565175/1048576) (5673225/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (10975/2048) (54025/1048576) (by norm_num) hx3
  have hc3r : (5604700817/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3217597947/5000000000) := cos_encl2 _ (10975/2048) (isub (5604700817/10000000000) (3217597947/5000000000) (imul_nn (6015950649/10000000000) (3011973031/5000000000) pt138.1 hd3.1 (by norm_num)) (imul_nx (-51406229/1250000000) (51406229/1250000000) pt138.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-64783997/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1532204557/2000000000) := sin_encl2 _ (10975/2048) (iadd (-64783997/78125000) (-1532204557/2000000000) (imul_py (-7981984331/10000000000) (-797139007/1000000000) pt138.2 hd3.1 (by norm_num)) (imul_px (-62073457/2000000000) (62073457/2000000000) pt138.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (5604700817/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3217597947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-64783997/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1532204557/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (61468323/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1511858217/5000000000) := imul_nn (61468323/250000000) (1511858217/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-77926827/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3360823269/10000000000) := imul_px (-77926827/200000000) (-3360823269/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6740233597/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7713428033/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-12581223/80000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-282949027/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp123 rp124 h1 h2
  have hx4r : (2871708769057921497/94208000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (18024391339138213443/588800000000000000) := imul_nn (2871708769057921497/94208000000000000) (18024391339138213443/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5609629/1048576) (5745507/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11089/2048) (67939/1048576) (by norm_num) hx4
  have hc4r : (1487622221/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6953346779/10000000000) := cos_encl2 _ (11089/2048) (isub (1487622221/2500000000) (6953346779/10000000000) (imul_nn (6445139491/10000000000) (1614674043/2500000000) pt139.1 hd4.1 (by norm_num)) (imul_nx (-494650607/10000000000) (494650607/10000000000) pt139.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-8052947081/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3599991457/5000000000) := sin_encl2 _ (11089/2048) (iadd (-8052947081/10000000000) (-3599991457/5000000000) (imul_py (-7634477309/10000000000) (-3809226343/5000000000) pt139.2 hd4.1 (by norm_num)) (imul_px (-104617443/2500000000) (104617443/2500000000) pt139.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1487622221/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6953346779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-8052947081/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3599991457/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2103814597/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2680882899/10000000000) := imul_nn (2103814597/10000000000) (2680882899/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-620967393/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-509115451/2000000000) := imul_px (-620967393/2000000000) (-509115451/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (4422024097/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2598577733/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-58468623/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-3111475309/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp125 rp126 h1 h2
  have hx5r : (6667901271210610881/188416000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41851340643585749463/1177600000000000000) := imul_nn (6667901271210610881/188416000000000000) (41851340643585749463/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (2083037/524288) (2161955/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (8291/2048) (39459/524288) (by norm_num) hx5
  have hc5r : (-337789861/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2776479883/5000000000) := cos_encl2 _ (8291/2048) (isub (-337789861/500000000) (-2776479883/5000000000) (imul_py (-1540776509/2500000000) (-122913019/200000000) pt140.1 hd5.1 (by norm_num)) (imul_nx (-37043199/625000000) (37043199/625000000) pt140.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-41694399/50000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3694439991/5000000000) := sin_encl2 _ (8291/2048) (iadd (-41694399/50000000) (-3694439991/5000000000) (imul_py (-7875031683/10000000000) (-7852728099/10000000000) pt140.2 hd5.1 (by norm_num)) (imul_nx (-463848117/10000000000) (463848117/10000000000) pt140.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-337789861/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2776479883/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-41694399/50000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3694439991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-446853287/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1660721363/10000000000) := imul_px (-446853287/2000000000) (-1660721363/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-275782097/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1104894629/5000000000) := imul_px (-275782097/1000000000) (-1104894629/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (6609781759/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8733589569/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-743531081/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5321264567/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp127 rp128 h1 h2
  have hx6r : (7423259481007962303/188416000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (93184751419977434193/2355200000000000000) := imul_nn (7423259481007962303/188416000000000000) (93184751419977434193/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1781527/1048576) (1957097/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3651/2048) (87785/1048576) (by norm_num) hx6
  have hc6r : (-292181337/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-638766673/5000000000) := cos_encl2 _ (3651/2048) (isub (-292181337/1000000000) (-638766673/5000000000) (imul_py (-52583971/250000000) (-523996969/2500000000) pt141.1 hd6.1 (by norm_num)) (imul_px (-81845453/1000000000) (81845453/1000000000) pt141.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9565942373/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9952381439/10000000000) := sin_encl2 _ (3651/2048) (iadd (9565942373/10000000000) (9952381439/10000000000) (imul_nn (608877/625000) (2444072953/2500000000) pt141.2 hd6.1 (by norm_num)) (imul_nx (-176089627/10000000000) (176089627/10000000000) pt141.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-292181337/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-638766673/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9565942373/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9952381439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-213114867/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-166620543/5000000000) := imul_px (-213114867/2500000000) (-166620543/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2495249957/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (725919207/2500000000) := imul_nn (2495249957/10000000000) (725919207/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (5757322291/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8400348483/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4940060853/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2417587739/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp129 rp130 h1 h2
  have hx7r : (8061905747532292197/188416000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (126502159357532029887/2944000000000000000) := imul_nn (8061905747532292197/188416000000000000) (126502159357532029887/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5335869/1048576) (5526723/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (663/128) (95427/1048576) (by norm_num) hx7
  have hc7r : (1836806343/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2658627203/5000000000) := cos_encl2 _ (663/128) (isub (1836806343/5000000000) (2658627203/5000000000) (imul_nn (4486106277/10000000000) (900952163/2000000000) pt142.1 hd7.1 (by norm_num)) (imul_nx (-812493591/10000000000) (812493591/10000000000) pt142.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1167230811/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8480952437/10000000000) := sin_encl2 _ (663/128) (iadd (-1167230811/1250000000) (-8480952437/10000000000) (imul_py (-1115985621/1250000000) (-8890913957/10000000000) pt142.2 hd7.1 (by norm_num)) (imul_px (-5124519/125000000) (5124519/125000000) pt142.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1836806343/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2658627203/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1167230811/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8480952437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (170725957/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (174418603/1250000000) := imul_nn (170725957/2000000000) (174418603/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (-1225214379/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-394140277/2000000000) := imul_px (-1225214379/5000000000) (-394140277/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1652738019/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9795697307/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7390489611/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1097072281/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp131 rp132 h1 h2
  have hx8r : (8615126307175686843/188416000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (540731740174031206899/11776000000000000000) := imul_nn (8615126307175686843/188416000000000000) (540731740174031206899/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (228283/131072) (253765/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1883/1024) (12741/131072) (by norm_num) hx8
  have hc8r : (-3586059629/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-849430167/5000000000) := cos_encl2 _ (1883/1024) (isub (-3586059629/10000000000) (-849430167/5000000000) (imul_py (-2648716933/10000000000) (-263620303/1000000000) pt143.1 hd8.1 (by norm_num)) (imul_px (-117167837/1250000000) (117167837/1250000000) pt143.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (116747593/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9900308133/10000000000) := sin_encl2 _ (1883/1024) (iadd (116747593/125000000) (9900308133/10000000000) (imul_nn (383891157/400000000) (1205354581/1250000000) pt143.2 hd8.1 (by norm_num)) (imul_nx (-51494297/2000000000) (51494297/2000000000) pt143.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3586059629/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-849430167/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (116747593/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9900308133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-4292531/50000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-22321323/625000000) := imul_px (-4292531/50000000) (-22321323/625000000) hp8 hc8 (by norm_num)
  have hi8 : (78538057/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1185071749/5000000000) := imul_nn (78538057/400000000) (1185071749/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1438111469/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9438556139/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2713519093/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1009072813/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp133 rp134 h1 h2
  have hx9r : (2275775355975020403/47104000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (571359687417010333107/11776000000000000000) := imul_nn (2275775355975020403/47104000000000000) (571359687417010333107/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4541861/1048576) (4757083/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9081/2048) (107611/1048576) (by norm_num) hx9
  have hc9r : (-746810283/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1746044063/10000000000) := cos_encl2 _ (9081/2048) (isub (-746810283/2000000000) (-1746044063/10000000000) (imul_py (-85852543/312500000) (-1366407051/5000000000) pt144.1 hd9.1 (by norm_num)) (imul_nx (-986770039/10000000000) (986770039/10000000000) pt144.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9897161527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4641321657/5000000000) := sin_encl2 _ (9081/2048) (iadd (-9897161527/10000000000) (-4641321657/5000000000) (imul_py (-9615219449/10000000000) (-597786587/625000000) pt144.2 hd9.1 (by norm_num)) (imul_nx (-140971039/5000000000) (140971039/5000000000) pt144.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-746810283/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1746044063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9897161527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4641321657/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-412200851/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-336026053/10000000000) := imul_px (-412200851/5000000000) (-336026053/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-546272393/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1786444031/10000000000) := imul_px (-546272393/2500000000) (-1786444031/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2464022087/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4551265043/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3806063879/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3804589657/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp135 rp136 h1 h2
  have hx10r : (953961004027045473/18841600000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13016463474502710711/256000000000000000) := imul_nn (953961004027045473/18841600000000000) (13016463474502710711/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (382819/1048576) (608413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (121/256) (112797/1048576) (by norm_num) hx10
  have hc10r : (2090596001/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1174168063/1250000000) := cos_encl2 _ (121/256) (isub (2090596001/2500000000) (1174168063/1250000000) (imul_nn (1106513357/1250000000) (2225905413/2500000000) pt145.1 hd10.1 (by norm_num)) (imul_px (-122430713/2500000000) (122430713/2500000000) pt145.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3568412151/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (688788247/1250000000) := sin_encl2 _ (121/256) (iadd (3568412151/10000000000) (688788247/1250000000) (imul_nn (905237799/2000000000) (1138132283/2500000000) pt145.2 hd10.1 (by norm_num)) (imul_px (-239444211/2500000000) (239444211/2500000000) pt145.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2090596001/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1174168063/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3568412151/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (688788247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (297412829/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (964474159/5000000000) := imul_nn (297412829/2000000000) (964474159/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (317281397/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (282889003/2500000000) := imul_nn (317281397/5000000000) (282889003/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (6415108319/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2757869601/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1744391241/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-534606729/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1723668501/5000000000) (-1603777079/10000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-7703910753/500000000) (-58776210041/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (297412829/200000000) (964474159/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-35663727653/2500000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-2054525197/500000000) := iadd (-35663727653/2500000000) (-2054525197/500000000) (iadd (-78762776031/5000000000) (-754749839/125000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (141059112631/10000000000) (9743860563/400000000) hT hS10 (by norm_num)
  have f2 := imul_nx (668258411/10000000000) (545122263/2500000000) hM hI10 (by norm_num)
  have f3 := icmul (317281397/500000000) (282889003/250000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (127563063459/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (59145656931/2500000000) := isub (127563063459/10000000000) (59145656931/2500000000) (isub (138878623579/10000000000) (15183015979/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-12055927/200000000) (-92941509/2500000000) hM hr10 (by norm_num)
  have u2 := imul_nn (6976566893/5000000000) (24986959129/10000000000) hT hi10 (by norm_num)
  have hY := iadd (3337584359/2500000000) (24615193093/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (16349213317/5000000000) (8518986647/2000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-176805627/5000000000) (-79320349/5000000000) hM hi10 (by norm_num)
  have hYI := isub (8214266833/2500000000) (42948544489/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4878467287883/10000000000) (-4836694578971/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (41228584621/5000000000) (55204865829/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-470515563469/5000000000) (-71924750887/1000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (5232425169/10000000000) (2498695913/2000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-935798701769/10000000000) (-141350805861/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (12261909987/10000000000) (10648733309/5000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-110405179779/2000000000) (-12276745703/400000000) hw hi10 (by norm_num)
  have hZI := isub (159590276281/5000000000) (573323365513/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-81380414837/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-1676727799/312500000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3398394661/312500000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (224931788771/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1676727799/312500000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (1676727799/312500000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (3398394661/312500000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (11/16) (3/4) (260037/11776) (1722623/8388608) (1676727799/312500000) (3398394661/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

end RB2_H2_c11
end EM

#print axioms EM.RB2_H2_c11.tile0
#print axioms EM.RB2_H2_c11.tile1
#print axioms EM.RB2_H2_c11.tile2
#print axioms EM.RB2_H2_c11.tile3
#print axioms EM.RB2_H2_c11.tile4
#print axioms EM.RB2_H2_c11.tile5
#print axioms EM.RB2_H2_c11.tile6
#print axioms EM.RB2_H2_c11.tile7
