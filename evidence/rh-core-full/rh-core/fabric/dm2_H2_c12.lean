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
namespace RB2_H2_c12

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

theorem pt0 : ((-9265227941/10000000000) ≤ Real.cos (1411/512) ∧ Real.cos (1411/512) ≤ (-463261397/500000000)) ∧ ((3762386371/10000000000) ≤ Real.sin (1411/512) ∧ Real.sin (1411/512) ≤ (940596593/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1323511007/2000000000) ≤ Real.cos (2783/512) ∧ Real.cos (2783/512) ≤ (1654388759/2500000000)) ∧ ((-7497197167/10000000000) ≤ Real.sin (2783/512) ∧ Real.sin (2783/512) ≤ (-3748598583/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((3584444879/5000000000) ≤ Real.cos (1411/256) ∧ Real.cos (1411/256) ≤ (7168889759/10000000000)) ∧ ((-6971873467/10000000000) ≤ Real.sin (1411/256) ∧ Real.sin (1411/256) ≤ (-3485936733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2618788651/5000000000) ≤ Real.cos (4261/1024) ∧ Real.cos (4261/1024) ≤ (-5237577301/10000000000)) ∧ ((-8518672667/10000000000) ≤ Real.sin (4261/1024) ∧ Real.sin (4261/1024) ≤ (-4259336333/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-662082441/2000000000) ≤ Real.cos (977/512) ∧ Real.cos (977/512) ≤ (-827603051/2500000000)) ∧ ((471808147/500000000) ≤ Real.sin (977/512) ∧ Real.sin (977/512) ≤ (9436162941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((5675515511/10000000000) ≤ Real.cos (10887/2048) ∧ Real.cos (10887/2048) ≤ (709439439/1250000000)) ∧ ((-8233378631/10000000000) ≤ Real.sin (10887/2048) ∧ Real.sin (10887/2048) ≤ (-823337863/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4018888443/10000000000) ≤ Real.cos (127/64) ∧ Real.cos (127/64) ≤ (-2009444221/5000000000)) ∧ ((4578442303/5000000000) ≤ Real.sin (127/64) ∧ Real.sin (127/64) ≤ (9156884607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-77610617/625000000) ≤ Real.cos (2349/512) ∧ Real.cos (2349/512) ≤ (-1241769871/10000000000)) ∧ ((-620162553/625000000) ≤ Real.sin (2349/512) ∧ Real.sin (2349/512) ≤ (-9922600847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8057894069/10000000000) ≤ Real.cos (649/1024) ∧ Real.cos (649/1024) ≤ (805789407/1000000000)) ∧ ((5922021881/10000000000) ≤ Real.sin (649/1024) ∧ Real.sin (649/1024) ≤ (2961010941/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 9 16 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 8 16 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4603609263/5000000000) ≤ Real.cos (5613/2048) ∧ Real.cos (5613/2048) ≤ (-368288741/400000000)) ∧ ((1951097577/5000000000) ≤ Real.sin (5613/2048) ∧ Real.sin (5613/2048) ≤ (780439031/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 9 16 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 8 16 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-6038459/125000000) ≤ Real.cos (597/128) ∧ Real.cos (597/128) ≤ (-483076719/10000000000)) ∧ ((-9988325029/10000000000) ≤ Real.sin (597/128) ∧ Real.sin (597/128) ≤ (-2497081257/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 9 16 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 8 16 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((4943563141/5000000000) ≤ Real.cos (77/512) ∧ Real.cos (77/512) ≤ (9887126283/10000000000)) ∧ ((1498243597/10000000000) ≤ Real.sin (77/512) ∧ Real.sin (77/512) ≤ (749121799/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 9 16 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 8 16 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9381644943/10000000000) ≤ Real.cos (2855/1024) ∧ Real.cos (2855/1024) ≤ (-4690822471/5000000000)) ∧ ((3461898057/10000000000) ≤ Real.sin (2855/1024) ∧ Real.sin (2855/1024) ≤ (1730949029/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((874133627/1250000000) ≤ Real.cos (11237/2048) ∧ Real.cos (11237/2048) ≤ (6993069017/10000000000)) ∧ ((-7148215563/10000000000) ≤ Real.sin (11237/2048) ∧ Real.sin (11237/2048) ≤ (-3574107781/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((7603052367/10000000000) ≤ Real.cos (2855/512) ∧ Real.cos (2855/512) ≤ (475190773/625000000)) ∧ ((-3247829841/5000000000) ≤ Real.sin (2855/512) ∧ Real.sin (2855/512) ≤ (-6495659681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-4582816007/10000000000) ≤ Real.cos (2169/512) ∧ Real.cos (2169/512) ≤ (-2291408003/5000000000)) ∧ ((-4444035257/5000000000) ≤ Real.sin (2169/512) ∧ Real.sin (2169/512) ≤ (-8888070513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-163433883/400000000) ≤ Real.cos (4079/2048) ∧ Real.cos (4079/2048) ≤ (-2042923537/5000000000)) ∧ ((1825440809/2000000000) ≤ Real.sin (4079/2048) ∧ Real.sin (4079/2048) ≤ (4563602023/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((6398855321/10000000000) ≤ Real.cos (11073/2048) ∧ Real.cos (11073/2048) ≤ (3199427661/5000000000)) ∧ ((-61477619/80000000) ≤ Real.sin (11073/2048) ∧ Real.sin (11073/2048) ≤ (-3842351187/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-977657477/2000000000) ≤ Real.cos (4263/2048) ∧ Real.cos (4263/2048) ≤ (-611035923/1250000000)) ∧ ((8723797707/10000000000) ≤ Real.sin (4263/2048) ∧ Real.sin (4263/2048) ≤ (2180949427/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-219575281/10000000000) ≤ Real.cos (4803/1024) ∧ Real.cos (4803/1024) ≤ (-2744691/125000000)) ∧ ((-1999517809/2000000000) ≤ Real.sin (4803/1024) ∧ Real.sin (4803/1024) ≤ (-2499397261/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((7376514969/10000000000) ≤ Real.cos (759/1024) ∧ Real.cos (759/1024) ≤ (737651497/1000000000)) ∧ ((6751816563/10000000000) ≤ Real.sin (759/1024) ∧ Real.sin (759/1024) ≤ (1687954141/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-9585140741/10000000000) ≤ Real.cos (2921/1024) ∧ Real.cos (2921/1024) ≤ (-479257037/500000000)) ∧ ((1425226033/5000000000) ≤ Real.sin (2921/1024) ∧ Real.sin (2921/1024) ≤ (2850452067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((84790413/1250000000) ≤ Real.cos (4895/1024) ∧ Real.cos (4895/1024) ≤ (135664661/2000000000)) ∧ ((-199539347/200000000) ≤ Real.sin (4895/1024) ∧ Real.sin (4895/1024) ≤ (-9976967349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-2331161733/2500000000) ≤ Real.cos (5677/2048) ∧ Real.cos (5677/2048) ≤ (-9324646931/10000000000)) ∧ ((3612611189/10000000000) ≤ Real.sin (5677/2048) ∧ Real.sin (5677/2048) ≤ (361261119/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp48 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((3404668409/5000000000) ≤ Real.cos (11185/2048) ∧ Real.cos (11185/2048) ≤ (6809336819/10000000000)) ∧ ((-7323450833/10000000000) ≤ Real.sin (11185/2048) ∧ Real.sin (11185/2048) ≤ (-457715677/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((3694904039/5000000000) ≤ Real.cos (5677/1024) ∧ Real.cos (5677/1024) ≤ (7389808079/10000000000)) ∧ ((-673726477/1000000000) ≤ Real.sin (5677/1024) ∧ Real.sin (5677/1024) ≤ (-6737264769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-4913669187/10000000000) ≤ Real.cos (8599/2048) ∧ Real.cos (8599/2048) ≤ (-2456834593/5000000000)) ∧ ((-272172709/312500000) ≤ Real.sin (8599/2048) ∧ Real.sin (8599/2048) ≤ (-8709526687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-1851811309/5000000000) ≤ Real.cos (1997/1024) ∧ Real.cos (1997/1024) ≤ (-3703622617/10000000000)) ∧ ((9288873963/10000000000) ≤ Real.sin (1997/1024) ∧ Real.sin (1997/1024) ≤ (2322218491/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((1208683071/2000000000) ≤ Real.cos (2745/512) ∧ Real.cos (2745/512) ≤ (1510853839/2500000000)) ∧ ((-3983626829/5000000000) ≤ Real.sin (2745/512) ∧ Real.sin (2745/512) ≤ (-7967253657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((-17408843/39062500) ≤ Real.cos (4163/2048) ∧ Real.cos (4163/2048) ≤ (-4456663807/10000000000)) ∧ ((895199127/1000000000) ≤ Real.sin (4163/2048) ∧ Real.sin (4163/2048) ≤ (8951991271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-731633939/10000000000) ≤ Real.cos (9501/2048) ∧ Real.cos (9501/2048) ≤ (-365816969/5000000000)) ∧ ((-9973199677/10000000000) ≤ Real.sin (9501/2048) ∧ Real.sin (9501/2048) ≤ (-2493299919/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((7728349461/10000000000) ≤ Real.cos (11/16) ∧ Real.cos (11/16) ≤ (3864174731/5000000000)) ∧ ((15865177/25000000) ≤ Real.sin (11/16) ∧ Real.sin (11/16) ≤ (6346070801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-4705854519/5000000000) ≤ Real.cos (179/64) ∧ Real.cos (179/64) ≤ (-9411709037/10000000000)) ∧ ((422413693/1250000000) ≤ Real.sin (179/64) ∧ Real.sin (179/64) ≤ (675861909/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 10 16 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 9 16 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((3911533/400000000) ≤ Real.cos (9671/2048) ∧ Real.cos (9671/2048) ≤ (48894163/5000000000)) ∧ ((-9999521861/10000000000) ≤ Real.sin (9671/2048) ∧ Real.sin (9671/2048) ≤ (-499976093/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 10 16 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 9 16 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((9780390569/10000000000) ≤ Real.cos (215/1024) ∧ Real.cos (215/1024) ≤ (978039057/1000000000)) ∧ ((2084216953/10000000000) ≤ Real.sin (215/1024) ∧ Real.sin (215/1024) ≤ (1042108477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 10 16 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 9 16 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((-2756841201/10000000000) ≤ Real.cos (3789/2048) ∧ Real.cos (3789/2048) ≤ (-6892103/25000000)) ∧ ((2403120713/2500000000) ≤ Real.sin (3789/2048) ∧ Real.sin (3789/2048) ≤ (9612482853/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 10 16 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 9 16 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-118623253/125000000) ≤ Real.cos (5777/2048) ∧ Real.cos (5777/2048) ≤ (-9489860239/10000000000)) ∧ ((3153181351/10000000000) ≤ Real.sin (5777/2048) ∧ Real.sin (5777/2048) ≤ (394147669/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((7350205289/10000000000) ≤ Real.cos (5671/1024) ∧ Real.cos (5671/1024) ≤ (735020529/1000000000)) ∧ ((-3390224263/5000000000) ≤ Real.sin (5671/1024) ∧ Real.sin (5671/1024) ≤ (-271217941/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((320342653/400000000) ≤ Real.cos (11553/2048) ∧ Real.cos (11553/2048) ≤ (4004283163/5000000000)) ∧ ((-1197712243/2000000000) ≤ Real.sin (11553/2048) ∧ Real.sin (11553/2048) ≤ (-2994280607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-1951077071/5000000000) ≤ Real.cos (4415/1024) ∧ Real.cos (4415/1024) ≤ (-3902154141/10000000000)) ∧ ((-2301808977/2500000000) ≤ Real.sin (4415/1024) ∧ Real.sin (4415/1024) ≤ (-9207235907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-2418543881/5000000000) ≤ Real.cos (4251/2048) ∧ Real.cos (4251/2048) ≤ (-4837087761/10000000000)) ∧ ((8752290099/10000000000) ≤ Real.sin (4251/2048) ∧ Real.sin (4251/2048) ≤ (87522901/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((3534725767/5000000000) ≤ Real.cos (11259/2048) ∧ Real.cos (11259/2048) ≤ (1413890307/2000000000)) ∧ ((-176817093/250000000) ≤ Real.sin (11259/2048) ∧ Real.sin (11259/2048) ≤ (-7072683719/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-1142313861/2000000000) ≤ Real.cos (2231/1024) ∧ Real.cos (2231/1024) ≤ (-713946163/1250000000)) ∧ ((8208408863/10000000000) ≤ Real.sin (2231/1024) ∧ Real.sin (2231/1024) ≤ (256512777/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((402462979/5000000000) ≤ Real.cos (1227/256) ∧ Real.cos (1227/256) ≤ (804925959/10000000000)) ∧ ((-9967552067/10000000000) ≤ Real.sin (1227/256) ∧ Real.sin (1227/256) ≤ (-4983776033/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((6610096699/10000000000) ≤ Real.cos (869/1024) ∧ Real.cos (869/1024) ≤ (66100967/100000000)) ∧ ((300150953/400000000) ≤ Real.sin (869/1024) ∧ Real.sin (869/1024) ≤ (3751886913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-9843345629/10000000000) ≤ Real.cos (6071/2048) ∧ Real.cos (6071/2048) ≤ (-2460836407/2500000000)) ∧ ((1763107153/10000000000) ≤ Real.sin (6071/2048) ∧ Real.sin (6071/2048) ≤ (881553577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((1825772367/10000000000) ≤ Real.cos (10027/2048) ∧ Real.cos (10027/2048) ≤ (114110773/625000000)) ∧ ((-4915957569/5000000000) ≤ Real.sin (10027/2048) ∧ Real.sin (10027/2048) ≤ (-9831915137/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-9586531421/10000000000) ≤ Real.cos (5843/2048) ∧ Real.cos (5843/2048) ≤ (-479326571/500000000)) ∧ ((1422885741/5000000000) ≤ Real.sin (5843/2048) ∧ Real.sin (5843/2048) ≤ (2845771483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((3844012651/5000000000) ≤ Real.cos (11447/2048) ∧ Real.cos (11447/2048) ≤ (7688025303/10000000000)) ∧ ((-399678909/625000000) ≤ Real.sin (11447/2048) ∧ Real.sin (11447/2048) ≤ (-6394862543/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((4190158467/5000000000) ≤ Real.cos (5843/1024) ∧ Real.cos (5843/1024) ≤ (1676063387/2000000000)) ∧ ((-2728107773/5000000000) ≤ Real.sin (5843/1024) ∧ Real.sin (5843/1024) ≤ (-1091243109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-639887717/2000000000) ≤ Real.cos (1123/256) ∧ Real.cos (1123/256) ≤ (-399929823/1250000000)) ∧ ((-1184295629/1250000000) ≤ Real.sin (1123/256) ∧ Real.sin (1123/256) ≤ (-9474365031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-1387542413/2500000000) ≤ Real.cos (2211/1024) ∧ Real.cos (2211/1024) ≤ (-5550169651/10000000000)) ∧ ((8318390279/10000000000) ≤ Real.sin (2211/1024) ∧ Real.sin (2211/1024) ≤ (207959757/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((3840888327/5000000000) ≤ Real.cos (11445/2048) ∧ Real.cos (11445/2048) ≤ (1536355331/2000000000)) ∧ ((-6402367331/10000000000) ≤ Real.sin (11445/2048) ∧ Real.sin (11445/2048) ≤ (-640236733/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-6477247891/10000000000) ≤ Real.cos (1165/512) ∧ Real.cos (1165/512) ≤ (-647724789/1000000000)) ∧ ((304749759/400000000) ≤ Real.sin (1165/512) ∧ Real.sin (1165/512) ≤ (952342997/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((182097141/1000000000) ≤ Real.cos (5013/1024) ∧ Real.cos (5013/1024) ≤ (1820971411/10000000000)) ∧ ((-614550341/625000000) ≤ Real.sin (5013/1024) ∧ Real.sin (5013/1024) ≤ (-1966561091/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((5763485241/10000000000) ≤ Real.cos (1959/2048) ∧ Real.cos (1959/2048) ≤ (2881742621/5000000000)) ∧ ((4086020003/5000000000) ≤ Real.sin (1959/2048) ∧ Real.sin (1959/2048) ≤ (8172040007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-498946313/500000000) ≤ Real.cos (6301/2048) ∧ Real.cos (6301/2048) ≤ (-9978926259/10000000000)) ∧ ((129773757/2000000000) ≤ Real.sin (6301/2048) ∧ Real.sin (6301/2048) ≤ (324434393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-9539434203/10000000000) ≤ Real.cos (2905/1024) ∧ Real.cos (2905/1024) ≤ (-4769717101/5000000000)) ∧ ((2999865847/10000000000) ≤ Real.sin (2905/1024) ∧ Real.sin (2905/1024) ≤ (374983231/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((7523195151/10000000000) ≤ Real.cos (11395/2048) ∧ Real.cos (11395/2048) ≤ (470199697/625000000)) ∧ ((-6587984117/10000000000) ≤ Real.sin (11395/2048) ∧ Real.sin (11395/2048) ≤ (-1646996029/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((819736537/1000000000) ≤ Real.cos (11619/2048) ∧ Real.cos (11619/2048) ≤ (8197365371/10000000000)) ∧ ((-5727407877/10000000000) ≤ Real.sin (11619/2048) ∧ Real.sin (11619/2048) ≤ (-1431851969/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-888326879/2500000000) ≤ Real.cos (8907/2048) ∧ Real.cos (8907/2048) ≤ (-710661503/2000000000)) ∧ ((-9347406363/10000000000) ≤ Real.sin (8907/2048) ∧ Real.sin (8907/2048) ≤ (-4673703181/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-5196072187/10000000000) ≤ Real.cos (271/128) ∧ Real.cos (271/128) ≤ (-2598036093/5000000000)) ∧ ((8544052541/10000000000) ≤ Real.sin (271/128) ∧ Real.sin (271/128) ≤ (4272026271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((1476645039/2000000000) ≤ Real.cos (1419/256) ∧ Real.cos (1419/256) ≤ (1845806299/2500000000)) ∧ ((-1348895633/2000000000) ≤ Real.sin (1419/256) ∧ Real.sin (1419/256) ≤ (-1686119541/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-6101536063/10000000000) ≤ Real.cos (4561/2048) ∧ Real.cos (4561/2048) ≤ (-3050768031/5000000000)) ∧ ((7922831417/10000000000) ≤ Real.sin (4561/2048) ∧ Real.sin (4561/2048) ≤ (3961415709/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((1314676161/10000000000) ≤ Real.cos (9921/2048) ∧ Real.cos (9921/2048) ≤ (657338081/5000000000)) ∧ ((-4956602329/5000000000) ≤ Real.sin (9921/2048) ∧ Real.sin (9921/2048) ≤ (-9913204657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((3098861701/5000000000) ≤ Real.cos (231/256) ∧ Real.cos (231/256) ≤ (6197723403/10000000000)) ∧ ((7847816551/10000000000) ≤ Real.sin (231/256) ∧ Real.sin (231/256) ≤ (980977069/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-992678183/1000000000) ≤ Real.cos (3093/1024) ∧ Real.cos (3093/1024) ≤ (-9926781829/10000000000)) ∧ ((603945881/5000000000) ≤ Real.sin (3093/1024) ∧ Real.sin (3093/1024) ≤ (1207891763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((239365773/1000000000) ≤ Real.cos (5073/1024) ∧ Real.cos (5073/1024) ≤ (2393657731/10000000000)) ∧ ((-4854647327/5000000000) ≤ Real.sin (5073/1024) ∧ Real.sin (5073/1024) ≤ (-9709294653/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 6 8 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 5 8 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 6 8 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 5 8 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 6 8 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 5 8 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 6 8 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 5 8 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 6 8 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 5 8 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 12 (by norm_num) (3/4) 6 8 (2602157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 5 8 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 13 (by norm_num) (3/4) 6 8 (2450541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 5 8 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (2318053/16777216) ≤ (((14:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 14 (by norm_num) (3/4) 6 8 (2318053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 5 8 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-194486069/200000000) ≤ Real.cos (1729/512) ∧ Real.cos (1729/512) ≤ (-9724303449/10000000000)) ∧ ((-116596767/500000000) ≤ Real.sin (1729/512) ∧ Real.sin (1729/512) ≤ (-2331935339/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (2201157/16777216) ≤ (((15:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 15 (by norm_num) (3/4) 6 8 (2201157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 5 8 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((460837633/5000000000) ≤ Real.cos (615/128) ∧ Real.cos (615/128) ≤ (921675267/10000000000)) ∧ ((-9957435147/10000000000) ≤ Real.sin (615/128) ∧ Real.sin (615/128) ≤ (-4978717573/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (1048575/8388608) ≤ (((16:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 16 (by norm_num) (3/4) 6 8 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((16:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 16 (by norm_num) (5/8) 5 8 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (260037/11776) ≤ t) (h4 : t ≤ (1042347/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (260037/11776) ≤ t ∧ t ≤ (1042347/47104) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (90121956695512161759/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (361249942108021818699/23552000000000000000) := imul_nn (90121956695512161759/5888000000000000000) (361249942108021818699/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (718187/262144) (726677/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1411/512) (4245/262144) (by norm_num) hx2
  have hc2r : (-9326153731/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4601543679/5000000000) := cos_encl2 _ (1411/512) (isub (-9326153731/10000000000) (-4601543679/5000000000) (imul_py (-9265227941/10000000000) (-2316003287/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6092579/1000000000) (6092579/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (451482203/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3912421821/10000000000) := sin_encl2 _ (1411/512) (iadd (451482203/1250000000) (3912421821/10000000000) (imul_nn (3761893073/10000000000) (940596593/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-150035449/10000000000) (150035449/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9326153731/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4601543679/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (451482203/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3912421821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6594588101/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1557916113/2500000000) := imul_px (-6594588101/10000000000) (-1557916113/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2445688483/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2766500653/10000000000) := imul_nn (2445688483/10000000000) (2766500653/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3405411899/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (942083887/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2445688483/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2766500653/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (142839921854073482793/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1145135223257265100653/47104000000000000000) := imul_nn (142839921854073482793/5888000000000000000) (1145135223257265100653/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5672649/1048576) (5726519/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2783/512) (26935/1048576) (by norm_num) hx3
  have hc3r : (6422789657/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1702534293/2500000000) := cos_encl2 _ (2783/512) (isub (6422789657/10000000000) (1702534293/2500000000) (imul_nn (6615371793/10000000000) (1654388759/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-24072767/1250000000) (24072767/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-59899873/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7324737139/10000000000) := sin_encl2 _ (2783/512) (iadd (-59899873/78125000) (-7324737139/10000000000) (imul_py (-7497197167/10000000000) (-1873680929/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-169986577/10000000000) (169986577/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (6422789657/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1702534293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-59899873/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7324737139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (138485047/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3931835677/10000000000) := imul_nn (138485047/400000000) (3931835677/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4426651891/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3948309929/10000000000) := imul_px (-4426651891/10000000000) (-3948309929/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3433769037/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (308006849/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-123810213/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-295452319/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (180243913391145240723/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (72249988421558083533/2355200000000000000) := imul_nn (180243913391145240723/5888000000000000000) (72249988421558083533/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5745497/1048576) (5813415/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1411/256) (33959/1048576) (by norm_num) hx4
  have hc4r : (173483509/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7394679641/10000000000) := cos_encl2 _ (1411/256) (isub (173483509/250000000) (7394679641/10000000000) (imul_nn (3582565121/5000000000) (7168889759/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-112894941/5000000000) (112894941/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1440808777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1684011713/2500000000) := sin_encl2 _ (1411/256) (iadd (-1440808777/2000000000) (-1684011713/2500000000) (imul_py (-6971873467/10000000000) (-696821727/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-116085209/5000000000) (116085209/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (173483509/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (7394679641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1440808777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1684011713/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3181700569/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3697340703/10000000000) := imul_nn (3181700569/10000000000) (3697340703/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1801011401/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1544245057/5000000000) := imul_px (-1801011401/5000000000) (-1544245057/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (10049238643/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1424688991/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-558298621/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-427029939/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (418513406435383447179/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (167759277971287452153/4710400000000000000) := imul_nn (418513406435383447179/11776000000000000000) (167759277971287452153/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4323833/1048576) (4402695/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (4261/1024) (39431/1048576) (by norm_num) hx5
  have hc5r : (-5557916297/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2456767557/5000000000) := cos_encl2 _ (4261/1024) (isub (-5557916297/10000000000) (-2456767557/5000000000) (imul_py (-2618788651/5000000000) (-5233874109/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-64067799/2000000000) (64067799/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-8715628263/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8315694003/10000000000) := sin_encl2 _ (4261/1024) (iadd (-8715628263/10000000000) (-8315694003/10000000000) (imul_py (-8518672667/10000000000) (-8512649599/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-49238899/2500000000) (49238899/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-5557916297/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2456767557/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-8715628263/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8315694003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-497115339/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-397423229/2000000000) := imul_px (-497115339/2000000000) (-397423229/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-779549793/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1681503177/5000000000) := imul_px (-779549793/2000000000) (-1681503177/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1890915487/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9410395783/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-379229407/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-477081609/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (465923757099412863477/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (373527021494476626783/9420800000000000000) := imul_nn (465923757099412863477/11776000000000000000) (373527021494476626783/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (978493/524288) (1022403/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (977/512) (21955/524288) (by norm_num) hx6
  have hc6r : (-463194931/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1456181207/5000000000) := cos_encl2 _ (977/512) (isub (-463194931/1250000000) (-1456181207/5000000000) (imul_py (-662082441/2000000000) (-3307509657/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-395147243/10000000000) (395147243/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (580578943/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9574789231/10000000000) := sin_encl2 _ (977/512) (iadd (580578943/625000000) (9574789231/10000000000) (imul_nn (4713944689/5000000000) (9436162941/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-13862629/1000000000) (13862629/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-463194931/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1456181207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (580578943/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9574789231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1512788807/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-106300467/1000000000) := imul_px (-1512788807/10000000000) (-106300467/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3390556753/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3908892619/10000000000) := imul_nn (3390556753/10000000000) (3908892619/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6050873141/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8347391113/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3045089211/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-5959061/16000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (506008637429653552023/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (507078401534571767697/11776000000000000000) := imul_nn (506008637429653552023/11776000000000000000) (507078401534571767697/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1381595/262144) (1405477/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (10887/2048) (11941/262144) (by norm_num) hx7
  have hc7r : (5294586287/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6050556613/10000000000) := cos_encl2 _ (10887/2048) (isub (5294586287/10000000000) (6050556613/10000000000) (imul_nn (1417406847/2500000000) (709439439/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-375041101/10000000000) (375041101/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-4245952871/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3983154857/5000000000) := sin_encl2 _ (10887/2048) (iadd (-4245952871/5000000000) (-3983154857/5000000000) (imul_py (-8233378631/10000000000) (-328993473/400000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-258527111/10000000000) (258527111/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (5294586287/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (6050556613/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-4245952871/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3983154857/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1772002031/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1143448153/5000000000) := imul_nn (1772002031/10000000000) (1143448153/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-802409973/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-133308971/500000000) := imul_px (-802409973/2500000000) (-133308971/500000000) hp7 hs7 (by norm_num)
  have hS7 : (1955718793/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10634287419/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4649909157/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1278118509/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (540731740173556379337/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2167499652646280746269/47104000000000000000) := imul_nn (540731740173556379337/11776000000000000000) (2167499652646280746269/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (253731/131072) (266461/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (127/64) (6365/131072) (by norm_num) hx8
  have hc8r : (-2231778399/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-713896291/2000000000) := cos_encl2 _ (127/64) (isub (-2231778399/5000000000) (-713896291/2000000000) (imul_py (-4018888443/10000000000) (-401414981/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-88933671/2000000000) (88933671/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1790185237/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2338011559/2500000000) := sin_encl2 _ (127/64) (iadd (1790185237/2000000000) (2338011559/2500000000) (imul_nn (4573043907/5000000000) (9156884607/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-195161629/10000000000) (195161629/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2231778399/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-713896291/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1790185237/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2338011559/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1578106279/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1108196641/10000000000) := imul_px (-1578106279/10000000000) (-1108196641/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1389471617/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3306448993/10000000000) := imul_nn (1389471617/5000000000) (3306448993/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6244768893/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4763045389/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-163021877/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-48189743/156250000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (142839921854133811377/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2290270446513605639517/47104000000000000000) := imul_nn (142839921854133811377/2944000000000000000) (2290270446513605639517/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4756863/1048576) (4864641/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2349/512) (53889/1048576) (by norm_num) hx9
  have hc9r : (-350343537/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-730182179/10000000000) := cos_encl2 _ (2349/512) (isub (-350343537/2000000000) (-730182179/10000000000) (imul_py (-77610617/625000000) (-155016249/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-509947813/10000000000) (509947813/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-399456743/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9845679359/10000000000) := sin_encl2 _ (2349/512) (iadd (-399456743/400000000) (-9845679359/10000000000) (imul_py (-620162553/625000000) (-4954748543/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-63817727/10000000000) (63817727/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-350343537/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-730182179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-399456743/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9845679359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-291953087/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-212162957/10000000000) := imul_px (-291953087/5000000000) (-212162957/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3328807779/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-357597137/1250000000) := imul_px (-3328807779/10000000000) (-357597137/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (5660862719/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9313927821/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9849682859/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-743115081/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (59875731982664934507/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (52175927476695535641/1024000000000000000) := imul_nn (59875731982664934507/1177600000000000000) (52175927476695535641/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (608169/1048576) (720983/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (649/1024) (56407/1048576) (by norm_num) hx10
  have hc10r : (1931916617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4188231383/5000000000) := cos_encl2 _ (649/1024) (isub (1931916617/2500000000) (4188231383/5000000000) (imul_nn (2011558791/2500000000) (805789407/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-39821087/1250000000) (39821087/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5479987747/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (24826123/39062500) := sin_encl2 _ (649/1024) (iadd (5479987747/10000000000) (24826123/39062500) (imul_nn (5913453353/10000000000) (2961010941/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-216732803/5000000000) (216732803/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1931916617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4188231383/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5479987747/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (24826123/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1058079041/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2648871339/10000000000) := imul_nn (1058079041/5000000000) (2648871339/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1500649699/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (125611409/625000000) := imul_nn (1500649699/10000000000) (125611409/625000000) hp10 hs10 (by norm_num)
  have hS10 : (7777020801/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (299069979/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-208725829/250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-491892263/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (311770746526213172529/5888000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2499438943916493390261/47104000000000000000) := imul_nn (311770746526213172529/5888000000000000000) (2499438943916493390261/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2815119/1048576) (2932593/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (5613/2048) (58737/1048576) (by norm_num) hx11
  have hc11r : (-9425803767/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-897418813/1000000000) := cos_encl2 _ (5613/2048) (isub (-9425803767/10000000000) (-897418813/1000000000) (imul_py (-4603609263/5000000000) (-9192773371/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-218585241/10000000000) (218585241/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (21127011/62500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417946417/10000000000) := sin_encl2 _ (5613/2048) (iadd (21127011/62500000) (4417946417/10000000000) (imul_nn (1948036511/5000000000) (780439031/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-257875631/5000000000) (257875631/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-9425803767/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-897418813/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (21127011/62500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4417946417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2841987917/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1164612851/5000000000) := imul_px (-2841987917/10000000000) (-1164612851/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (877353161/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (20813461/156250000) := imul_nn (877353161/10000000000) (20813461/156250000) hp11 hs11 (by norm_num)
  have hS11 : (1233758221/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4816786729/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-7471679999/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-13015383/50000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (646167670490678501331/11776000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2590134991687503251871/47104000000000000000) := imul_nn (646167670490678501331/11776000000000000000) (2590134991687503251871/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (2414879/524288) (2475745/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (597/128) (30433/524288) (by norm_num) hx12
  have hc12r : (-1062862441/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (24380709/2500000000) := cos_encl2 _ (597/128) (isub (-1062862441/10000000000) (24380709/2500000000) (imul_py (-6038459/125000000) (-96452577/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-579785721/10000000000) (579785721/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2003273173/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485864243/2500000000) := sin_encl2 _ (597/128) (iadd (-2003273173/2000000000) (-2485864243/2500000000) (imul_py (-9988325029/10000000000) (-623218613/625000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-7010209/2500000000) (7010209/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1062862441/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (24380709/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2003273173/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2485864243/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-306822143/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (5630487/2000000000) := imul_px (-306822143/10000000000) (5630487/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-5647417/19531250) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2457523651/10000000000) := imul_px (-5647417/19531250) (-2457523651/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (4628210741/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (9661725893/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-10363157503/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-5060600251/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (666981736065981782163/11776000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (267356726790289152321/4710400000000000000) := imul_nn (666981736065981782163/11776000000000000000) (267356726790289152321/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 9 (94791/1048576) (220601/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (77/512) (62905/1048576) (by norm_num) hx13
  have hc13r : (1955890781/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (249425181/250000000) := cos_encl2 _ (77/512) (isub (1955890781/2000000000) (249425181/250000000) (imul_nn (4934667431/5000000000) (9887126283/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-89880957/10000000000) (89880957/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (902410143/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2091381033/10000000000) := sin_encl2 _ (77/512) (iadd (902410143/10000000000) (2091381033/10000000000) (imul_nn (747773789/5000000000) (749121799/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-118627487/2000000000) (118627487/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (1955890781/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (249425181/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (902410143/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2091381033/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (36102831/156250000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1383562711/5000000000) := imul_nn (36102831/156250000) (1383562711/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (42642297/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (290022523/5000000000) := imul_nn (42642297/2000000000) (290022523/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (277551677/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2485770263/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-5074973009/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-896111041/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-3107212829/5000000000) (-3035721467/10000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-112302201321/5000000000) (-24734844893/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (469336803/156250000) (17986315243/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-50195318227/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-66002470553/10000000000) := iadd (-50195318227/2500000000) (-66002470553/10000000000) (iadd (-2308188283/100000000) (-101975101039/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (153222030893/10000000000) (34379181921/1250000000) hT hS13 (by norm_num)
  have f2 := imul_nx (980121451/5000000000) (5074973009/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (554349861/2000000000) (3770292799/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (70303236143/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (270301463161/10000000000) := isub (70303236143/5000000000) (270301463161/10000000000) (isub (37036764471/2500000000) (136536606233/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1383562711/10000000000) (-252719817/2500000000) hM hr13 (by norm_num)
  have u2 := imul_nn (4708124569/10000000000) (320890059/250000000) hT hi13 (by norm_num)
  have hY := iadd (1662280929/5000000000) (2956180773/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (51022129699/10000000000) (61232695361/10000000000) hT hr13 (by norm_num)
  have v2 := imul_py (-290022523/10000000000) (-11660003/1250000000) hM hi13 (by norm_num)
  have hYI := isub (51115409723/10000000000) (15380679471/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4899575274027/10000000000) (-2439155518941/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (3457598479/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-1355773929777/10000000000) (-563586684691/5000000000) hw hr13 (by norm_num)
  have g2 := imul_nn (0) (200556287/1250000000) hwi hi13 (by norm_num)
  have hZ := iadd (-1355773929777/10000000000) (-562784459543/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (7654086921/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_py (-284197436521/10000000000) (-104011194067/10000000000) hw hi13 (by norm_num)
  have hZI := isub (104011194067/10000000000) (145925761721/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-215384492979/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-3743996843/500000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (110511851767/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (246614601399/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3743996843/500000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (3743996843/500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (110511851767/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (1/2) (9/16) (1042347/47104) (4653165/16777216) (3743996843/500000000) (110511851767/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1042347/47104) ≤ t) (h4 : t ≤ (522273/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1042347/47104) ≤ t ∧ t ≤ (522273/23552) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (361249942107073282929/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (181006028716524227841/11776000000000000000) := imul_nn (361249942107073282929/23552000000000000000) (181006028716524227841/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2906425/1048576) (2940615/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2855/1024) (17095/1048576) (by norm_num) hx2
  have hc2r : (-2359521121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2330989657/2500000000) := cos_encl2 _ (2855/1024) (isub (-2359521121/2500000000) (-2330989657/2500000000) (imul_py (-9381644943/10000000000) (-9380398169/10000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-56439541/10000000000) (56439541/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (827122111/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1807423801/5000000000) := sin_encl2 _ (2855/1024) (iadd (827122111/2500000000) (1807423801/5000000000) (imul_nn (865359497/2500000000) (1730949029/5000000000) pt36.2 hd2.1 (by norm_num)) (imul_nx (-19118693/1250000000) (19118693/1250000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2359521121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2330989657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (827122111/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1807423801/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3336867557/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-252540389/400000000) := imul_px (-3336867557/5000000000) (-252540389/400000000) hp2 hc2 (by norm_num)
  have hi2 : (1120134419/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (511216771/2000000000) := imul_nn (1120134419/5000000000) (511216771/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1663132443/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (147459611/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1120134419/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (511216771/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (572567611627683493383/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (573775535840024114727/23552000000000000000) := imul_nn (572567611627683493383/23552000000000000000) (573775535840024114727/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5726391/1048576) (5780297/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (11237/2048) (26953/1048576) (by norm_num) hx3
  have hc3r : (1701754581/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3588404747/5000000000) := cos_encl2 _ (11237/2048) (isub (1701754581/2500000000) (3588404747/5000000000) (imul_nn (6990758801/10000000000) (6993069017/10000000000) pt37.1 hd3.1 (by norm_num)) (imul_nx (-183740477/10000000000) (183740477/10000000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-3663984047/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6966101563/10000000000) := sin_encl2 _ (11237/2048) (iadd (-3663984047/5000000000) (-6966101563/10000000000) (imul_py (-7148215563/10000000000) (-3572927047/5000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-179752531/10000000000) (179752531/10000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1701754581/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3588404747/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-3663984047/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6966101563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (3669239937/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4143534103/10000000000) := imul_nn (3669239937/10000000000) (4143534103/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4230805587/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-375499181/1000000000) := imul_px (-4230805587/10000000000) (-375499181/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (6995504823/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3915012189/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1990536749/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-239781591/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (722499884214631257213/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (36201205743281656647/1177600000000000000) := imul_nn (722499884214631257213/23552000000000000000) (36201205743281656647/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5812851/1048576) (5881229/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2855/512) (34189/1048576) (by norm_num) hx4
  have hc4r : (3693609439/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1562968893/2000000000) := cos_encl2 _ (2855/512) (isub (3693609439/5000000000) (1562968893/2000000000) (imul_nn (303960439/400000000) (475190773/625000000) pt38.1 hd4.1 (by norm_num)) (imul_nx (-211792097/10000000000) (211792097/10000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-6743558507/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6244308097/10000000000) := sin_encl2 _ (2855/512) (iadd (-6743558507/10000000000) (-6244308097/10000000000) (imul_py (-3247829841/5000000000) (-3246103461/5000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-9915953/400000000) (9915953/400000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3693609439/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1562968893/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-6743558507/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6244308097/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3387053709/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (781484633/2000000000) := imul_nn (3387053709/10000000000) (781484633/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1685890029/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2863026973/10000000000) := imul_px (-1685890029/5000000000) (-2863026973/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2595639633/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11737447543/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5362316807/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-253870933/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1677592779710974322949/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (84056596684115953227/2355200000000000000) := imul_nn (1677592779710974322949/47104000000000000000) (84056596684115953227/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4402683/1048576) (4481541/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2169/512) (39429/1048576) (by norm_num) hx5
  have hc5r : (-4917029009/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-849072617/2000000000) := cos_encl2 _ (2169/512) (isub (-4917029009/10000000000) (-849072617/2000000000) (imul_py (-4582816007/10000000000) (-4579576087/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-167106501/5000000000) (167106501/5000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2265098877/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8709461909/10000000000) := sin_encl2 _ (2169/512) (iadd (-2265098877/2500000000) (-8709461909/10000000000) (imul_py (-4444035257/5000000000) (-8881786903/10000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-86162497/5000000000) (86162497/5000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4917029009/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-849072617/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2265098877/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8709461909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-549740769/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1716896151/10000000000) := imul_px (-549740769/2500000000) (-1716896151/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-506491703/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-352225271/1000000000) := imul_px (-506491703/1250000000) (-352225271/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (127868679/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (313142231/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-9414250431/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3792093819/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1867635107470481892987/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (187157518654521758397/4710400000000000000) := imul_nn (1867635107470481892987/47104000000000000000) (187157518654521758397/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (511095/262144) (533129/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4079/2048) (11017/262144) (by norm_num) hx6
  have hc6r : (-4469431697/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1849327091/5000000000) := cos_encl2 _ (4079/2048) (isub (-4469431697/10000000000) (-1849327091/5000000000) (imul_py (-163433883/400000000) (-1020559701/2500000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-191792311/5000000000) (191792311/5000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (2236857437/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9298917979/10000000000) := sin_encl2 _ (4079/2048) (iadd (2236857437/2500000000) (9298917979/10000000000) (imul_nn (9119143681/10000000000) (4563602023/5000000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-171713933/10000000000) (171713933/10000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-4469431697/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1849327091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (2236857437/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9298917979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1824638449/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1349999111/10000000000) := imul_px (-1824638449/10000000000) (-1349999111/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3265788477/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (759253723/2000000000) := imul_nn (3265788477/10000000000) (759253723/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (6358957007/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8670552281/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3074230977/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3787919023/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (2028313606136384787513/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (254074082819507707923/5888000000000000000) := imul_nn (2028313606136384787513/47104000000000000000) (254074082819507707923/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1405409/262144) (1429279/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (11073/2048) (11935/262144) (by norm_num) hx7
  have hc7r : (188823473/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6748727617/10000000000) := cos_encl2 _ (11073/2048) (isub (188823473/312500000) (6748727617/10000000000) (imul_nn (6392223431/10000000000) (3199427661/5000000000) pt41.1 hd7.1 (by norm_num)) (imul_nx (-69974459/2000000000) (69974459/2000000000) pt41.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-249251003/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-923176011/1250000000) := sin_encl2 _ (11073/2048) (iadd (-249251003/312500000) (-923176011/1250000000) (imul_py (-61477619/80000000) (-7676737809/10000000000) pt41.2 hd7.1 (by norm_num)) (imul_px (-291329721/10000000000) (291329721/10000000000) pt41.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (188823473/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (6748727617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-249251003/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-923176011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (252783171/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1275390121/5000000000) := imul_nn (252783171/1250000000) (1275390121/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3014657907/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1235881089/5000000000) := imul_px (-3014657907/10000000000) (-1235881089/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (67049779/80000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11221332523/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-9163119861/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-6259681201/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2167499652644377420647/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1086036172298218332471/23552000000000000000) := imul_nn (2167499652644377420647/47104000000000000000) (1086036172298218332471/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (266455/131072) (279209/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (4263/2048) (6377/131072) (by norm_num) hx8
  have hc8r : (-5312723253/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4458066031/10000000000) := cos_encl2 _ (4263/2048) (isub (-5312723253/10000000000) (-4458066031/10000000000) (imul_py (-977657477/2000000000) (-4882501899/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-106108967/2500000000) (106108967/2500000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2118911153/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4480812919/5000000000) := sin_encl2 _ (4263/2048) (iadd (2118911153/2500000000) (4480812919/5000000000) (imul_nn (4356736371/5000000000) (2180949427/2500000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-23782813/1000000000) (23782813/1000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-5312723253/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4458066031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2118911153/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4480812919/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1878332079/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-27681409/200000000) := imul_px (-1878332079/10000000000) (-27681409/200000000) hp8 hc8 (by norm_num)
  have hi8 : (1315692631/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1584207241/5000000000) := imul_nn (1315692631/5000000000) (1584207241/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (812861287/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9837262073/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-6531734599/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3091266719/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (572567611627925317887/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1147551071679584973303/23552000000000000000) := imul_nn (572567611627925317887/11776000000000000000) (1147551071679584973303/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2432173/524288) (2486099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4803/1024) (26963/524288) (by norm_num) hx9
  have hc9r : (-733729703/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (294869511/10000000000) := cos_encl2 _ (4803/1024) (isub (-733729703/10000000000) (294869511/10000000000) (imul_py (-219575281/10000000000) (-219284911/10000000000) pt43.1 hd9.1 (by norm_num)) (imul_nx (-257077211/5000000000) (257077211/5000000000) pt43.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-625555083/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1994615167/2000000000) := sin_encl2 _ (4803/1024) (iadd (-625555083/625000000) (-1994615167/2000000000) (imul_py (-1999517809/2000000000) (-4992184059/5000000000) pt43.2 hd9.1 (by norm_num)) (imul_nx (-11292283/10000000000) (11292283/10000000000) pt43.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-733729703/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (294869511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-625555083/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1994615167/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-48915337/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (24572471/2500000000) := imul_px (-48915337/2000000000) (24572471/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-3336295367/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2897793629/10000000000) := imul_px (-3336295367/10000000000) (-2897793629/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6258313611/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9935551957/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4934014983/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1497265087/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (240009266392608922917/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26143000527690114219/512000000000000000) := imul_nn (240009266392608922917/4710400000000000000) (26143000527690114219/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (360367/524288) (416849/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (759/1024) (28241/524288) (by norm_num) hx10
  have hc10r : (875265503/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (7740204491/10000000000) := cos_encl2 _ (759/1024) (isub (875265503/1250000000) (7740204491/10000000000) (imul_nn (1473162709/2000000000) (737651497/1000000000) pt44.1 hd10.1 (by norm_num)) (imul_px (-363689521/10000000000) (363689521/10000000000) pt44.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1268936449/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1429831147/2000000000) := sin_encl2 _ (759/1024) (iadd (1268936449/2000000000) (1429831147/2000000000) (imul_nn (842752677/1250000000) (1687954141/2500000000) pt44.2 hd10.1 (by norm_num)) (imul_px (-397339171/10000000000) (397339171/10000000000) pt44.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (875265503/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7740204491/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1268936449/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1429831147/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (958737117/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (305958589/1250000000) := imul_nn (958737117/5000000000) (305958589/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (347487839/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1130381299/5000000000) := imul_nn (347487839/2000000000) (1130381299/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1635157569/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (12383220669/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-8130590771/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-14913191/40000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1249719471957293468799/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1252355957810689484799/23552000000000000000) := imul_nn (1249719471957293468799/23552000000000000000) (1252355957810689484799/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1466155/524288) (1524949/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2921/1024) (29397/524288) (by norm_num) hx11
  have hc11r : (-9744966523/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9410247683/10000000000) := cos_encl2 _ (2921/1024) (isub (-9744966523/10000000000) (-9410247683/10000000000) (imul_py (-9585140741/10000000000) (-1914014693/2000000000) pt45.1 hd11.1 (by norm_num)) (imul_px (-79912891/5000000000) (79912891/5000000000) pt45.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2308529341/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (67757881/200000000) := sin_encl2 _ (2921/1024) (iadd (2308529341/10000000000) (67757881/200000000) (imul_nn (711492831/2500000000) (2850452067/10000000000) pt45.2 hd11.1 (by norm_num)) (imul_nx (-537441983/10000000000) (537441983/10000000000) pt45.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-9744966523/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9410247683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2308529341/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (67757881/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-734554787/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2442403753/10000000000) := imul_px (-734554787/2500000000) (-2442403753/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (149793101/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (127686113/1250000000) := imul_nn (149793101/2500000000) (127686113/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (5237568697/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2485204229/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-7531418367/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1353404423/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (2590134991685595756861/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1297799650705194513789/23552000000000000000) := imul_nn (2590134991685595756861/47104000000000000000) (1297799650705194513789/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (309467/65536) (317093/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (4895/1024) (3813/65536) (by norm_num) hx12
  have hc12r : (48348827/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (314700213/2500000000) := cos_encl2 _ (4895/1024) (isub (48348827/5000000000) (314700213/2500000000) (imul_nn (677175201/10000000000) (135664661/2000000000) pt46.1 hd12.1 (by norm_num)) (imul_nx (-580477547/10000000000) (580477547/10000000000) pt46.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2504108349/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9920614699/10000000000) := sin_encl2 _ (4895/1024) (iadd (-2504108349/2500000000) (-9920614699/10000000000) (imul_py (-199539347/200000000) (-1992016149/2000000000) pt46.2 hd12.1 (by norm_num)) (imul_px (-19733023/5000000000) (19733023/5000000000) pt46.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (48348827/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (314700213/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2504108349/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9920614699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (2987351/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (90846181/2500000000) := imul_nn (2987351/1250000000) (90846181/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-1445748499/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2451878187/10000000000) := imul_px (-1445748499/5000000000) (-2451878187/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1052293501/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (257605041/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2084583073/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-5158687033/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-257605041/500000000) (-2301892033/10000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-115565711541/5000000000) (-22830935601/2000000000) hT hI12 (by norm_num)
  have e3 := icmul (8962053/312500000) (272538543/625000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-117998369103/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-2241919067/200000000) := iadd (-117998369103/5000000000) (-2241919067/200000000) (iadd (-118141761951/5000000000) (-58228285019/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (116429069069/10000000000) (228498908931/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (282115697/1250000000) (5211457683/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (-4337245497/1250000000) (-7355634561/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (14064014963/1000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (260939947331/10000000000) := isub (14064014963/1000000000) (260939947331/10000000000) (isub (55608805693/5000000000) (45248396671/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-90846181/5000000000) (-653483/625000000) hM hr12 (by norm_num)
  have u2 := imul_px (-12823970887/2000000000) (-27128352927/5000000000) hT hi12 (by norm_num)
  have hY := iadd (-64301546797/10000000000) (-27133580791/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (264423943/5000000000) (805817043/1000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (536348353/5000000000) (1445748499/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-916900613/10000000000) (1746368431/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-984051619593/2000000000) (-2449475137013/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (6929785687/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-89397331547/5000000000) (-3658721/3125000) hw hr12 (by norm_num)
  have g2 := imul_px (-1602996361/2000000000) (0) hwi hi12 (by norm_num)
  have hZ := iadd (-186809644899/10000000000) (-3658721/3125000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (125908913/1250000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (150145366451/1250000000) (711345575983/5000000000) hw hi12 (by norm_num)
  have hZI := isub (-711345575983/5000000000) (-75009728769/625000000) g3 g4 (by norm_num)
  have hPR2 : (-26270055827/1250000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-40013242431/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (127267613101/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (253063983331/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (40013242431/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (40013242431/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (127267613101/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (1/2) (9/16) (522273/23552) (151349/524288) (40013242431/5000000000) (127267613101/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (260037/11776) ≤ t) (h4 : t ≤ (522273/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (260037/11776) ≤ t ∧ t ≤ (522273/23552) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (90121956695512161759/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (181006028716524227841/11776000000000000000) := imul_nn (90121956695512161759/5888000000000000000) (181006028716524227841/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2872633/1048576) (2940615/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5677/2048) (33991/1048576) (by norm_num) hx2
  have hc2r : (-4720877289/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-368105601/400000000) := cos_encl2 _ (5677/2048) (isub (-4720877289/5000000000) (-368105601/400000000) (imul_py (-2331161733/2500000000) (-9319747671/10000000000) pt47.1 hd2.1 (by norm_num)) (imul_px (-58553823/5000000000) (58553823/5000000000) pt47.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (206777633/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (78297643/200000000) := sin_encl2 _ (5677/2048) (iadd (206777633/625000000) (78297643/200000000) (imul_nn (3526087/9765625) (361261119/1000000000) pt47.2 hd2.1 (by norm_num)) (imul_nx (-3778387/125000000) (3778387/125000000) pt47.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4720877289/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-368105601/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (206777633/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (78297643/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6393275429/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1193434467/2000000000) := imul_px (-6393275429/10000000000) (-1193434467/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1072629391/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2650875921/10000000000) := imul_nn (1072629391/5000000000) (2650875921/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3606724571/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (806565533/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1072629391/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2650875921/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3r : (142839921854073482793/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (573775535840024114727/23552000000000000000) := imul_nn (142839921854073482793/5888000000000000000) (573775535840024114727/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1418183/262144) (1445177/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (11185/2048) (13497/262144) (by norm_num) hx3
  have hc3r : (6423249069/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1437279821/2000000000) := cos_encl2 _ (11185/2048) (isub (6423249069/10000000000) (1437279821/2000000000) (imul_nn (1360062271/2000000000) (6809336819/10000000000) pt50.1 hd3.1 (by norm_num)) (imul_nx (-188531143/5000000000) (188531143/5000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-7674042947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348157591/500000000) := sin_encl2 _ (11185/2048) (iadd (-7674042947/10000000000) (-348157591/500000000) (imul_py (-7323450833/10000000000) (-3656871967/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-175296057/5000000000) (175296057/5000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (6423249069/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1437279821/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-7674042947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-348157591/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (161630691/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (484217831/1250000000) := imul_nn (161630691/500000000) (484217831/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (-4136601239/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3504329439/10000000000) := imul_px (-4136601239/10000000000) (-3504329439/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6839338391/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7906570313/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1991342457/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-426726759/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp54 rp55 h1 h2
  have hx4r : (180243913391145240723/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (36201205743281656647/1177600000000000000) := imul_nn (180243913391145240723/5888000000000000000) (36201205743281656647/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5745267/1048576) (5881229/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5677/1024) (67981/1048576) (by norm_num) hx4
  have hc4r : (867186159/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1565319327/2000000000) := cos_encl2 _ (5677/1024) (isub (867186159/1250000000) (1565319327/2000000000) (imul_nn (1843569457/2500000000) (7389808079/10000000000) pt53.1 hd4.1 (by norm_num)) (imul_nx (-109197139/2500000000) (109197139/2500000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-180408971/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6244011819/10000000000) := sin_encl2 _ (5677/1024) (iadd (-180408971/250000000) (-6244011819/10000000000) (imul_py (-673726477/1000000000) (-6723105889/10000000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-47909407/1000000000) (47909407/1000000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (867186159/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1565319327/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-180408971/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6244011819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2916853939/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (224281973/625000000) := imul_nn (2916853939/10000000000) (224281973/625000000) hp4 hc4 (by norm_num)
  have hi4 : (-3308716213/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-525056537/2000000000) := imul_px (-3308716213/10000000000) (-525056537/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (975619233/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11495081881/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-530005867/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-3478736203/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5r : (418513406435383447179/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (84056596684115953227/2355200000000000000) := imul_nn (418513406435383447179/11776000000000000000) (84056596684115953227/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4323897/1048576) (4481479/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (8599/2048) (78791/1048576) (by norm_num) hx5
  have hc5r : (-1392027831/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26533471/62500000) := cos_encl2 _ (8599/2048) (isub (-1392027831/2500000000) (-26533471/62500000) (imul_py (-4913669187/10000000000) (-4899797497/10000000000) pt56.1 hd5.1 (by norm_num)) (imul_nx (-654442137/10000000000) (654442137/10000000000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4539372237/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4157860599/5000000000) := sin_encl2 _ (8599/2048) (iadd (-4539372237/5000000000) (-4157860599/5000000000) (imul_py (-272172709/312500000) (-1085617373/1250000000) pt56.2 hd5.1 (by norm_num)) (imul_nx (-184608893/5000000000) (184608893/5000000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1392027831/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-26533471/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4539372237/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4157860599/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2251839421/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-194074129/1250000000) := imul_px (-2251839421/10000000000) (-194074129/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-367159949/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-3041189653/10000000000) := imul_px (-367159949/1000000000) (-3041189653/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7504352909/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9942488849/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-112145727/125000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-203747683/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6r : (465923757099412863477/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (187157518654521758397/4710400000000000000) := imul_nn (465923757099412863477/11776000000000000000) (187157518654521758397/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1957083/1048576) (2132773/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1997/1024) (87845/1048576) (by norm_num) hx6
  have hc6r : (-1120450717/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2912445729/10000000000) := cos_encl2 _ (1997/1024) (isub (-1120450717/2500000000) (-2912445729/10000000000) (imul_py (-1851811309/5000000000) (-3690625979/10000000000) pt59.1 hd6.1 (by norm_num)) (imul_px (-3112721/40000000) (3112721/40000000) pt59.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8946004823/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2399786719/2500000000) := sin_encl2 _ (1997/1024) (iadd (8946004823/10000000000) (2399786719/2500000000) (imul_nn (1851255547/2000000000) (2322218491/2500000000) pt59.2 hd6.1 (by norm_num)) (imul_nx (-19392057/625000000) (19392057/625000000) pt59.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1120450717/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2912445729/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8946004823/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2399786719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-204480959/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-950414613/10000000000) := imul_px (-204480959/1250000000) (-950414613/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2919338077/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (875916597/2500000000) := imul_nn (2919338077/10000000000) (875916597/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (5868505237/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2248018559/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-6052320083/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-754064867/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp63 rp64 h1 h2
  have hx7r : (506008637429653552023/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (254074082819507707923/5888000000000000000) := imul_nn (506008637429653552023/11776000000000000000) (254074082819507707923/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1381595/262144) (1429285/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2745/512) (23845/262144) (by norm_num) hx7
  have hc7r : (529370079/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (211504011/312500000) := cos_encl2 _ (2745/512) (isub (529370079/1000000000) (211504011/312500000) (imul_nn (3009206893/5000000000) (1510853839/2500000000) pt62.1 hd7.1 (by norm_num)) (imul_nx (-181178249/2500000000) (181178249/2500000000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1663471/1953125) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-184614383/250000000) := sin_encl2 _ (2745/512) (iadd (-1663471/1953125) (-184614383/250000000) (imul_py (-3983626829/5000000000) (-3967146591/5000000000) pt62.2 hd7.1 (by norm_num)) (imul_px (-274858931/5000000000) (274858931/5000000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (529370079/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (211504011/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1663471/1953125) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-184614383/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1568819163/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2265171861/10000000000) := imul_nn (1568819163/10000000000) (2265171861/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2850478481/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-68389439/312500000) := imul_px (-2850478481/10000000000) (-68389439/312500000) hp7 hs7 (by norm_num)
  have hS7 : (18593311/25000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11257246097/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-2225699641/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1301180379/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8r : (540731740173556379337/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1086036172298218332471/23552000000000000000) := imul_nn (540731740173556379337/11776000000000000000) (1086036172298218332471/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (253683/131072) (279181/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (4163/2048) (12749/131072) (by norm_num) hx8
  have hc8r : (-2663699247/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1782423549/5000000000) := cos_encl2 _ (4163/2048) (isub (-2663699247/5000000000) (-1782423549/5000000000) (imul_py (-17408843/39062500) (-554447723/1250000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-435367343/5000000000) (435367343/5000000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1059519667/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9385478263/10000000000) := sin_encl2 _ (4163/2048) (iadd (1059519667/1250000000) (9385478263/10000000000) (imul_nn (1113705541/1250000000) (8951991271/10000000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-27092937/625000000) (27092937/625000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2663699247/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1782423549/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1059519667/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9385478263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1653968753/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-194374541/2000000000) := imul_px (-1653968753/10000000000) (-194374541/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2310827291/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (728464737/2500000000) := imul_nn (2310827291/10000000000) (728464737/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (5783355647/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (642835837/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-6591971273/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-286357821/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9r : (142839921854133811377/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1147551071679584973303/23552000000000000000) := imul_nn (142839921854133811377/2944000000000000000) (1147551071679584973303/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2378413/524288) (2486099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (9501/2048) (53843/524288) (by norm_num) hx9
  have hc9r : (-1755855341/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (59289129/2000000000) := cos_encl2 _ (9501/2048) (isub (-1755855341/10000000000) (59289129/2000000000) (imul_py (-731633939/10000000000) (-727775757/10000000000) pt68.1 hd9.1 (by norm_num)) (imul_nx (-512110701/5000000000) (512110701/5000000000) pt68.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-10048336561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-307670949/312500000) := sin_encl2 _ (9501/2048) (iadd (-10048336561/10000000000) (-307670949/312500000) (imul_py (-9973199677/10000000000) (-2480151813/2500000000) pt68.2 hd9.1 (by norm_num)) (imul_nx (-18784221/2500000000) (18784221/2500000000) pt68.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1755855341/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (59289129/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-10048336561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-307670949/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-102036959/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (10766979/1250000000) := imul_px (-102036959/2000000000) (10766979/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-729916127/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2493645319/10000000000) := imul_px (-729916127/2500000000) (-2493645319/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1318292713/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1296438653/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9511635781/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4784507887/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp72 rp73 h1 h2
  have hx10r : (59875731982664934507/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26143000527690114219/512000000000000000) := imul_nn (59875731982664934507/1177600000000000000) (26143000527690114219/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (304047/524288) (416849/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11/16) (56401/524288) (by norm_num) hx10
  have hc10r : (3500471679/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (336441469/400000000) := cos_encl2 _ (11/16) (isub (3500471679/5000000000) (336441469/400000000) (imul_nn (7683630621/10000000000) (3864174731/5000000000) pt71.1 hd10.1 (by norm_num)) (imul_px (-682687263/10000000000) (682687263/10000000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5477962507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1435491717/2000000000) := sin_encl2 _ (11/16) (iadd (5477962507/10000000000) (1435491717/2000000000) (imul_nn (6309350291/10000000000) (6346070801/10000000000) pt71.2 hd10.1 (by norm_num)) (imul_px (-103923473/1250000000) (103923473/1250000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3500471679/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (336441469/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5477962507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1435491717/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (830092047/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (230329593/1000000000) := imul_nn (830092047/5000000000) (230329593/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (649514341/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (982745153/5000000000) := imul_nn (649514341/5000000000) (982745153/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3466677473/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6337402577/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-8212607099/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2819017581/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11r : (311770746526213172529/5888000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1252355957810689484799/23552000000000000000) := imul_nn (311770746526213172529/5888000000000000000) (1252355957810689484799/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2815119/1048576) (3050353/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (179/64) (117617/1048576) (by norm_num) hx11
  have hc11r : (-4895380243/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2243362449/2500000000) := cos_encl2 _ (179/64) (isub (-4895380243/5000000000) (-2243362449/2500000000) (imul_py (-4705854519/5000000000) (-2338125311/2500000000) pt74.1 hd11.1 (by norm_num)) (imul_px (-47381431/1250000000) (47381431/1250000000) pt74.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1151177623/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2217502531/5000000000) := sin_encl2 _ (179/64) (iadd (1151177623/5000000000) (2217502531/5000000000) (imul_nn (3358050763/10000000000) (675861909/2000000000) pt74.2 hd11.1 (by norm_num)) (imul_nx (-1055695517/10000000000) (1055695517/10000000000) pt74.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4895380243/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2243362449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1151177623/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2217502531/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2541167717/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2004881529/10000000000) := imul_px (-2541167717/10000000000) (-2004881529/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (128600193/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1151094617/10000000000) := imul_nn (128600193/2500000000) (1151094617/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4392187229/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (85359389/80000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-7698206327/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-416980741/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp78 rp79 h1 h2
  have hx12r : (646167670490678501331/11776000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1297799650705194513789/23552000000000000000) := imul_nn (646167670490678501331/11776000000000000000) (1297799650705194513789/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (603729/131072) (634159/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (9671/2048) (15215/131072) (by norm_num) hx12
  have hc12r : (-8309589/78125000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1258545201/10000000000) := cos_encl2 _ (9671/2048) (isub (-8309589/78125000) (1258545201/10000000000) (imul_nn (97129483/10000000000) (48894163/5000000000) pt77.1 hd12.1 (by norm_num)) (imul_nx (-1857211/16000000) (1857211/16000000) pt77.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-10010873251/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4960399711/5000000000) := sin_encl2 _ (9671/2048) (iadd (-10010873251/10000000000) (-4960399711/5000000000) (imul_py (-9999521861/10000000000) (-2483037703/2500000000) pt77.2 hd12.1 (by norm_num)) (imul_px (-1135139/1000000000) (1135139/1000000000) pt77.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8309589/78125000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (1258545201/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-10010873251/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4960399711/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-262875641/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (155524801/5000000000) := imul_px (-262875641/10000000000) (155524801/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-2474188557/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2099220517/10000000000) := imul_px (-2474188557/10000000000) (-2099220517/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1032327897/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (10980973227/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2543098721/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-3767143481/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp81 rp82 h1 h2
  have hx13r : (666981736065981782163/11776000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (133960379576997570339/2355200000000000000) := imul_nn (666981736065981782163/11776000000000000000) (133960379576997570339/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 9 (11799/131072) (43241/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (215/1024) (15721/131072) (by norm_num) hx13
  have hc13r : (9460055601/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (10030375119/10000000000) := cos_encl2 _ (215/1024) (isub (9460055601/10000000000) (10030375119/10000000000) (imul_nn (194200803/200000000) (978039057/1000000000) pt80.1 hd13.1 (by norm_num)) (imul_px (-249984549/10000000000) (249984549/10000000000) pt80.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (896148381/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1628646869/5000000000) := sin_encl2 _ (215/1024) (iadd (896148381/10000000000) (1628646869/5000000000) (imul_nn (413845033/2000000000) (1042108477/5000000000) pt80.2 hd13.1 (by norm_num)) (imul_px (-73317299/625000000) (73317299/625000000) pt80.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (9460055601/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (10030375119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (896148381/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1628646869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1904051743/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (2369869063/10000000000) := imul_nn (1904051743/10000000000) (2369869063/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (180370281/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (384799151/5000000000) := imul_nn (180370281/10000000000) (384799151/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (6033363331/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1335084229/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-9992024603/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-2997545179/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14r : (8578156885261486623/147200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (172288548588827069187/2944000000000000000) := imul_nn (8578156885261486623/147200000000000000) (172288548588827069187/2944000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (1810731/1048576) (2069205/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (3789/2048) (129237/1048576) (by norm_num) hx14
  have hc14r : (-1970789893/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-387790907/2500000000) := cos_encl2 _ (3789/2048) (isub (-1970789893/5000000000) (-387790907/2500000000) (imul_py (-2756841201/10000000000) (-2735902213/10000000000) pt83.1 hd14.1 (by norm_num)) (imul_px (-236947717/2000000000) (236947717/2000000000) pt83.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1149961579/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9952263553/10000000000) := sin_encl2 _ (3789/2048) (iadd (1149961579/1250000000) (9952263553/10000000000) (imul_nn (2384868333/2500000000) (9612482853/10000000000) pt83.2 hd14.1 (by norm_num)) (imul_nx (-3397807/100000000) (3397807/100000000) pt83.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-1970789893/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-387790907/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1149961579/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (9952263553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-446625611/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-298076149/10000000000) := imul_px (-446625611/5000000000) (-298076149/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (17678399/100000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (563852063/2500000000) := imul_nn (17678399/100000000) (563852063/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (5140112109/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (13052766141/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-8224184703/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-742136927/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-5710585187/10000000000) (-48188551/250000000) hM hS14 (by norm_num)
  have e2 := imul_px (-36474775963/2000000000) (-1024239237/625000000) hT hI14 (by norm_num)
  have e3 := icmul (-3126379277/2500000000) (-2086533043/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-20058998211/1000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-11244217959/5000000000) := iadd (-20058998211/1000000000) (-11244217959/5000000000) (iadd (-94042232501/5000000000) (-2289421229/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7093979983/625000000) (57889838067/2000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (278301347/10000000000) (449760101/1250000000) hM hI14 (by norm_num)
  have f3 := icmul (123748793/50000000) (3946964441/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (305976107/39062500) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (66105282597/2500000000) := isub (305976107/39062500) (66105282597/2500000000) (isub (2747639973/250000000) (72292722247/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (22355711/2000000000) (39079741/1000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (19518672897/5000000000) (25007193317/5000000000) hT hi14 (by norm_num)
  have hY := iadd (39149124349/10000000000) (12601296011/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9904063253/5000000000) (-1645525381/2500000000) hT hr14 (by norm_num)
  have v2 := imul_py (-986741111/10000000000) (-331469981/5000000000) hM hi14 (by norm_num)
  have hYI := isub (-1196574159/625000000) (-5595360413/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-984035994593/2000000000) (-2439116456441/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (13801216457/5000000000) (6929785687/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (145408488059/10000000000) (109873919333/2500000000) hw hr14 (by norm_num)
  have g2 := imul_nn (4765301/9765625) (12503596659/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (150288156283/10000000000) (451999273991/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4952031627/10000000000) (-82276269/1000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-277425362809/2500000000) (-107799184811/1250000000) hw hi14 (by norm_num)
  have hZI := isub (857441446861/10000000000) (554439344273/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-112449000887/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-39372526223/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (43115690867/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (56118838409/2000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (39372526223/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (39372526223/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (43115690867/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (9/16) (5/8) (522273/23552) (3802097/16777216) (39372526223/10000000000) (43115690867/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (522273/23552) ≤ t) (h4 : t ≤ (1046745/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (522273/23552) ≤ t ∧ t ≤ (1046745/47104) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (181006028716048959411/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (72554834551615018533/4710400000000000000) := imul_nn (181006028716048959411/11776000000000000000) (72554834551615018533/4710400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1470305/524288) (1487519/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5777/2048) (8607/524288) (by norm_num) hx2
  have hc2r : (-9541624599/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4718408553/5000000000) := cos_encl2 _ (5777/2048) (isub (-9541624599/10000000000) (-4718408553/5000000000) (imul_py (-118623253/125000000) (-1897716293/2000000000) pt86.1 hd2.1 (by norm_num)) (imul_px (-51764359/10000000000) (51764359/10000000000) pt86.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2996965691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (661794423/2000000000) := sin_encl2 _ (5777/2048) (iadd (2996965691/10000000000) (661794423/2000000000) (imul_nn (1576378227/5000000000) (394147669/1250000000) pt86.2 hd2.1 (by norm_num)) (imul_nx (-155790763/10000000000) (155790763/10000000000) pt86.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9541624599/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4718408553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2996965691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (661794423/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6746949049/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1277985863/2000000000) := imul_px (-6746949049/10000000000) (-1277985863/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (253666023/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2339797173/10000000000) := imul_nn (253666023/1250000000) (2339797173/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3253050951/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (722014137/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (253666023/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2339797173/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (286887767919536527797/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (229993384020566271651/9420800000000000000) := imul_nn (286887767919536527797/11776000000000000000) (229993384020566271651/9420800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1445033/262144) (1458519/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5671/1024) (6743/262144) (by norm_num) hx3
  have hc3r : (3586681777/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7524615403/10000000000) := cos_encl2 _ (5671/1024) (isub (3586681777/5000000000) (7524615403/10000000000) (imul_nn (7347773667/10000000000) (735020529/1000000000) pt87.1 hd3.1 (by norm_num)) (imul_nx (-174410113/10000000000) (174410113/10000000000) pt87.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-6969514209/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6589139709/10000000000) := sin_encl2 _ (5671/1024) (iadd (-6969514209/10000000000) (-6589139709/10000000000) (imul_py (-3390224263/5000000000) (-423637837/625000000) pt87.2 hd3.1 (by norm_num)) (imul_px (-189065683/10000000000) (189065683/10000000000) pt87.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3586681777/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7524615403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-6969514209/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6589139709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (3866713851/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4344339997/10000000000) := imul_nn (3866713851/10000000000) (4344339997/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4023852079/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-710359027/2000000000) := imul_px (-4023852079/10000000000) (-710359027/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (3559882401/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3977205341/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-398904779/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-605998981/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (362012057432340775767/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (14510966910313708611/471040000000000000) := imul_nn (362012057432340775767/11776000000000000000) (14510966910313708611/471040000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5881181/1048576) (5949091/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11553/2048) (33955/1048576) (by norm_num) hx4
  have hc4r : (7810445797/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (512655499/625000000) := cos_encl2 _ (11553/2048) (isub (7810445797/10000000000) (512655499/625000000) (imul_nn (1600873491/2000000000) (4004283163/5000000000) pt88.1 hd4.1 (by norm_num)) (imul_nx (-96960829/5000000000) (96960829/5000000000) pt88.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3123947351/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-286304397/500000000) := sin_encl2 _ (11553/2048) (iadd (-3123947351/5000000000) (-286304397/500000000) (imul_py (-1197712243/2000000000) (-5985421427/10000000000) pt88.2 hd4.1 (by norm_num)) (imul_px (-259333487/10000000000) (259333487/10000000000) pt88.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (7810445797/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (512655499/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3123947351/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-286304397/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (716220809/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (410124497/1000000000) := imul_nn (716220809/2000000000) (410124497/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (-48811689/156250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2625422059/10000000000) := imul_px (-48811689/156250000) (-2625422059/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10700868847/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3013913913/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5118471991/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-3837420021/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (840565966840207428591/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (33693421753035272151/942080000000000000) := imul_nn (840565966840207428591/23552000000000000000) (33693421753035272151/942080000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1120367/262144) (1140113/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (4415/1024) (9873/262144) (by norm_num) hx5
  have hc5r : (-4248921721/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-888154757/2500000000) := cos_encl2 _ (4415/1024) (isub (-4248921721/10000000000) (-888154757/2500000000) (imul_py (-1951077071/5000000000) (-3899386607/10000000000) pt89.1 hd5.1 (by norm_num)) (imul_nx (-346767579/10000000000) (346767579/10000000000) pt89.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9354200813/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9053740933/10000000000) := sin_encl2 _ (4415/1024) (iadd (-9354200813/10000000000) (-9053740933/10000000000) (imul_py (-2301808977/2500000000) (-4600352919/5000000000) pt89.2 hd5.1 (by norm_num)) (imul_nx (-29392981/2000000000) (29392981/2000000000) pt89.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4248921721/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-888154757/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9354200813/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9053740933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1900176297/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1436738817/10000000000) := imul_px (-1900176297/10000000000) (-1436738817/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2091663701/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-915371233/2500000000) := imul_px (-2091663701/5000000000) (-915371233/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (176013851/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2123783367/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-9301799393/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7498904953/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (935787593271656166033/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (75020610624722081361/1884160000000000000) := imul_nn (935787593271656166033/23552000000000000000) (75020610624722081361/1884160000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1066251/524288) (1110261/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (4251/2048) (22005/524288) (by norm_num) hx6
  have hc6r : (-5204431939/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-55818539/125000000) := cos_encl2 _ (4251/2048) (isub (-5204431939/10000000000) (-55818539/125000000) (imul_py (-2418543881/5000000000) (-4832827297/10000000000) pt90.1 hd6.1 (by norm_num)) (imul_px (-367344177/10000000000) (367344177/10000000000) pt90.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (2135390687/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8955308511/10000000000) := sin_encl2 _ (4251/2048) (iadd (2135390687/2500000000) (8955308511/10000000000) (imul_nn (8744581159/10000000000) (87522901/100000000) pt90.2 hd6.1 (by norm_num)) (imul_nx (-203018411/10000000000) (203018411/10000000000) pt90.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-5204431939/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-55818539/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (2135390687/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8955308511/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-106235057/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-162988967/1000000000) := imul_px (-106235057/500000000) (-162988967/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3117648083/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3655990591/10000000000) := imul_nn (3117648083/10000000000) (3655990591/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (667599141/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1797805433/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-618415131/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1921457181/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1016296331277077683467/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (101843585948691812799/2355200000000000000) := imul_nn (1016296331277077683467/23552000000000000000) (101843585948691812799/2355200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5716891/1048576) (5812325/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (11259/2048) (47717/1048576) (by norm_num) hx7
  have hc7r : (3370139381/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7391304457/10000000000) := cos_encl2 _ (11259/2048) (isub (3370139381/5000000000) (7391304457/10000000000) (imul_nn (1765532921/2500000000) (1413890307/2000000000) pt91.1 hd7.1 (by norm_num)) (imul_nx (-160926461/5000000000) (160926461/5000000000) pt91.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-7394389557/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1348730937/2000000000) := sin_encl2 _ (11259/2048) (iadd (-7394389557/10000000000) (-1348730937/2000000000) (imul_py (-176817093/250000000) (-3532680261/5000000000) pt91.2 hd7.1 (by norm_num)) (imul_px (-321705837/10000000000) (321705837/10000000000) pt91.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3370139381/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7391304457/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-7394389557/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1348730937/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (225584909/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (55873031/200000000) := imul_nn (225584909/1000000000) (55873031/200000000) hp7 hc7 (by norm_num)
  have hi7 : (-2794817609/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-45139579/200000000) := imul_px (-2794817609/10000000000) (-45139579/200000000) hp7 hs7 (by norm_num)
  have hS7 : (17863681/20000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2356535743/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8978968919/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-95310833/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (1086036172297264661973/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (435329007309318516723/9420800000000000000) := imul_nn (1086036172297264661973/23552000000000000000) (435329007309318516723/9420800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (279179/131072) (291957/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (2231/1024) (6389/131072) (by norm_num) hx8
  have hc8r : (-3055840821/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-530467163/1000000000) := cos_encl2 _ (2231/1024) (isub (-3055840821/5000000000) (-530467163/1000000000) (imul_py (-1142313861/2000000000) (-5704783967/10000000000) pt92.1 hd8.1 (by norm_num)) (imul_px (-400112337/10000000000) (400112337/10000000000) pt92.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3960125699/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (33947259/40000000) := sin_encl2 _ (2231/1024) (iadd (3960125699/5000000000) (33947259/40000000) (imul_nn (2049664321/2500000000) (256512777/312500000) pt92.2 hd8.1 (by norm_num)) (imul_nx (-139202943/5000000000) (139202943/5000000000) pt92.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3055840821/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-530467163/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3960125699/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (33947259/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2160806641/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-411727821/2500000000) := imul_px (-2160806641/10000000000) (-411727821/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (614738871/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (187533959/625000000) := imul_nn (614738871/2500000000) (187533959/625000000) hp8 hs8 (by norm_num)
  have hS8 : (6771033859/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10135767431/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1304002687/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-193709373/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (286887767919657695133/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (459986768040946850739/9420800000000000000) := imul_nn (286887767919657695133/5888000000000000000) (459986768040946850739/9420800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1242957/262144) (1269939/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (1227/256) (13491/262144) (by norm_num) hx9
  have hc9r : (72722277/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (263579373/2000000000) := cos_encl2 _ (1227/256) (isub (72722277/2500000000) (263579373/2000000000) (imul_nn (401930007/5000000000) (804925959/10000000000) pt93.1 hd9.1 (by norm_num)) (imul_nx (-256485453/5000000000) (256485453/5000000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5004488421/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4956463751/5000000000) := sin_encl2 _ (1227/256) (iadd (-5004488421/5000000000) (-4956463751/5000000000) (imul_py (-9967552067/10000000000) (-9954352277/10000000000) pt93.2 hd9.1 (by norm_num)) (imul_px (-1656991/400000000) (1656991/400000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (72722277/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (263579373/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5004488421/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4956463751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (42260613/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (87859833/2000000000) := imul_nn (42260613/5000000000) (87859833/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-667265441/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2880316829/10000000000) := imul_px (-667265441/2000000000) (-2880316829/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1371111017/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2643766649/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-61602129/62500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-5979666797/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (120257802427279053903/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (10479214926812984247/204800000000000000) := imul_nn (120257802427279053903/2355200000000000000) (10479214926812984247/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (833299/1048576) (946413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (869/1024) (56557/1048576) (by norm_num) hx10
  have hc10r : (619575093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (7014827437/10000000000) := cos_encl2 _ (869/1024) (isub (619575093/1000000000) (7014827437/10000000000) (imul_nn (6600481667/10000000000) (66100967/100000000) pt94.1 hd10.1 (by norm_num)) (imul_px (-404730737/10000000000) (404730737/10000000000) pt94.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7136330341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (7860302337/10000000000) := sin_encl2 _ (869/1024) (iadd (7136330341/10000000000) (7860302337/10000000000) (imul_nn (1873214713/2500000000) (3751886913/5000000000) pt94.2 hd10.1 (by norm_num)) (imul_px (-356528511/10000000000) (356528511/10000000000) pt94.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (619575093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7014827437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7136330341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7860302337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (212081947/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (27728553/125000000) := imul_nn (212081947/1250000000) (27728553/125000000) hp10 hc10 (by norm_num)
  have hi10 : (1954225533/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2485647003/10000000000) := imul_nn (1954225533/10000000000) (2485647003/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (8552210661/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3198337709/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7902115107/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1747009897/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (626177978904867123741/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (501996977465252909787/9420800000000000000) := imul_nn (626177978904867123741/11776000000000000000) (501996977465252909787/9420800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (3049425/1048576) (3167279/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (6071/2048) (58927/1048576) (by norm_num) hx11
  have hc11r : (-1242803407/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-243218019/250000000) := cos_encl2 _ (6071/2048) (isub (-1242803407/1250000000) (-243218019/250000000) (imul_py (-9843345629/10000000000) (-9827802387/10000000000) pt95.1 hd11.1 (by norm_num)) (imul_px (-99081627/10000000000) (99081627/10000000000) pt95.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (603577483/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2316275287/10000000000) := sin_encl2 _ (6071/2048) (iadd (603577483/5000000000) (2316275287/10000000000) (imul_nn (1760323099/10000000000) (881553577/5000000000) pt95.2 hd11.1 (by norm_num)) (imul_nx (-553168133/10000000000) (553168133/10000000000) pt95.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1242803407/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-243218019/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (603577483/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2316275287/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2997755823/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2525062559/10000000000) := imul_px (-2997755823/10000000000) (-2525062559/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (313313731/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (698383559/10000000000) := imul_nn (313313731/10000000000) (698383559/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2777227419/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (10268288277/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-237150043/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-559127247/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (1297799650704238754199/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (520212722226654960657/9420800000000000000) := imul_nn (1297799650704238754199/23552000000000000000) (520212722226654960657/9420800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (5072877/1048576) (5194771/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (10027/2048) (60947/1048576) (by norm_num) hx12
  have hc12r : (10009777/80000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2397238559/10000000000) := cos_encl2 _ (10027/2048) (isub (10009777/80000000) (2397238559/10000000000) (imul_nn (455672079/2500000000) (114110773/625000000) pt96.1 hd12.1 (by norm_num)) (imul_nx (-571466191/10000000000) (571466191/10000000000) pt96.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-496901779/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4854593431/5000000000) := sin_encl2 _ (10027/2048) (iadd (-496901779/500000000) (-4854593431/5000000000) (imul_py (-4915957569/5000000000) (-1226913413/1250000000) pt96.2 hd12.1 (by norm_num)) (imul_px (-53060221/5000000000) (53060221/5000000000) pt96.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (10009777/80000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (2397238559/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-496901779/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4854593431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (309239329/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (34601179/500000000) := imul_nn (309239329/10000000000) (34601179/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-573773097/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1199811917/5000000000) := imul_px (-573773097/2000000000) (-1199811917/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (5863694167/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (10960311857/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-10457666861/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-5195260069/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-5480155929/10000000000) (-1282683099/5000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-232390253449/10000000000) (-28801631093/2500000000) hT hI12 (by norm_num)
  have e3 := icmul (927717987/2500000000) (103803537/125000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-23415953743/1000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-10946760761/1000000000) := iadd (-23415953743/1000000000) (-10946760761/1000000000) (iadd (-118935204689/5000000000) (-11777189057/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (32507315129/2500000000) (243560029611/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (56823157/250000000) (5228833431/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (-1721319291/500000000) (-3599435751/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (153595913093/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (275713489151/10000000000) := isub (153595913093/10000000000) (275713489151/10000000000) (isub (24960085417/2000000000) (241287103331/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-34601179/1000000000) (-67646103/5000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-63751923449/10000000000) (-13303103119/2500000000) hT hi12 (by norm_num)
  have hY := iadd (-64097935239/10000000000) (-26673852341/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6857479283/10000000000) (7689073351/5000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (1049835427/10000000000) (1434432743/10000000000) hM hi12 (by norm_num)
  have hYI := isub (271152327/500000000) (573132451/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-988196901939/2000000000) (-1229908274491/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (5555499533/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-341927778913/10000000000) (-76067201907/5000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-249030951/312500000) (0) hwi hi12 (by norm_num)
  have hZ := iadd (-69979353869/2000000000) (-76067201907/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (961134169/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (29513172091/250000000) (1417501992179/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-1417501992179/10000000000) (-589302307651/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-104957761883/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-15695025781/2000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6829399681/500000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (264817211609/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15695025781/2000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (15695025781/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (6829399681/500000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (1/2) (9/16) (1046745/47104) (151349/524288) (15695025781/2000000000) (6829399681/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1046745/47104) ≤ t) (h4 : t ≤ (65559/2944)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1046745/47104) ≤ t ∧ t ≤ (65559/2944) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (72554834551424510943/4710400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (22721018005193858103/1472000000000000000) := imul_nn (72554834551424510943/4710400000000000000) (22721018005193858103/1472000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (743635/262144) (752173/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (5843/2048) (4269/262144) (by norm_num) hx2
  have hc2r : (-9632874647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9538917023/10000000000) := cos_encl2 _ (5843/2048) (isub (-9632874647/10000000000) (-9538917023/10000000000) (imul_py (-9586531421/10000000000) (-9585260249/10000000000) pt97.1 hd2.1 (by norm_num)) (imul_px (-23171613/5000000000) (23171613/5000000000) pt97.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1344639009/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1500943799/5000000000) := sin_encl2 _ (5843/2048) (iadd (1344639009/5000000000) (1500943799/5000000000) (imul_nn (2845394133/10000000000) (2845771483/10000000000) pt97.2 hd2.1 (by norm_num)) (imul_nx (-31223223/2000000000) (31223223/2000000000) pt97.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9632874647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9538917023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1344639009/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1500943799/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-425717037/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6459063987/10000000000) := imul_px (-425717037/625000000) (-6459063987/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1820984369/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1061327789/5000000000) := imul_nn (1820984369/10000000000) (1061327789/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (199282963/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3540936013/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1820984369/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1061327789/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (114996692010092523561/4710400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (72023923032850905441/2944000000000000000) := imul_nn (114996692010092523561/4710400000000000000) (72023923032850905441/2944000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5833873/1048576) (5887855/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (11447/2048) (26991/1048576) (by norm_num) hx3
  have hc3r : (1880217647/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1963158263/2500000000) := cos_encl2 _ (11447/2048) (isub (1880217647/2500000000) (1963158263/2500000000) (imul_nn (7685478337/10000000000) (7688025303/10000000000) pt98.1 hd3.1 (by norm_num)) (imul_nx (-164607749/10000000000) (164607749/10000000000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-6592757109/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-387178089/625000000) := sin_encl2 _ (11447/2048) (iadd (-6592757109/10000000000) (-387178089/625000000) (imul_py (-399678909/625000000) (-6392743989/10000000000) pt98.2 hd3.1 (by norm_num)) (imul_px (-39578913/2000000000) (39578913/2000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1880217647/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1963158263/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-6592757109/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-387178089/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (810806653/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (453372113/1000000000) := imul_nn (810806653/2000000000) (453372113/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3806331203/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1669628891/5000000000) := imul_px (-3806331203/10000000000) (-1669628891/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (7242560673/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8074657143/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-992673417/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-304150551/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (145109669102946369171/4710400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (4544203601035860801/147200000000000000) := imul_nn (145109669102946369171/4710400000000000000) (4544203601035860801/147200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5949081/1048576) (6017383/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5843/1024) (34151/1048576) (by norm_num) hx4
  have hc4r : (8198169173/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4279010023/5000000000) := cos_encl2 _ (5843/1024) (isub (8198169173/10000000000) (4279010023/5000000000) (imul_nn (2093968071/2500000000) (1676063387/2000000000) pt99.1 hd4.1 (by norm_num)) (imul_nx (-177703111/10000000000) (177703111/10000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1145830703/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207215351/400000000) := sin_encl2 _ (5843/1024) (iadd (-1145830703/2000000000) (-207215351/400000000) (imul_py (-2728107773/5000000000) (-340832609/625000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-272937969/10000000000) (272937969/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8198169173/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4279010023/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1145830703/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-207215351/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (187943797/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1069752761/2500000000) := imul_nn (187943797/500000000) (1069752761/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-2864577441/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-593803919/2500000000) := imul_px (-2864577441/10000000000) (-593803919/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (11001436613/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (12353668187/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-193996971/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-89795447/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (336934217529971078283/9420800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (10551314010132550941/294400000000000000) := imul_nn (336934217529971078283/9420800000000000000) (10551314010132550941/294400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4560253/1048576) (4639363/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1123/256) (39555/1048576) (by norm_num) hx5
  have hc5r : (-71136723/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-709941157/2500000000) := cos_encl2 _ (1123/256) (isub (-71136723/200000000) (-709941157/2500000000) (imul_py (-639887717/2000000000) (-3197162193/10000000000) pt100.1 hd5.1 (by norm_num)) (imul_nx (-71479513/2000000000) (71479513/2000000000) pt100.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1919011227/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9346932947/10000000000) := sin_encl2 _ (1123/256) (iadd (-1919011227/2000000000) (-9346932947/10000000000) (imul_py (-1184295629/1250000000) (-189352481/200000000) pt100.2 hd5.1 (by norm_num)) (imul_nx (-120691103/10000000000) (120691103/10000000000) pt100.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-71136723/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-709941157/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1919011227/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9346932947/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1590666101/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-574224261/5000000000) := imul_px (-1590666101/10000000000) (-574224261/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2145520609/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-3780056707/10000000000) := imul_px (-2145520609/5000000000) (-3780056707/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (588173157/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2241043933/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-9140965493/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7371874587/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (375103053123228554229/9420800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (23493191808636081051/588800000000000000) := imul_nn (375103053123228554229/9420800000000000000) (23493191808636081051/588800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (2220193/1048576) (2307935/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2211/1024) (43871/1048576) (by norm_num) hx6
  have hc6r : (-2949099919/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1039456351/2000000000) := cos_encl2 _ (2211/1024) (isub (-2949099919/5000000000) (-1039456351/2000000000) (imul_py (-1387542413/2500000000) (-5545311941/10000000000) pt101.1 hd6.1 (by norm_num)) (imul_px (-174015093/5000000000) (174015093/5000000000) pt101.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (403944907/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8550601863/10000000000) := sin_encl2 _ (2211/1024) (iadd (403944907/500000000) (8550601863/10000000000) (imul_nn (8311109723/10000000000) (207959757/250000000) pt101.2 hd6.1 (by norm_num)) (imul_nx (-232211583/10000000000) (232211583/10000000000) pt101.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2949099919/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1039456351/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (403944907/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8550601863/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-300991349/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1896994259/10000000000) := imul_px (-300991349/1250000000) (-1896994259/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (294877671/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (174538487/500000000) := imul_nn (294877671/1000000000) (174538487/500000000) hp6 hs6 (by norm_num)
  have hS6 : (175070993/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4654112703/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-6192188783/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3881104847/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (407374343794385189271/9420800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (31892980865493919509/736000000000000000) := imul_nn (407374343794385189271/9420800000000000000) (31892980865493919509/736000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5812147/1048576) (5907533/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (11445/2048) (47693/1048576) (by norm_num) hx7
  have hc7r : (7382628143/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7972979301/10000000000) := cos_encl2 _ (11445/2048) (isub (7382628143/10000000000) (7972979301/10000000000) (imul_nn (7673830789/10000000000) (1536355331/2000000000) pt102.1 hd7.1 (by norm_num)) (imul_nx (-145601323/5000000000) (145601323/5000000000) pt102.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1350352421/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209270017/2000000000) := sin_encl2 _ (11445/2048) (iadd (-1350352421/2000000000) (-1209270017/2000000000) (imul_py (-6402367331/10000000000) (-6395744859/10000000000) pt102.2 hd7.1 (by norm_num)) (imul_px (-174697387/5000000000) (174697387/5000000000) pt102.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (7382628143/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7972979301/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1350352421/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1209270017/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2470831781/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3013504059/10000000000) := imul_nn (2470831781/10000000000) (3013504059/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2551927171/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-63237617/312500000) := imul_px (-2551927171/10000000000) (-63237617/312500000) hp7 hs7 (by norm_num)
  have hS7 : (9473671501/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2464345893/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4372057977/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5904708591/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (435329007308936245449/9420800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (136326108031046781393/2944000000000000000) := imul_nn (435329007308936245449/9420800000000000000) (136326108031046781393/2944000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (291851/131072) (304629/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1165/512) (6389/131072) (by norm_num) hx8
  have hc8r : (-1712154371/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1219636667/2000000000) := cos_encl2 _ (1165/512) (isub (-1712154371/2500000000) (-1219636667/2000000000) (imul_py (-6477247891/10000000000) (-202173529/312500000) pt103.1 hd8.1 (by norm_num)) (imul_px (-371369593/10000000000) (371369593/10000000000) pt103.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (7293964639/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3967236127/5000000000) := sin_encl2 _ (1165/512) (iadd (7293964639/10000000000) (3967236127/5000000000) (imul_nn (7609692917/10000000000) (952342997/1250000000) pt103.2 hd8.1 (by norm_num)) (imul_nx (-157864139/5000000000) (157864139/5000000000) pt103.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1712154371/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1219636667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (7293964639/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3967236127/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-151334557/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1893268357/10000000000) := imul_px (-151334557/625000000) (-1893268357/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (226451579/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2805260703/10000000000) := imul_nn (226451579/1000000000) (2805260703/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7052318589/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2607115277/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1619900041/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-193715493/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (114996692010141092529/2355200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (144047846065643660049/2944000000000000000) := imul_nn (114996692010141092529/2355200000000000000) (144047846065643660049/2944000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2539655/524288) (2593657/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5013/1024) (27001/524288) (by norm_num) hx9
  have hc9r : (164020489/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2327364043/10000000000) := cos_encl2 _ (5013/1024) (isub (164020489/1250000000) (2327364043/10000000000) (imul_nn (14207473/78125000) (1820971411/10000000000) pt104.1 hd9.1 (by norm_num)) (imul_nx (-63299079/1250000000) (63299079/1250000000) pt104.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2481646517/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9725985151/10000000000) := sin_encl2 _ (5013/1024) (iadd (-2481646517/2500000000) (-9725985151/10000000000) (imul_py (-614550341/625000000) (-9819765763/10000000000) pt104.2 hd9.1 (by norm_num)) (imul_px (-23445153/2500000000) (23445153/2500000000) pt104.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (164020489/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2327364043/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2481646517/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9725985151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (76252909/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (155157677/2000000000) := imul_nn (76252909/2000000000) (155157677/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3308863601/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1412999273/5000000000) := imul_px (-3308863601/10000000000) (-1412999273/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (3716791567/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11204249493/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1957692753/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2962723217/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (48204388663301458539/942080000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3281634263296850877/64000000000000000) := imul_nn (48204388663301458539/942080000000000000) (3281634263296850877/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (236599/262144) (264905/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1959/2048) (14153/262144) (by norm_num) hx10
  have hc10r : (664235219/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (193896527/312500000) := cos_encl2 _ (1959/2048) (isub (664235219/1250000000) (193896527/312500000) (imul_nn (2877542687/5000000000) (2881742621/5000000000) pt105.1 hd10.1 (by norm_num)) (imul_px (-220601811/5000000000) (220601811/5000000000) pt105.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7848962673/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4241603589/5000000000) := sin_encl2 _ (1959/2048) (iadd (7848962673/10000000000) (4241603589/5000000000) (imul_nn (2040032461/2500000000) (8172040007/10000000000) pt105.2 hd10.1 (by norm_num)) (imul_px (-311167171/10000000000) (311167171/10000000000) pt105.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (664235219/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (193896527/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7848962673/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4241603589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (727581467/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (196209581/1000000000) := imul_nn (727581467/5000000000) (196209581/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (2149374053/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2682626901/10000000000) := imul_nn (2149374053/10000000000) (2682626901/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2222186517/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (13166345303/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-477443107/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-3242819533/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (250998488732435005233/4710400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (157203616189446883017/2944000000000000000) := imul_nn (250998488732435005233/4710400000000000000) (157203616189446883017/2944000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (3167261/1048576) (3284963/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (6301/2048) (58851/1048576) (by norm_num) hx11
  have hc11r : (-5007671909/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9926791989/10000000000) := cos_encl2 _ (6301/2048) (isub (-5007671909/5000000000) (-9926791989/10000000000) (imul_py (-498946313/500000000) (-9963209547/10000000000) pt106.1 hd11.1 (by norm_num)) (imul_px (-18208779/5000000000) (18208779/5000000000) pt106.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (87782707/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1208932901/10000000000) := sin_encl2 _ (6301/2048) (iadd (87782707/10000000000) (1208932901/10000000000) (imul_nn (323923411/5000000000) (324434393/5000000000) pt106.2 hd11.1 (by norm_num)) (imul_nx (-112012823/2000000000) (112012823/2000000000) pt106.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5007671909/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9926791989/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (87782707/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1208932901/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-3019741003/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2576471399/10000000000) := imul_px (-3019741003/10000000000) (-2576471399/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (11391879/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (91126783/2500000000) := imul_nn (11391879/5000000000) (91126783/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1173801013/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (661867119/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-3808152977/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2878312401/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-661867119/1250000000) (-513537943/2000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-84802547901/5000000000) (-63961852797/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-33217151033/10000000000) (-28341185389/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-208117183787/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-94870727901/10000000000) := iadd (-208117183787/10000000000) (-94870727901/10000000000) (iadd (-87450016377/5000000000) (-4158096407/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (130421019589/10000000000) (235822535079/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (50370467/400000000) (3808152977/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (125310669/5000000000) (1002394613/2500000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (766270551/62500000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (117156326033/5000000000) := isub (766270551/62500000) (117156326033/5000000000) (isub (31653216653/2500000000) (58640818351/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1127206237/10000000000) (754935251/5000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (506300627/10000000000) (4058546717/5000000000) hT hi11 (by norm_num)
  have hY := iadd (102094179/625000000) (300842623/312500000) u1 u2 (by norm_num)
  have v1 := imul_px (-16811413079/2500000000) (-11450868523/2000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-91126783/5000000000) (-4983947/5000000000) hM hi11 (by norm_num)
  have hYI := isub (-33617842211/5000000000) (-57072089049/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2480877254609/5000000000) (-2470179754847/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (13917926291/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (5091477991/40000000) (1498321353831/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (0) (25365917/250000000) hwi hi11 (by norm_num)
  have hZ := iadd (5091477991/40000000) (1499335990511/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-420285327/500000000) (0) hwi hr11 (by norm_num)
  have g4 := imul_py (-36171898117/2000000000) (-225119911/200000000) hw hi11 (by norm_num)
  have hZI := isub (285028901/1000000000) (36171898117/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-40657543003/2000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-5270554709/625000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (75580462891/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (269300641933/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5270554709/625000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (5270554709/625000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (75580462891/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (1/2) (9/16) (65559/2944) (5058523/16777216) (5270554709/625000000) (75580462891/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (522273/23552) ≤ t) (h4 : t ≤ (65559/2944)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (522273/23552) ≤ t ∧ t ≤ (65559/2944) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (181006028716048959411/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (22721018005193858103/1472000000000000000) := imul_nn (181006028716048959411/11776000000000000000) (22721018005193858103/1472000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1470305/524288) (1504415/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2905/1024) (17055/524288) (by norm_num) hx2
  have hc2r : (-2409254833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4718400903/5000000000) := cos_encl2 _ (2905/1024) (isub (-2409254833/2500000000) (-4718400903/5000000000) (imul_py (-9539434203/10000000000) (-1906877387/2000000000) pt107.1 hd2.1 (by norm_num)) (imul_px (-97585129/10000000000) (97585129/10000000000) pt107.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2687962451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (331018203/1000000000) := sin_encl2 _ (2905/1024) (iadd (2687962451/10000000000) (331018203/1000000000) (imul_nn (2998278633/10000000000) (374983231/1250000000) pt107.2 hd2.1 (by norm_num)) (imul_nx (-155158091/5000000000) (155158091/5000000000) pt107.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2409254833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4718400903/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2687962451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (331018203/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6525494641/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6119007427/10000000000) := imul_px (-6525494641/10000000000) (-6119007427/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1742927587/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (11207083/50000000) := imul_nn (1742927587/10000000000) (11207083/50000000) hp2 hs2 (by norm_num)
  have hS2 : (3474505359/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3880992573/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1742927587/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (11207083/50000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3r : (286887767919536527797/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (72023923032850905441/2944000000000000000) := imul_nn (286887767919536527797/11776000000000000000) (72023923032850905441/2944000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2890145/524288) (2944095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (11395/2048) (26975/524288) (by norm_num) hx3
  have hc3r : (3587140473/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (393107587/500000000) := cos_encl2 _ (11395/2048) (isub (3587140473/5000000000) (393107587/500000000) (imul_nn (3756618767/5000000000) (470199697/625000000) pt108.1 hd3.1 (by norm_num)) (imul_nx (-84739147/2500000000) (84739147/2500000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1395011599/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774023807/1250000000) := sin_encl2 _ (11395/2048) (iadd (-1395011599/2000000000) (-774023807/1250000000) (imul_py (-6587984117/10000000000) (-3289632167/5000000000) pt108.2 hd3.1 (by norm_num)) (imul_px (-193536939/5000000000) (193536939/5000000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3587140473/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (393107587/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1395011599/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-774023807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (3610583909/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2118999519/5000000000) := imul_nn (3610583909/10000000000) (2118999519/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-751964349/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1558164741/5000000000) := imul_px (-751964349/2000000000) (-1558164741/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1771272317/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8118991611/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1008447079/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-437456441/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp54 rp55 h1 h2
  have hx4r : (362012057432340775767/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (4544203601035860801/147200000000000000) := imul_nn (362012057432340775767/11776000000000000000) (4544203601035860801/147200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (735113/131072) (752119/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (11619/2048) (8503/131072) (by norm_num) hx4
  have hc4r : (1952140881/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8568918023/10000000000) := cos_encl2 _ (11619/2048) (isub (1952140881/2500000000) (8568918023/10000000000) (imul_nn (511257261/625000000) (8197365371/10000000000) pt109.1 hd4.1 (by norm_num)) (imul_nx (-92888163/2500000000) (92888163/2500000000) pt109.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1564798361/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5183570489/10000000000) := sin_encl2 _ (11619/2048) (iadd (-1564798361/2500000000) (-5183570489/10000000000) (imul_py (-5727407877/10000000000) (-714419507/1250000000) pt109.2 hd4.1 (by norm_num)) (imul_px (-531785567/10000000000) (531785567/10000000000) pt109.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1952140881/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8568918023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1564798361/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5183570489/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1641547711/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1964433769/5000000000) := imul_nn (1641547711/5000000000) (1964433769/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1434926899/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-108971109/500000000) := imul_px (-1434926899/5000000000) (-108971109/500000000) hp4 hs4 (by norm_num)
  have hS4 : (1036818469/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (12047859149/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1221686989/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1527167531/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5r : (840565966840207428591/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (10551314010132550941/294400000000000000) := imul_nn (840565966840207428591/23552000000000000000) (10551314010132550941/294400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1120367/262144) (1159825/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (8907/2048) (19729/262144) (by norm_num) hx5
  have hc5r : (-4256794837/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2839757063/10000000000) := cos_encl2 _ (8907/2048) (isub (-4256794837/10000000000) (-2839757063/10000000000) (imul_py (-888326879/2500000000) (-110726387/312500000) pt110.1 hd5.1 (by norm_num)) (imul_nx (-703487321/10000000000) (703487321/10000000000) pt110.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-150231701/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1131688947/1250000000) := sin_encl2 _ (8907/2048) (iadd (-150231701/156250000) (-1131688947/1250000000) (imul_py (-9347406363/10000000000) (-9320934077/10000000000) pt110.2 hd5.1 (by norm_num)) (imul_nx (-267422501/10000000000) (267422501/10000000000) pt110.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4256794837/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2839757063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-150231701/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1131688947/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1721520613/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-259635923/2500000000) := imul_px (-1721520613/10000000000) (-259635923/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-3888401183/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-662202233/2000000000) := imul_px (-3888401183/10000000000) (-662202233/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (8646664077/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (11009315457/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-8775149139/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6365346227/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6r : (935787593271656166033/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (23493191808636081051/588800000000000000) := imul_nn (935787593271656166033/23552000000000000000) (23493191808636081051/588800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (2132129/1048576) (2307935/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (271/128) (87903/1048576) (by norm_num) hx6
  have hc6r : (-5912327233/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4461559159/10000000000) := cos_encl2 _ (271/128) (isub (-5912327233/10000000000) (-4461559159/10000000000) (imul_py (-5196072187/10000000000) (-1035562841/2000000000) pt111.1 hd6.1 (by norm_num)) (imul_px (-358127523/5000000000) (358127523/5000000000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8078439349/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1795928721/2000000000) := sin_encl2 _ (271/128) (iadd (8078439349/10000000000) (1795928721/2000000000) (imul_nn (2128507603/2500000000) (4272026271/5000000000) pt111.2 hd6.1 (by norm_num)) (imul_nx (-435591063/10000000000) (435591063/10000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-5912327233/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4461559159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8078439349/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1795928721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-2157985753/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1455934777/10000000000) := imul_px (-2157985753/10000000000) (-1455934777/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (329528321/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (409693641/1250000000) := imul_nn (329528321/1250000000) (409693641/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1622169581/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (238834517/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-6138922571/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3087797099/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp63 rp64 h1 h2
  have hx7r : (1016296331277077683467/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (31892980865493919509/736000000000000000) := imul_nn (1016296331277077683467/23552000000000000000) (31892980865493919509/736000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5716891/1048576) (5907557/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1419/256) (95333/1048576) (by norm_num) hx7
  have hc7r : (3369762843/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7996410447/10000000000) := cos_encl2 _ (1419/256) (isub (3369762843/5000000000) (7996410447/10000000000) (imul_nn (7352710937/10000000000) (1845806299/2500000000) pt112.1 hd7.1 (by norm_num)) (imul_nx (-613185251/10000000000) (613185251/10000000000) pt112.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1483147229/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3022672907/5000000000) := sin_encl2 _ (1419/256) (iadd (-1483147229/2000000000) (-3022672907/5000000000) (imul_py (-1348895633/2000000000) (-3358301897/5000000000) pt112.2 hd7.1 (by norm_num)) (imul_px (-33562899/500000000) (33562899/500000000) pt112.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3369762843/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7996410447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1483147229/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3022672907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1997297819/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1338127987/5000000000) := imul_nn (1997297819/10000000000) (1338127987/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-31023933/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-895786779/5000000000) := imul_px (-31023933/125000000) (-895786779/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (8485976143/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6114818327/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8620837211/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4879370657/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8r : (1086036172297264661973/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (136326108031046781393/2944000000000000000) := imul_nn (1086036172297264661973/23552000000000000000) (136326108031046781393/2944000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (279179/131072) (304629/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (4561/2048) (12725/131072) (by norm_num) hx8
  have hc8r : (-6870716589/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1060720219/2000000000) := cos_encl2 _ (4561/2048) (isub (-6870716589/10000000000) (-1060720219/2000000000) (imul_py (-6101536063/10000000000) (-6072781621/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_px (-384590263/5000000000) (384590263/5000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (7293132033/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8515193223/10000000000) := sin_encl2 _ (4561/2048) (iadd (7293132033/10000000000) (8515193223/10000000000) (imul_nn (3942746919/5000000000) (3961415709/5000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-118472361/2000000000) (118472361/2000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6870716589/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1060720219/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (7293132033/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8515193223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2133114419/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-144590357/1000000000) := imul_px (-2133114419/10000000000) (-144590357/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (1988302939/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1321833117/5000000000) := imul_nn (1988302939/10000000000) (1321833117/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1588215431/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2695933271/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-25908337/39062500) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2235704423/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9r : (286887767919657695133/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (144047846065643660049/2944000000000000000) := imul_nn (286887767919657695133/5888000000000000000) (144047846065643660049/2944000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2485895/524288) (2593657/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (9921/2048) (53881/524288) (by norm_num) hx9
  have hc9r : (144477509/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (466690947/2000000000) := cos_encl2 _ (9921/2048) (isub (144477509/5000000000) (466690947/2000000000) (imul_nn (1307733591/10000000000) (657338081/5000000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-1018778573/10000000000) (1018778573/10000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-10048313733/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-243143643/250000000) := sin_encl2 _ (9921/2048) (iadd (-10048313733/10000000000) (-243143643/250000000) (imul_py (-4956602329/5000000000) (-1972170959/2000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-5404363/400000000) (5404363/400000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (144477509/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (466690947/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-10048313733/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-243143643/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (36593037/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (135602643/2000000000) := imul_nn (36593037/5000000000) (135602643/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-23357263/80000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-153957603/625000000) := imul_px (-23357263/80000000) (-153957603/625000000) hp9 hs9 (by norm_num)
  have hS9 : (3213023899/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11461746299/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9552192147/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4699026071/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp72 rp73 h1 h2
  have hx10r : (120257802427279053903/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3281634263296850877/64000000000000000) := imul_nn (120257802427279053903/2355200000000000000) (3281634263296850877/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (833223/1048576) (1059129/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (231/256) (112953/1048576) (by norm_num) hx10
  have hc10r : (5316395461/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3521546573/5000000000) := cos_encl2 _ (231/256) (isub (5316395461/10000000000) (3521546573/5000000000) (imul_nn (1540441301/2500000000) (6197723403/10000000000) pt115.1 hd10.1 (by norm_num)) (imul_px (-845369743/10000000000) (845369743/10000000000) pt115.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (891832961/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257718821/5000000000) := sin_encl2 _ (231/256) (iadd (891832961/1250000000) (4257718821/5000000000) (imul_nn (3901142389/5000000000) (980977069/1250000000) pt115.2 hd10.1 (by norm_num)) (imul_px (-66762109/1000000000) (66762109/1000000000) pt115.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (5316395461/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3521546573/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (891832961/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4257718821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (10085721/80000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (60271731/312500000) := imul_nn (10085721/80000000) (60271731/312500000) hp10 hc10 (by norm_num)
  have hi10 : (845947079/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (145742831/625000000) := imul_nn (845947079/5000000000) (145742831/625000000) hp10 hs10 (by norm_num)
  have hS10 : (7686762923/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (13390441691/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7860297989/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-94685631/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11r : (626177978904867123741/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (157203616189446883017/2944000000000000000) := imul_nn (626177978904867123741/11776000000000000000) (157203616189446883017/2944000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (762451/262144) (821165/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3093/1024) (29357/262144) (by norm_num) hx11
  have hc11r : (-2012410259/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4864632427/5000000000) := cos_encl2 _ (3093/1024) (isub (-2012410259/2000000000) (-4864632427/5000000000) (imul_py (-992678183/1000000000) (-9864534319/10000000000) pt116.1 hd11.1 (by norm_num)) (imul_px (-27053893/2000000000) (27053893/2000000000) pt116.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (22159091/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1159786439/5000000000) := sin_encl2 _ (3093/1024) (iadd (22159091/2500000000) (1159786439/5000000000) (imul_nn (1200317479/10000000000) (1207891763/10000000000) pt116.2 hd11.1 (by norm_num)) (imul_nx (-222336223/2000000000) (222336223/2000000000) pt116.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2012410259/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4864632427/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (22159091/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1159786439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2611580577/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-108687427/500000000) := imul_px (-2611580577/10000000000) (-108687427/500000000) hp11 hc11 (by norm_num)
  have hi11 : (9901733/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (120407883/2000000000) := imul_nn (9901733/5000000000) (120407883/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (2537591173/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (11216693151/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-7840494523/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-22063767/125000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp78 rp79 h1 h2
  have hx12r : (1297799650704238754199/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (162907995053510036187/2944000000000000000) := imul_nn (1297799650704238754199/23552000000000000000) (162907995053510036187/2944000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (5073093/1048576) (5316411/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5073/1024) (121659/1048576) (by norm_num) hx12
  have hc12r : (312761171/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3520159843/10000000000) := cos_encl2 _ (5073/1024) (isub (312761171/2500000000) (3520159843/10000000000) (imul_nn (594386699/2500000000) (2393657731/10000000000) pt117.1 hd12.1 (by norm_num)) (imul_nx (-35203191/312500000) (35203191/312500000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4993507079/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1873245007/2000000000) := sin_encl2 _ (5073/1024) (iadd (-4993507079/5000000000) (-1873245007/2000000000) (imul_py (-4854647327/5000000000) (-9643944539/10000000000) pt117.2 hd12.1 (by norm_num)) (imul_px (-17357469/625000000) (17357469/625000000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (312761171/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (3520159843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4993507079/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1873245007/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (66179613/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (870007939/10000000000) := imul_nn (66179613/2500000000) (870007939/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-2468291779/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-198187373/1000000000) := imul_px (-2468291779/10000000000) (-198187373/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (2669950399/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1208670109/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5154393151/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-374697509/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-5287931727/10000000000) (-2002462799/10000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-114781542319/5000000000) (-41545174957/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (198538839/625000000) (2610023817/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-231674394941/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-14930543489/2000000000) := iadd (-231674394941/10000000000) (-14930543489/2000000000) (iadd (-46970203273/2000000000) (-85092812713/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (118413977983/10000000000) (269154903791/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (702557829/5000000000) (563761751/1250000000) hM hI12 (by norm_num)
  have f3 := icmul (-7404875337/2500000000) (-594562119/250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (27537273747/2000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (297369289481/10000000000) := isub (27537273747/2000000000) (297369289481/10000000000) (isub (4556155359/400000000) (267749788133/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-190314237/5000000000) (-99269419/10000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-54965604871/10000000000) (-5493584083/1250000000) hT hi12 (by norm_num)
  have hY := iadd (-11069246669/2000000000) (-44047942083/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5870214847/10000000000) (4843482547/2500000000) hT hr12 (by norm_num)
  have v2 := imul_nx (92900331/1250000000) (539938827/5000000000) hM hi12 (by norm_num)
  have hYI := isub (4790337193/10000000000) (931536377/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2480838192109/5000000000) (-1229888743241/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (27719142747/10000000000) (13917926291/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-215834892251/5000000000) (-130229697697/10000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-6870700609/5000000000) (-2746792041/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (-11135279643/250000000) (-135723281779/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (146755371/2000000000) (1210870637/2500000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (48749683821/500000000) (1224686502923/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-305988181517/2500000000) (-60634387117/625000000) g3 g4 (by norm_num)
  have hPR2 : (-42548711427/2000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-23961061781/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14983916657/1250000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (288236966761/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23961061781/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (23961061781/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (14983916657/1250000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (9/16) (5/8) (65559/2944) (4146491/16777216) (23961061781/5000000000) (14983916657/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (260037/11776) ≤ t) (h4 : t ≤ (522273/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (260037/11776) ≤ t ∧ t ≤ (522273/23552) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp118 rp119 h1 h2
  have hx2r : (90121956695512161759/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (181006028716524227841/11776000000000000000) := imul_nn (90121956695512161759/5888000000000000000) (181006028716524227841/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2872633/1048576) (2940615/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5677/2048) (33991/1048576) (by norm_num) hx2
  have hc2r : (-4720877289/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-368105601/400000000) := cos_encl2 _ (5677/2048) (isub (-4720877289/5000000000) (-368105601/400000000) (imul_py (-2331161733/2500000000) (-9319747671/10000000000) pt47.1 hd2.1 (by norm_num)) (imul_px (-58553823/5000000000) (58553823/5000000000) pt47.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (206777633/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (78297643/200000000) := sin_encl2 _ (5677/2048) (iadd (206777633/625000000) (78297643/200000000) (imul_nn (3526087/9765625) (361261119/1000000000) pt47.2 hd2.1 (by norm_num)) (imul_nx (-3778387/125000000) (3778387/125000000) pt47.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4720877289/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-368105601/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (206777633/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (78297643/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6122221717/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-218876849/400000000) := imul_px (-6122221717/10000000000) (-218876849/400000000) hp2 hc2 (by norm_num)
  have hi2 : (1967211001/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1269243779/5000000000) := imul_nn (1967211001/10000000000) (1269243779/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3877778283/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (181123151/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1967211001/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1269243779/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp120 rp121 h1 h2
  have hx3r : (142839921854073482793/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (573775535840024114727/23552000000000000000) := imul_nn (142839921854073482793/5888000000000000000) (573775535840024114727/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1418183/262144) (1445177/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (11185/2048) (13497/262144) (by norm_num) hx3
  have hc3r : (6423249069/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1437279821/2000000000) := cos_encl2 _ (11185/2048) (isub (6423249069/10000000000) (1437279821/2000000000) (imul_nn (1360062271/2000000000) (6809336819/10000000000) pt50.1 hd3.1 (by norm_num)) (imul_nx (-188531143/5000000000) (188531143/5000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-7674042947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348157591/500000000) := sin_encl2 _ (11185/2048) (iadd (-7674042947/10000000000) (-348157591/500000000) (imul_py (-7323450833/10000000000) (-3656871967/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-175296057/5000000000) (175296057/5000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (6423249069/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1437279821/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-7674042947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-348157591/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1408911417/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (361668473/1000000000) := imul_nn (1408911417/5000000000) (361668473/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3862100273/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3054673419/10000000000) := imul_px (-3862100273/10000000000) (-3054673419/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6695601117/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1628952701/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-236861159/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-516185861/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp122 rp123 h1 h2
  have hx4r : (180243913391145240723/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (36201205743281656647/1177600000000000000) := imul_nn (180243913391145240723/5888000000000000000) (36201205743281656647/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5745267/1048576) (5881229/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5677/1024) (67981/1048576) (by norm_num) hx4
  have hc4r : (867186159/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1565319327/2000000000) := cos_encl2 _ (5677/1024) (isub (867186159/1250000000) (1565319327/2000000000) (imul_nn (1843569457/2500000000) (7389808079/10000000000) pt53.1 hd4.1 (by norm_num)) (imul_nx (-109197139/2500000000) (109197139/2500000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-180408971/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6244011819/10000000000) := sin_encl2 _ (5677/1024) (iadd (-180408971/250000000) (-6244011819/10000000000) (imul_py (-673726477/1000000000) (-6723105889/10000000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-47909407/1000000000) (47909407/1000000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (867186159/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1565319327/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-180408971/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6244011819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1226385889/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1645339871/5000000000) := imul_nn (1226385889/5000000000) (1645339871/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-151705313/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2207590581/10000000000) := imul_px (-151705313/500000000) (-2207590581/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1829674579/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11435443247/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1232248883/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1361888221/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp124 rp125 h1 h2
  have hx5r : (418513406435383447179/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (84056596684115953227/2355200000000000000) := imul_nn (418513406435383447179/11776000000000000000) (84056596684115953227/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4323897/1048576) (4481479/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (8599/2048) (78791/1048576) (by norm_num) hx5
  have hc5r : (-1392027831/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26533471/62500000) := cos_encl2 _ (8599/2048) (isub (-1392027831/2500000000) (-26533471/62500000) (imul_py (-4913669187/10000000000) (-4899797497/10000000000) pt56.1 hd5.1 (by norm_num)) (imul_nx (-654442137/10000000000) (654442137/10000000000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4539372237/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4157860599/5000000000) := sin_encl2 _ (8599/2048) (iadd (-4539372237/5000000000) (-4157860599/5000000000) (imul_py (-272172709/312500000) (-1085617373/1250000000) pt56.2 hd5.1 (by norm_num)) (imul_nx (-184608893/5000000000) (184608893/5000000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1392027831/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-26533471/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4539372237/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4157860599/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2036347293/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-634828329/5000000000) := imul_px (-2036347293/10000000000) (-634828329/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1660120969/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1243489637/5000000000) := imul_px (-1660120969/5000000000) (-1243489637/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3556012801/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10165786589/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-824923747/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1302688929/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp126 rp127 h1 h2
  have hx6r : (465923757099412863477/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (187157518654521758397/4710400000000000000) := imul_nn (465923757099412863477/11776000000000000000) (187157518654521758397/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1957083/1048576) (2132773/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1997/1024) (87845/1048576) (by norm_num) hx6
  have hc6r : (-1120450717/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2912445729/10000000000) := cos_encl2 _ (1997/1024) (isub (-1120450717/2500000000) (-2912445729/10000000000) (imul_py (-1851811309/5000000000) (-3690625979/10000000000) pt59.1 hd6.1 (by norm_num)) (imul_px (-3112721/40000000) (3112721/40000000) pt59.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8946004823/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2399786719/2500000000) := sin_encl2 _ (1997/1024) (iadd (8946004823/10000000000) (2399786719/2500000000) (imul_nn (1851255547/2000000000) (2322218491/2500000000) pt59.2 hd6.1 (by norm_num)) (imul_nx (-19392057/625000000) (19392057/625000000) pt59.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1120450717/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2912445729/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8946004823/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2399786719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1462542217/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-379851759/5000000000) := imul_px (-1462542217/10000000000) (-379851759/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2333540939/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3132479933/10000000000) := imul_nn (2333540939/10000000000) (3132479933/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1129896677/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9406083071/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5915696531/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2078275783/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp128 rp129 h1 h2
  have hx7r : (506008637429653552023/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (254074082819507707923/5888000000000000000) := imul_nn (506008637429653552023/11776000000000000000) (254074082819507707923/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1381595/262144) (1429285/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2745/512) (23845/262144) (by norm_num) hx7
  have hc7r : (529370079/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (211504011/312500000) := cos_encl2 _ (2745/512) (isub (529370079/1000000000) (211504011/312500000) (imul_nn (3009206893/5000000000) (1510853839/2500000000) pt62.1 hd7.1 (by norm_num)) (imul_nx (-181178249/2500000000) (181178249/2500000000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1663471/1953125) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-184614383/250000000) := sin_encl2 _ (2745/512) (iadd (-1663471/1953125) (-184614383/250000000) (imul_py (-3983626829/5000000000) (-3967146591/5000000000) pt62.2 hd7.1 (by norm_num)) (imul_px (-274858931/5000000000) (274858931/5000000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (529370079/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (211504011/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1663471/1953125) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-184614383/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1230086309/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (401155281/2000000000) := imul_nn (1230086309/10000000000) (401155281/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1262028409/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1715938501/10000000000) := imul_px (-1262028409/5000000000) (-1715938501/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3439784847/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2852964869/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8439753349/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-948553571/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp130 rp131 h1 h2
  have hx8r : (540731740173556379337/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1086036172298218332471/23552000000000000000) := imul_nn (540731740173556379337/11776000000000000000) (1086036172298218332471/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (253683/131072) (279181/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (4163/2048) (12749/131072) (by norm_num) hx8
  have hc8r : (-2663699247/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1782423549/5000000000) := cos_encl2 _ (4163/2048) (isub (-2663699247/5000000000) (-1782423549/5000000000) (imul_py (-17408843/39062500) (-554447723/1250000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-435367343/5000000000) (435367343/5000000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1059519667/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9385478263/10000000000) := sin_encl2 _ (4163/2048) (iadd (1059519667/1250000000) (9385478263/10000000000) (imul_nn (1113705541/1250000000) (8951991271/10000000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-27092937/625000000) (27092937/625000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2663699247/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1782423549/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1059519667/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9385478263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-726196483/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-749416319/10000000000) := imul_px (-726196483/5000000000) (-749416319/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1781891469/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (511747061/2000000000) := imul_nn (1781891469/10000000000) (511747061/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (678397091/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10662443157/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-166446547/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1235478979/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp132 rp133 h1 h2
  have hx9r : (142839921854133811377/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1147551071679584973303/23552000000000000000) := imul_nn (142839921854133811377/2944000000000000000) (1147551071679584973303/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2378413/524288) (2486099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (9501/2048) (53843/524288) (by norm_num) hx9
  have hc9r : (-1755855341/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (59289129/2000000000) := cos_encl2 _ (9501/2048) (isub (-1755855341/10000000000) (59289129/2000000000) (imul_py (-731633939/10000000000) (-727775757/10000000000) pt68.1 hd9.1 (by norm_num)) (imul_nx (-512110701/5000000000) (512110701/5000000000) pt68.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-10048336561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-307670949/312500000) := sin_encl2 _ (9501/2048) (iadd (-10048336561/10000000000) (-307670949/312500000) (imul_py (-9973199677/10000000000) (-2480151813/2500000000) pt68.2 hd9.1 (by norm_num)) (imul_nx (-18784221/2500000000) (18784221/2500000000) pt68.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1755855341/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (59289129/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-10048336561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-307670949/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-88944163/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (37541689/5000000000) := imul_px (-88944163/2000000000) (37541689/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1272514973/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-236845007/1250000000) := imul_px (-1272514973/5000000000) (-236845007/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (4982455913/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2147505307/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4601445913/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-626047807/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp134 rp135 h1 h2
  have hx10r : (59875731982664934507/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26143000527690114219/512000000000000000) := imul_nn (59875731982664934507/1177600000000000000) (26143000527690114219/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (304047/524288) (416849/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11/16) (56401/524288) (by norm_num) hx10
  have hc10r : (3500471679/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (336441469/400000000) := cos_encl2 _ (11/16) (isub (3500471679/5000000000) (336441469/400000000) (imul_nn (7683630621/10000000000) (3864174731/5000000000) pt71.1 hd10.1 (by norm_num)) (imul_px (-682687263/10000000000) (682687263/10000000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5477962507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1435491717/2000000000) := sin_encl2 _ (11/16) (iadd (5477962507/10000000000) (1435491717/2000000000) (imul_nn (6309350291/10000000000) (6346070801/10000000000) pt71.2 hd10.1 (by norm_num)) (imul_px (-103923473/1250000000) (103923473/1250000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3500471679/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (336441469/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5477962507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1435491717/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1244962183/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (62330381/312500000) := imul_nn (1244962183/10000000000) (62330381/312500000) hp10 hc10 (by norm_num)
  have hi10 : (487066943/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (21275557/125000000) := imul_nn (487066943/5000000000) (21275557/125000000) hp10 hs10 (by norm_num)
  have hS10 : (389213631/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (12732098727/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-411437897/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-57127779/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp136 rp137 h1 h2
  have hx11r : (311770746526213172529/5888000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1252355957810689484799/23552000000000000000) := imul_nn (311770746526213172529/5888000000000000000) (1252355957810689484799/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2815119/1048576) (3050353/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (179/64) (117617/1048576) (by norm_num) hx11
  have hc11r : (-4895380243/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2243362449/2500000000) := cos_encl2 _ (179/64) (isub (-4895380243/5000000000) (-2243362449/2500000000) (imul_py (-4705854519/5000000000) (-2338125311/2500000000) pt74.1 hd11.1 (by norm_num)) (imul_px (-47381431/1250000000) (47381431/1250000000) pt74.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1151177623/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2217502531/5000000000) := sin_encl2 _ (179/64) (iadd (1151177623/5000000000) (2217502531/5000000000) (imul_nn (3358050763/10000000000) (675861909/2000000000) pt74.2 hd11.1 (by norm_num)) (imul_nx (-1055695517/10000000000) (1055695517/10000000000) pt74.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4895380243/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2243362449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1151177623/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2217502531/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1093745521/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-742821671/5000000000) := imul_px (-1093745521/5000000000) (-742821671/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (95294419/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (990886649/10000000000) := imul_nn (95294419/2500000000) (990886649/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2019963527/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2249291077/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-980947533/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-218653913/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp138 rp139 h1 h2
  have hx12r : (646167670490678501331/11776000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1297799650705194513789/23552000000000000000) := imul_nn (646167670490678501331/11776000000000000000) (1297799650705194513789/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (603729/131072) (634159/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (9671/2048) (15215/131072) (by norm_num) hx12
  have hc12r : (-8309589/78125000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1258545201/10000000000) := cos_encl2 _ (9671/2048) (isub (-8309589/78125000) (1258545201/10000000000) (imul_nn (97129483/10000000000) (48894163/5000000000) pt77.1 hd12.1 (by norm_num)) (imul_nx (-1857211/16000000) (1857211/16000000) pt77.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-10010873251/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4960399711/5000000000) := sin_encl2 _ (9671/2048) (iadd (-10010873251/10000000000) (-4960399711/5000000000) (imul_py (-9999521861/10000000000) (-2483037703/2500000000) pt77.2 hd12.1 (by norm_num)) (imul_px (-1135139/1000000000) (1135139/1000000000) pt77.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8309589/78125000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (1258545201/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-10010873251/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4960399711/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-225061661/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (133152961/5000000000) := imul_px (-225061661/10000000000) (133152961/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-264785367/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-12309779/80000000) := imul_px (-264785367/1250000000) (-12309779/80000000) hp12 hs12 (by norm_num)
  have hS12 : (3814865393/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (11512761307/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-12457329/12500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1976030201/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp140 rp141 h1 h2
  have hx13r : (666981736065981782163/11776000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (133960379576997570339/2355200000000000000) := imul_nn (666981736065981782163/11776000000000000000) (133960379576997570339/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 9 (11799/131072) (43241/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (215/1024) (15721/131072) (by norm_num) hx13
  have hc13r : (9460055601/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (10030375119/10000000000) := cos_encl2 _ (215/1024) (isub (9460055601/10000000000) (10030375119/10000000000) (imul_nn (194200803/200000000) (978039057/1000000000) pt80.1 hd13.1 (by norm_num)) (imul_px (-249984549/10000000000) (249984549/10000000000) pt80.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (896148381/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1628646869/5000000000) := sin_encl2 _ (215/1024) (iadd (896148381/10000000000) (1628646869/5000000000) (imul_nn (413845033/2000000000) (1042108477/5000000000) pt80.2 hd13.1 (by norm_num)) (imul_px (-73317299/625000000) (73317299/625000000) pt80.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (9460055601/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (10030375119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (896148381/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1628646869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1381770021/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (2018844531/10000000000) := imul_nn (1381770021/10000000000) (2018844531/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (130894681/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (163901389/2500000000) := imul_nn (130894681/10000000000) (163901389/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (2598317707/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (6765802919/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-9834968519/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-264084929/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2318053/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp142 rp143 h1 h2
  have hx14r : (8578156885261486623/147200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (172288548588827069187/2944000000000000000) := imul_nn (8578156885261486623/147200000000000000) (172288548588827069187/2944000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (1810731/1048576) (2069205/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (3789/2048) (129237/1048576) (by norm_num) hx14
  have hc14r : (-1970789893/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-387790907/2500000000) := cos_encl2 _ (3789/2048) (isub (-1970789893/5000000000) (-387790907/2500000000) (imul_py (-2756841201/10000000000) (-2735902213/10000000000) pt83.1 hd14.1 (by norm_num)) (imul_px (-236947717/2000000000) (236947717/2000000000) pt83.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1149961579/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9952263553/10000000000) := sin_encl2 _ (3789/2048) (iadd (1149961579/1250000000) (9952263553/10000000000) (imul_nn (2384868333/2500000000) (9612482853/10000000000) pt83.2 hd14.1 (by norm_num)) (imul_nx (-3397807/100000000) (3397807/100000000) pt83.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-1970789893/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-387790907/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1149961579/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (9952263553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-757426699/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-214319199/10000000000) := imul_px (-757426699/10000000000) (-214319199/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (1271091407/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1912459101/10000000000) := imul_nn (1271091407/10000000000) (1912459101/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (887841743/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (13317286639/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1070484639/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (74004307/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2201157/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp145 rp146 h1 h2
  have hx15r : (704193250143771207027/11776000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (5524771494846568107/92000000000000000) := imul_nn (704193250143771207027/11776000000000000000) (5524771494846568107/92000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (3408233/1048576) (3673751/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (1729/512) (132759/1048576) (by norm_num) hx15
  have hc15r : (-10019547099/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9351120477/10000000000) := cos_encl2 _ (1729/512) (isub (-10019547099/10000000000) (-9351120477/10000000000) (imul_py (-194486069/200000000) (-4823182063/5000000000) pt144.1 hd15.1 (by norm_num)) (imul_nx (-295243649/10000000000) (295243649/10000000000) pt144.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3563118203/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-541031123/5000000000) := sin_encl2 _ (1729/512) (iadd (-3563118203/10000000000) (-541031123/5000000000) (imul_py (-116596767/500000000) (-2313245109/10000000000) pt144.2 hd15.1 (by norm_num)) (imul_nx (-1231182863/10000000000) (1231182863/10000000000) pt144.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-10019547099/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9351120477/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3563118203/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-541031123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-461032383/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-306714837/2500000000) := imul_px (-461032383/2500000000) (-306714837/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-327901623/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1774571/125000000) := imul_px (-327901623/5000000000) (-1774571/125000000) hp15 hs15 (by norm_num)
  have hS15 : (2595079183/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (12090427291/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-4609840179/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (56258597/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1048575/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp148 rp149 h1 h2
  have hx16r : (360487826782410878577/5888000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (362012057432701144137/5888000000000000000) := imul_nn (360487826782410878577/5888000000000000000) (362012057432701144137/5888000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (4902097/1048576) (5174063/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (615/128) (135983/1048576) (by norm_num) hx16
  have hc16r : (-377390001/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1106495127/5000000000) := cos_encl2 _ (615/128) (isub (-377390001/10000000000) (1106495127/5000000000) (imul_nn (456962493/5000000000) (921675267/10000000000) pt147.1 hd16.1 (by norm_num)) (imul_nx (-1291314987/10000000000) (1291314987/10000000000) pt147.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-10076961217/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1950835591/2000000000) := sin_encl2 _ (615/128) (iadd (-10076961217/10000000000) (-1950835591/2000000000) (imul_py (-9957435147/10000000000) (-394948161/400000000) pt147.2 hd16.1 (by norm_num)) (imul_px (-11952607/1000000000) (11952607/1000000000) pt147.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-377390001/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1106495127/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-10076961217/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1950835591/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-66713807/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (195602697/5000000000) := imul_px (-66713807/10000000000) (195602697/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-222671653/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-1219271081/10000000000) := imul_px (-222671653/1250000000) (-1219271081/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (39505709/156250000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2496326537/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-5500526791/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-153840461/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-4680612257/10000000000) (-39505709/625000000) hM hS16 (by norm_num)
  have e2 := imul_px (-121975909847/5000000000) (-16985484017/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-66713807/625000000) (195602697/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-249699852863/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-11358289057/10000000000) := iadd (-249699852863/10000000000) (-11358289057/10000000000) (iadd (-248632431951/10000000000) (-17617575361/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (55831228539/10000000000) (276784126499/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (6009393/312500000) (2062697547/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (-222671653/78125000) (-1219271081/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (71214170741/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (305093797507/10000000000) := isub (71214170741/10000000000) (305093797507/10000000000) (isub (10341166689/2000000000) (276591825923/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-146702023/10000000000) (12508839/5000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-39502510947/10000000000) (-13461939287/5000000000) hT hi16 (by norm_num)
  have hY := iadd (-3964921297/1000000000) (-840589403/312500000) u1 u2 (by norm_num)
  have v1 := imul_px (-92462477/625000000) (8675102529/10000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (30481777/1000000000) (668014959/10000000000) hM hi16 (by norm_num)
  have hYI := isub (-2147414591/10000000000) (8370284759/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-984051619593/2000000000) (-2438843018941/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (13801216457/2500000000) (6929785687/625000000) hT h2s (by norm_num)
  have g1 := imul_nx (-9624157539/500000000) (16412457457/5000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-9875627737/5000000000) (-6730969643/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-106117203127/5000000000) (26093945271/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-92462477/1250000000) (867510253/2000000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (297361076409/5000000000) (876481603089/10000000000) hw hi16 (by norm_num)
  have hZI := isub (-175444260581/2000000000) (-590384601553/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-59338952487/2500000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (8602223393/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3903760463/625000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (75773146251/2500000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_zero
  have hdI : (3903760463/625000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (5/8) (3/4) (522273/23552) (2965823/16777216) (0) (3903760463/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (522273/23552) ≤ t) (h4 : t ≤ (65559/2944)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (522273/23552) ≤ t ∧ t ≤ (65559/2944) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp118 rp119 h1 h2
  have hx2r : (181006028716048959411/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (22721018005193858103/1472000000000000000) := imul_nn (181006028716048959411/11776000000000000000) (22721018005193858103/1472000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1470305/524288) (1504415/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2905/1024) (17055/524288) (by norm_num) hx2
  have hc2r : (-2409254833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4718400903/5000000000) := cos_encl2 _ (2905/1024) (isub (-2409254833/2500000000) (-4718400903/5000000000) (imul_py (-9539434203/10000000000) (-1906877387/2000000000) pt107.1 hd2.1 (by norm_num)) (imul_px (-97585129/10000000000) (97585129/10000000000) pt107.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2687962451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (331018203/1000000000) := sin_encl2 _ (2905/1024) (iadd (2687962451/10000000000) (331018203/1000000000) (imul_nn (2998278633/10000000000) (374983231/1250000000) pt107.2 hd2.1 (by norm_num)) (imul_nx (-155158091/5000000000) (155158091/5000000000) pt107.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2409254833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4718400903/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2687962451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (331018203/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-781104409/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5611154621/10000000000) := imul_px (-781104409/1250000000) (-5611154621/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (99891979/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (536596989/2500000000) := imul_nn (99891979/625000000) (536596989/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (468895591/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4388845379/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (99891979/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (536596989/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp120 rp121 h1 h2
  have hx3r : (286887767919536527797/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (72023923032850905441/2944000000000000000) := imul_nn (286887767919536527797/11776000000000000000) (72023923032850905441/2944000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2890145/524288) (2944095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (11395/2048) (26975/524288) (by norm_num) hx3
  have hc3r : (3587140473/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (393107587/500000000) := cos_encl2 _ (11395/2048) (isub (3587140473/5000000000) (393107587/500000000) (imul_nn (3756618767/5000000000) (470199697/625000000) pt108.1 hd3.1 (by norm_num)) (imul_nx (-84739147/2500000000) (84739147/2500000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1395011599/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774023807/1250000000) := sin_encl2 _ (11395/2048) (iadd (-1395011599/2000000000) (-774023807/1250000000) (imul_py (-6587984117/10000000000) (-3289632167/5000000000) pt108.2 hd3.1 (by norm_num)) (imul_px (-193536939/5000000000) (193536939/5000000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3587140473/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (393107587/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1395011599/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-774023807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (786823477/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (395676941/1000000000) := imul_nn (786823477/2500000000) (395676941/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-438790439/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1358229727/5000000000) := imul_px (-438790439/1250000000) (-1358229727/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1724614659/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8345614789/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-239006481/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-285035749/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp122 rp123 h1 h2
  have hx4r : (362012057432340775767/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (4544203601035860801/147200000000000000) := imul_nn (362012057432340775767/11776000000000000000) (4544203601035860801/147200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (735113/131072) (752119/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (11619/2048) (8503/131072) (by norm_num) hx4
  have hc4r : (1952140881/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8568918023/10000000000) := cos_encl2 _ (11619/2048) (isub (1952140881/2500000000) (8568918023/10000000000) (imul_nn (511257261/625000000) (8197365371/10000000000) pt109.1 hd4.1 (by norm_num)) (imul_nx (-92888163/2500000000) (92888163/2500000000) pt109.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1564798361/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5183570489/10000000000) := sin_encl2 _ (11619/2048) (iadd (-1564798361/2500000000) (-5183570489/10000000000) (imul_py (-5727407877/10000000000) (-714419507/1250000000) pt109.2 hd4.1 (by norm_num)) (imul_px (-531785567/10000000000) (531785567/10000000000) pt109.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1952140881/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8568918023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1564798361/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5183570489/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1380371449/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1801393777/5000000000) := imul_nn (1380371449/5000000000) (1801393777/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2631667637/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1832668117/10000000000) := imul_px (-2631667637/10000000000) (-1832668117/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4829600767/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11948402343/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-908743897/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-480547923/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp124 rp125 h1 h2
  have hx5r : (840565966840207428591/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (10551314010132550941/294400000000000000) := imul_nn (840565966840207428591/23552000000000000000) (10551314010132550941/294400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1120367/262144) (1159825/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (8907/2048) (19729/262144) (by norm_num) hx5
  have hc5r : (-4256794837/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2839757063/10000000000) := cos_encl2 _ (8907/2048) (isub (-4256794837/10000000000) (-2839757063/10000000000) (imul_py (-888326879/2500000000) (-110726387/312500000) pt110.1 hd5.1 (by norm_num)) (imul_nx (-703487321/10000000000) (703487321/10000000000) pt110.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-150231701/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1131688947/1250000000) := sin_encl2 _ (8907/2048) (iadd (-150231701/156250000) (-1131688947/1250000000) (imul_py (-9347406363/10000000000) (-9320934077/10000000000) pt110.2 hd5.1 (by norm_num)) (imul_nx (-267422501/10000000000) (267422501/10000000000) pt110.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4256794837/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2839757063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-150231701/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1131688947/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-778388949/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-849284961/10000000000) := imul_px (-778388949/5000000000) (-849284961/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1758148283/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-541525987/2000000000) := imul_px (-1758148283/5000000000) (-541525987/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (2025605909/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5549558691/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-8060016051/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-102207391/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp126 rp127 h1 h2
  have hx6r : (935787593271656166033/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (23493191808636081051/588800000000000000) := imul_nn (935787593271656166033/23552000000000000000) (23493191808636081051/588800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (2132129/1048576) (2307935/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (271/128) (87903/1048576) (by norm_num) hx6
  have hc6r : (-5912327233/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4461559159/10000000000) := cos_encl2 _ (271/128) (isub (-5912327233/10000000000) (-4461559159/10000000000) (imul_py (-5196072187/10000000000) (-1035562841/2000000000) pt111.1 hd6.1 (by norm_num)) (imul_px (-358127523/5000000000) (358127523/5000000000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8078439349/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1795928721/2000000000) := sin_encl2 _ (271/128) (iadd (8078439349/10000000000) (1795928721/2000000000) (imul_nn (2128507603/2500000000) (4272026271/5000000000) pt111.2 hd6.1 (by norm_num)) (imul_nx (-435591063/10000000000) (435591063/10000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-5912327233/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4461559159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8078439349/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1795928721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-120585237/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-145473191/1250000000) := imul_px (-120585237/625000000) (-145473191/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (2107238853/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1465159027/5000000000) := imul_nn (2107238853/10000000000) (1465159027/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1543264961/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4967665927/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2976388599/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-272506437/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp128 rp129 h1 h2
  have hx7r : (1016296331277077683467/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (31892980865493919509/736000000000000000) := imul_nn (1016296331277077683467/23552000000000000000) (31892980865493919509/736000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5716891/1048576) (5907557/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1419/256) (95333/1048576) (by norm_num) hx7
  have hc7r : (3369762843/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7996410447/10000000000) := cos_encl2 _ (1419/256) (isub (3369762843/5000000000) (7996410447/10000000000) (imul_nn (7352710937/10000000000) (1845806299/2500000000) pt112.1 hd7.1 (by norm_num)) (imul_nx (-613185251/10000000000) (613185251/10000000000) pt112.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1483147229/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3022672907/5000000000) := sin_encl2 _ (1419/256) (iadd (-1483147229/2000000000) (-3022672907/5000000000) (imul_py (-1348895633/2000000000) (-3358301897/5000000000) pt112.2 hd7.1 (by norm_num)) (imul_px (-33562899/500000000) (33562899/500000000) pt112.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3369762843/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7996410447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1483147229/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3022672907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1566049651/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2369785347/10000000000) := imul_nn (1566049651/10000000000) (2369785347/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2197698951/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1404744509/10000000000) := imul_px (-2197698951/10000000000) (-1404744509/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1547821899/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12305117201/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8150476149/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-716959201/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp130 rp131 h1 h2
  have hx8r : (1086036172297264661973/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (136326108031046781393/2944000000000000000) := imul_nn (1086036172297264661973/23552000000000000000) (136326108031046781393/2944000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (279179/131072) (304629/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (4561/2048) (12725/131072) (by norm_num) hx8
  have hc8r : (-6870716589/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1060720219/2000000000) := cos_encl2 _ (4561/2048) (isub (-6870716589/10000000000) (-1060720219/2000000000) (imul_py (-6101536063/10000000000) (-6072781621/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_px (-384590263/5000000000) (384590263/5000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (7293132033/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8515193223/10000000000) := sin_encl2 _ (4561/2048) (iadd (7293132033/10000000000) (8515193223/10000000000) (imul_nn (3942746919/5000000000) (3961415709/5000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-118472361/2000000000) (118472361/2000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6870716589/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1060720219/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (7293132033/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8515193223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-936571617/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-278736023/2500000000) := imul_px (-936571617/5000000000) (-278736023/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (153319119/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2321472057/10000000000) := imul_nn (153319119/1000000000) (2321472057/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5865966261/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11190173109/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-6617284959/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-315830987/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp132 rp133 h1 h2
  have hx9r : (286887767919657695133/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (144047846065643660049/2944000000000000000) := imul_nn (286887767919657695133/5888000000000000000) (144047846065643660049/2944000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2485895/524288) (2593657/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (9921/2048) (53881/524288) (by norm_num) hx9
  have hc9r : (144477509/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (466690947/2000000000) := cos_encl2 _ (9921/2048) (isub (144477509/5000000000) (466690947/2000000000) (imul_nn (1307733591/10000000000) (657338081/5000000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-1018778573/10000000000) (1018778573/10000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-10048313733/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-243143643/250000000) := sin_encl2 _ (9921/2048) (iadd (-10048313733/10000000000) (-243143643/250000000) (imul_py (-4956602329/5000000000) (-1972170959/2000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-5404363/400000000) (5404363/400000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (144477509/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (466690947/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-10048313733/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-243143643/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (13902343/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (295507229/5000000000) := imul_nn (13902343/2500000000) (295507229/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-509004833/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1871719057/10000000000) := imul_px (-509004833/2000000000) (-1871719057/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5921575633/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11781187567/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2290577281/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-627008601/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp134 rp135 h1 h2
  have hx10r : (120257802427279053903/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3281634263296850877/64000000000000000) := imul_nn (120257802427279053903/2355200000000000000) (3281634263296850877/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (833223/1048576) (1059129/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (231/256) (112953/1048576) (by norm_num) hx10
  have hc10r : (5316395461/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3521546573/5000000000) := cos_encl2 _ (231/256) (isub (5316395461/10000000000) (3521546573/5000000000) (imul_nn (1540441301/2500000000) (6197723403/10000000000) pt115.1 hd10.1 (by norm_num)) (imul_px (-845369743/10000000000) (845369743/10000000000) pt115.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (891832961/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257718821/5000000000) := sin_encl2 _ (231/256) (iadd (891832961/1250000000) (4257718821/5000000000) (imul_nn (3901142389/5000000000) (980977069/1250000000) pt115.2 hd10.1 (by norm_num)) (imul_px (-66762109/1000000000) (66762109/1000000000) pt115.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (5316395461/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3521546573/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (891832961/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4257718821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (472701389/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1670181477/10000000000) := imul_nn (472701389/5000000000) (1670181477/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (317185343/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (504832391/2500000000) := imul_nn (317185343/2500000000) (504832391/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (6866978411/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3362842261/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-986695969/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1115713441/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp136 rp137 h1 h2
  have hx11r : (626177978904867123741/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (157203616189446883017/2944000000000000000) := imul_nn (626177978904867123741/11776000000000000000) (157203616189446883017/2944000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (762451/262144) (821165/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3093/1024) (29357/262144) (by norm_num) hx11
  have hc11r : (-2012410259/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4864632427/5000000000) := cos_encl2 _ (3093/1024) (isub (-2012410259/2000000000) (-4864632427/5000000000) (imul_py (-992678183/1000000000) (-9864534319/10000000000) pt116.1 hd11.1 (by norm_num)) (imul_px (-27053893/2000000000) (27053893/2000000000) pt116.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (22159091/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1159786439/5000000000) := sin_encl2 _ (3093/1024) (iadd (22159091/2500000000) (1159786439/5000000000) (imul_nn (1200317479/10000000000) (1207891763/10000000000) pt116.2 hd11.1 (by norm_num)) (imul_nx (-222336223/2000000000) (222336223/2000000000) pt116.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2012410259/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4864632427/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (22159091/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1159786439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-562025981/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-805387999/5000000000) := imul_px (-562025981/2500000000) (-805387999/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (7337313/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (129562073/2500000000) := imul_nn (7337313/5000000000) (129562073/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (4618874487/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5920296523/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-3939446563/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-597465149/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp138 rp139 h1 h2
  have hx12r : (1297799650704238754199/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (162907995053510036187/2944000000000000000) := imul_nn (1297799650704238754199/23552000000000000000) (162907995053510036187/2944000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (5073093/1048576) (5316411/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5073/1024) (121659/1048576) (by norm_num) hx12
  have hc12r : (312761171/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3520159843/10000000000) := cos_encl2 _ (5073/1024) (isub (312761171/2500000000) (3520159843/10000000000) (imul_nn (594386699/2500000000) (2393657731/10000000000) pt117.1 hd12.1 (by norm_num)) (imul_nx (-35203191/312500000) (35203191/312500000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4993507079/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1873245007/2000000000) := sin_encl2 _ (5073/1024) (iadd (-4993507079/5000000000) (-1873245007/2000000000) (imul_py (-4854647327/5000000000) (-9643944539/10000000000) pt117.2 hd12.1 (by norm_num)) (imul_px (-17357469/625000000) (17357469/625000000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (312761171/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (3520159843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4993507079/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1873245007/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (38807567/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (744859549/10000000000) := imul_nn (38807567/2000000000) (744859549/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1056617197/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1452707531/10000000000) := imul_px (-1056617197/5000000000) (-1452707531/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (2406456161/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2517090519/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-62450797/62500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-51254317/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1179886181/2500000000) (-15040351/125000000) hM hS12 (by norm_num)
  have e2 := imul_px (-111255755449/5000000000) (-45463223339/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (116422701/500000000) (2234578647/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-112451300801/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-37728136831/10000000000) := iadd (-112451300801/5000000000) (-37728136831/10000000000) (iadd (-113615527811/5000000000) (-46666451419/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (106727842949/10000000000) (56052288497/2000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (51254317/1000000000) (187352391/500000000) hM hI12 (by norm_num)
  have f3 := icmul (-3169851591/1250000000) (-4358122593/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (120413285501/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (305107712043/10000000000) := isub (120413285501/10000000000) (305107712043/10000000000) (isub (102980795129/10000000000) (55949779863/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-279322331/10000000000) (-24254729/5000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-941178897/200000000) (-16107122969/5000000000) hT hi12 (by norm_num)
  have hY := iadd (-47338267181/10000000000) (-8065688849/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4302849957/10000000000) (103669003/62500000) hT hr12 (by norm_num)
  have v2 := imul_nx (181588441/5000000000) (396231449/5000000000) hM hi12 (by norm_num)
  have hYI := isub (3510387059/10000000000) (8111931799/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2480877254609/5000000000) (-1229752024491/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (11087657099/2000000000) (111343410327/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-369581022599/10000000000) (-95447368167/10000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-941178897/400000000) (-2013390371/2500000000) hwi hi12 (by norm_num)
  have hZ := iadd (-24569405939/625000000) (-103500929651/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1075712489/10000000000) (8293520241/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (44661750681/625000000) (1048535028347/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-523729657929/5000000000) (-141258898131/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-105750578949/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-2955551939/2000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4201093227/400000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (298447695663/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2955551939/2000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (2955551939/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (4201093227/400000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (5/8) (3/4) (65559/2944) (3550029/16777216) (2955551939/2000000000) (4201093227/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

end RB2_H2_c12
end EM

#print axioms EM.RB2_H2_c12.tile0
#print axioms EM.RB2_H2_c12.tile1
#print axioms EM.RB2_H2_c12.tile2
#print axioms EM.RB2_H2_c12.tile3
#print axioms EM.RB2_H2_c12.tile4
#print axioms EM.RB2_H2_c12.tile5
#print axioms EM.RB2_H2_c12.tile6
#print axioms EM.RB2_H2_c12.tile7
