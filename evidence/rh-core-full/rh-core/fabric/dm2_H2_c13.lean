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
namespace RB2_H2_c13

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

theorem pt0 : ((-8780545959/10000000000) ≤ Real.cos (1353/512) ∧ Real.cos (1353/512) ≤ (-4390272979/5000000000)) ∧ ((2392802367/5000000000) ≤ Real.sin (1353/512) ∧ Real.sin (1353/512) ≤ (957120947/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1292773693/2500000000) ≤ Real.cos (2691/512) ∧ Real.cos (2691/512) ≤ (5171094773/10000000000)) ∧ ((-8559192653/10000000000) ≤ Real.sin (2691/512) ∧ Real.sin (2691/512) ≤ (-2139798163/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 7 8 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 6 8 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1083919493/2000000000) ≤ Real.cos (1353/256) ∧ Real.cos (1353/256) ≤ (2709798733/5000000000)) ∧ ((-4202022231/5000000000) ≤ Real.sin (1353/256) ∧ Real.sin (1353/256) ≤ (-8404044461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 7 8 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 6 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-7273412347/10000000000) ≤ Real.cos (7983/2048) ∧ Real.cos (7983/2048) ≤ (-3636706173/5000000000)) ∧ ((-428922491/625000000) ≤ Real.sin (7983/2048) ∧ Real.sin (7983/2048) ≤ (-1372551971/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 7 8 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 6 8 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-22455609/500000000) ≤ Real.cos (3309/2048) ∧ Real.cos (3309/2048) ≤ (-449112179/10000000000)) ∧ ((9989909821/10000000000) ≤ Real.sin (3309/2048) ∧ Real.sin (3309/2048) ≤ (4994954911/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 7 8 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 6 8 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((1408943733/5000000000) ≤ Real.cos (2559/512) ∧ Real.cos (2559/512) ≤ (2817887467/10000000000)) ∧ ((-9594764731/10000000000) ≤ Real.sin (2559/512) ∧ Real.sin (2559/512) ≤ (-959476473/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 7 8 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 6 8 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-736681273/10000000000) ≤ Real.cos (421/256) ∧ Real.cos (421/256) ≤ (-92085159/1250000000)) ∧ ((9972828119/10000000000) ≤ Real.sin (421/256) ∧ Real.sin (421/256) ≤ (249320703/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 7 8 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 6 8 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-4647790677/10000000000) ≤ Real.cos (8661/2048) ∧ Real.cos (8661/2048) ≤ (-1161947669/2500000000)) ∧ ((-1106783359/1250000000) ≤ Real.sin (8661/2048) ∧ Real.sin (8661/2048) ≤ (-8854266871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 7 8 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 6 8 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((2417375073/2500000000) ≤ Real.cos (33/128) ∧ Real.cos (33/128) ≤ (9669500293/10000000000)) ∧ ((637414901/2500000000) ≤ Real.sin (33/128) ∧ Real.sin (33/128) ≤ (509931921/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (7/8) 7 8 (2237275/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 6 8 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4536301243/5000000000) ≤ Real.cos (5545/2048) ∧ Real.cos (5545/2048) ≤ (-1814520497/2000000000)) ∧ ((1051424157/2500000000) ≤ Real.sin (5545/2048) ∧ Real.sin (5545/2048) ≤ (4205696629/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((6023946061/10000000000) ≤ Real.cos (10975/2048) ∧ Real.cos (10975/2048) ≤ (3011973031/5000000000)) ∧ ((-7981984331/10000000000) ≤ Real.sin (10975/2048) ∧ Real.sin (10975/2048) ≤ (-798198433/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((6458696171/10000000000) ≤ Real.cos (11089/2048) ∧ Real.cos (11089/2048) ≤ (1614674043/2500000000)) ∧ ((-7634477309/10000000000) ≤ Real.sin (11089/2048) ∧ Real.sin (11089/2048) ≤ (-1908619327/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((-1540776509/2500000000) ≤ Real.cos (8291/2048) ∧ Real.cos (8291/2048) ≤ (-1232621207/2000000000)) ∧ ((-7875031683/10000000000) ≤ Real.sin (8291/2048) ∧ Real.sin (8291/2048) ≤ (-3937515841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((-52583971/250000000) ≤ Real.cos (3651/2048) ∧ Real.cos (3651/2048) ≤ (-2103358839/10000000000)) ∧ ((9776291811/10000000000) ≤ Real.sin (3651/2048) ∧ Real.sin (3651/2048) ≤ (2444072953/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((2252380407/5000000000) ≤ Real.cos (663/128) ∧ Real.cos (663/128) ≤ (900952163/2000000000)) ∧ ((-1115985621/1250000000) ≤ Real.sin (663/128) ∧ Real.sin (663/128) ≤ (-8927884967/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-2648716933/10000000000) ≤ Real.cos (1883/1024) ∧ Real.cos (1883/1024) ≤ (-662179233/2500000000)) ∧ ((9642836647/10000000000) ≤ Real.sin (1883/1024) ∧ Real.sin (1883/1024) ≤ (1205354581/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((-85852543/312500000) ≤ Real.cos (9081/2048) ∧ Real.cos (9081/2048) ≤ (-21978251/80000000)) ∧ ((-9615219449/10000000000) ≤ Real.sin (9081/2048) ∧ Real.sin (9081/2048) ≤ (-1201902431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((-4465091863/5000000000) ≤ Real.cos (2739/1024) ∧ Real.cos (2739/1024) ≤ (-357207349/400000000)) ∧ ((281262629/625000000) ≤ Real.sin (2739/1024) ∧ Real.sin (2739/1024) ≤ (900040413/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp36 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt38 : ((1120586711/2000000000) ≤ Real.cos (10869/2048) ∧ Real.cos (10869/2048) ≤ (1400733389/2500000000)) ∧ ((-8282942447/10000000000) ≤ Real.sin (10869/2048) ∧ Real.sin (10869/2048) ≤ (-4141471223/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp39 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt41 : ((5953560139/10000000000) ≤ Real.cos (10957/2048) ∧ Real.cos (10957/2048) ≤ (297678007/500000000)) ∧ ((-1606924039/2000000000) ≤ Real.sin (10957/2048) ∧ Real.sin (10957/2048) ≤ (-4017310097/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp42 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt44 : ((-6737297687/10000000000) ≤ Real.cos (8137/2048) ∧ Real.cos (8137/2048) ≤ (-3368648843/5000000000)) ∧ ((-1847444517/2500000000) ≤ Real.sin (8137/2048) ∧ Real.sin (8137/2048) ≤ (-7389778067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt47 : ((-128069717/1000000000) ≤ Real.cos (435/256) ∧ Real.cos (435/256) ≤ (-1280697169/10000000000)) ∧ ((396706067/400000000) ≤ Real.sin (435/256) ∧ Real.sin (435/256) ≤ (2479412919/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp48 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((1838238057/5000000000) ≤ Real.cos (5211/1024) ∧ Real.cos (5211/1024) ≤ (735295223/2000000000)) ∧ ((-9299651789/10000000000) ≤ Real.sin (5211/1024) ∧ Real.sin (5211/1024) ≤ (-2324912947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 8 8 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((7:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3056747/16777216) :=
  rpow_hi 7 (by norm_num) (7/8) 7 8 (3056747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((-850360783/5000000000) ≤ Real.cos (3567/2048) ∧ Real.cos (3567/2048) ≤ (-340144313/2000000000)) ∧ ((4927158059/5000000000) ≤ Real.sin (3567/2048) ∧ Real.sin (3567/2048) ≤ (9854316119/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 8 (by norm_num) (1) 8 8 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((8:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 8 (by norm_num) (7/8) 7 8 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-4718103589/5000000000) ≤ Real.cos (5743/2048) ∧ Real.cos (5743/2048) ≤ (-9436207177/10000000000)) ∧ ((662057221/2000000000) ≤ Real.sin (5743/2048) ∧ Real.sin (5743/2048) ≤ (1655143053/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((896961851/1250000000) ≤ Real.cos (5645/1024) ∧ Real.cos (5645/1024) ≤ (7175694809/10000000000)) ∧ ((-278594771/400000000) ≤ Real.sin (5645/1024) ∧ Real.sin (5645/1024) ≤ (-3482434637/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((1952862673/2500000000) ≤ Real.cos (11487/2048) ∧ Real.cos (11487/2048) ≤ (7811450693/10000000000)) ∧ ((-3121747831/5000000000) ≤ Real.sin (11487/2048) ∧ Real.sin (11487/2048) ≤ (-6243495661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-849097079/2000000000) ≤ Real.cos (8753/2048) ∧ Real.cos (8753/2048) ≤ (-2122742697/5000000000)) ∧ ((-9054051787/10000000000) ≤ Real.sin (8753/2048) ∧ Real.sin (8753/2048) ≤ (-4527025893/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-4465403861/10000000000) ≤ Real.cos (4165/2048) ∧ Real.cos (4165/2048) ≤ (-223270193/500000000)) ∧ ((8947634791/10000000000) ≤ Real.sin (4165/2048) ∧ Real.sin (4165/2048) ≤ (1118454349/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((6741102587/10000000000) ≤ Real.cos (5583/1024) ∧ Real.cos (5583/1024) ≤ (1685275647/2500000000)) ∧ ((-3693153663/5000000000) ≤ Real.sin (5583/1024) ∧ Real.sin (5583/1024) ≤ (-295452293/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-165753749/312500000) ≤ Real.cos (2181/1024) ∧ Real.cos (2181/1024) ≤ (-5304119967/10000000000)) ∧ ((2119350009/2500000000) ≤ Real.sin (2181/1024) ∧ Real.sin (2181/1024) ≤ (8477400037/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((146530209/5000000000) ≤ Real.cos (9711/2048) ∧ Real.cos (9711/2048) ≤ (293060419/10000000000)) ∧ ((-4997852429/5000000000) ≤ Real.sin (9711/2048) ∧ Real.sin (9711/2048) ≤ (-9995704857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((218856417/312500000) ≤ Real.cos (407/512) ∧ Real.cos (407/512) ≤ (1400681069/2000000000)) ∧ ((713808893/1000000000) ≤ Real.sin (407/512) ∧ Real.sin (407/512) ≤ (7138088931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-973000879/1000000000) ≤ Real.cos (5957/2048) ∧ Real.cos (5957/2048) ≤ (-9730008789/10000000000)) ∧ ((2308014071/10000000000) ≤ Real.sin (5957/2048) ∧ Real.sin (5957/2048) ≤ (288501759/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (2058263/16777216) ≤ (((11:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (7/8) 7 8 (2058263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((11:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (2777639/16777216) :=
  rpow_hi 11 (by norm_num) (3/4) 6 8 (2777639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-9712843563/10000000000) ≤ Real.cos (2971/1024) ∧ Real.cos (2971/1024) ≤ (-4856421781/5000000000)) ∧ ((2379216241/10000000000) ≤ Real.sin (2971/1024) ∧ Real.sin (2971/1024) ≤ (1189608121/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((4079010971/5000000000) ≤ Real.cos (11605/2048) ∧ Real.cos (11605/2048) ≤ (8158021943/10000000000)) ∧ ((-2891655149/5000000000) ≤ Real.sin (11605/2048) ∧ Real.sin (11605/2048) ≤ (-5783310297/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((1773573203/2000000000) ≤ Real.cos (2971/512) ∧ Real.cos (2971/512) ≤ (277120813/312500000)) ∧ ((-577723879/1250000000) ≤ Real.sin (2971/512) ∧ Real.sin (2971/512) ≤ (-4621791031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-52818271/250000000) ≤ Real.cos (9215/2048) ∧ Real.cos (9215/2048) ≤ (-2112730839/10000000000)) ∧ ((-610891921/625000000) ≤ Real.sin (9215/2048) ∧ Real.sin (9215/2048) ≤ (-1954854147/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-81845623/125000000) ≤ Real.cos (4679/2048) ∧ Real.cos (4679/2048) ≤ (-6547649839/10000000000)) ∧ ((1511665063/2000000000) ≤ Real.sin (4679/2048) ∧ Real.sin (4679/2048) ≤ (1889581329/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((1060013371/1250000000) ≤ Real.cos (2931/512) ∧ Real.cos (2931/512) ≤ (8480106969/10000000000)) ∧ ((-529979111/1000000000) ≤ Real.sin (2931/512) ∧ Real.sin (2931/512) ≤ (-5299791109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-751669923/1000000000) ≤ Real.cos (4959/2048) ∧ Real.cos (4959/2048) ≤ (-7516699229/10000000000)) ∧ ((6595394809/10000000000) ≤ Real.sin (4959/2048) ∧ Real.sin (4959/2048) ≤ (659539481/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((331049627/1000000000) ≤ Real.cos (5171/1024) ∧ Real.cos (5171/1024) ≤ (3310496271/10000000000)) ∧ ((-1179516681/1250000000) ≤ Real.sin (5171/1024) ∧ Real.sin (5171/1024) ≤ (-9436133447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((4377732979/10000000000) ≤ Real.cos (2289/2048) ∧ Real.cos (2289/2048) ≤ (218886649/500000000)) ∧ ((4495426953/5000000000) ≤ Real.sin (2289/2048) ∧ Real.sin (2289/2048) ≤ (8990853907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 9 16 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 8 16 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-9946964599/10000000000) ≤ Real.cos (6645/2048) ∧ Real.cos (6645/2048) ≤ (-4973482299/5000000000)) ∧ ((-1028540359/10000000000) ≤ Real.sin (6645/2048) ∧ Real.sin (6645/2048) ≤ (-514270179/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 9 16 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 8 16 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((570167603/1250000000) ≤ Real.cos (10621/2048) ∧ Real.cos (10621/2048) ≤ (182453633/400000000)) ∧ ((-8899110623/10000000000) ≤ Real.sin (10621/2048) ∧ Real.sin (10621/2048) ≤ (-4449555311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 9 16 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 8 16 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((7719045171/10000000000) ≤ Real.cos (1411/2048) ∧ Real.cos (1411/2048) ≤ (1929761293/2500000000)) ∧ ((6357384811/10000000000) ≤ Real.sin (1411/2048) ∧ Real.sin (1411/2048) ≤ (1589346203/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 9 16 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 8 16 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((-348776633/500000000) ≤ Real.cos (2399/1024) ∧ Real.cos (2399/1024) ≤ (-6975532659/10000000000)) ∧ ((7165329309/10000000000) ≤ Real.sin (2399/1024) ∧ Real.sin (2399/1024) ≤ (716532931/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 9 16 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 8 16 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-7379750757/10000000000) ≤ Real.cos (7951/2048) ∧ Real.cos (7951/2048) ≤ (-1844937689/2500000000)) ∧ ((-6748279691/10000000000) ≤ Real.sin (7951/2048) ∧ Real.sin (7951/2048) ≤ (-674827969/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 9 16 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 8 16 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((5731665327/10000000000) ≤ Real.cos (10901/2048) ∧ Real.cos (10901/2048) ≤ (358229083/625000000)) ∧ ((-2048597273/2500000000) ≤ Real.sin (10901/2048) ∧ Real.sin (10901/2048) ≤ (-8194389091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 9 16 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 8 16 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((4619629069/5000000000) ≤ Real.cos (201/512) ∧ Real.cos (201/512) ≤ (9239258139/10000000000)) ∧ ((3825716801/10000000000) ≤ Real.sin (201/512) ∧ Real.sin (201/512) ≤ (1912858401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 9 16 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 8 16 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 10 16 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 9 16 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((-9846770421/10000000000) ≤ Real.cos (6075/2048) ∧ Real.cos (6075/2048) ≤ (-492338521/500000000)) ∧ ((871939259/5000000000) ≤ Real.sin (6075/2048) ∧ Real.sin (6075/2048) ≤ (1743878519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((8707148303/10000000000) ≤ Real.cos (11815/2048) ∧ Real.cos (11815/2048) ≤ (544196769/625000000)) ∧ ((-2458941257/5000000000) ≤ Real.sin (11815/2048) ∧ Real.sin (11815/2048) ≤ (-4917882513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((9390099511/10000000000) ≤ Real.cos (12149/2048) ∧ Real.cos (12149/2048) ≤ (1173762439/1250000000)) ∧ ((-1719449851/5000000000) ≤ Real.sin (12149/2048) ∧ Real.sin (12149/2048) ≤ (-3438899701/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-314666507/5000000000) ≤ Real.cos (4761/1024) ∧ Real.cos (4761/1024) ≤ (-629333013/10000000000)) ∧ ((-1247522169/1250000000) ≤ Real.sin (4761/1024) ∧ Real.sin (4761/1024) ≤ (-9980177351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-771599673/1000000000) ≤ Real.cos (2511/1024) ∧ Real.cos (2511/1024) ≤ (-7715996729/10000000000)) ∧ ((3180542189/5000000000) ≤ Real.sin (2511/1024) ∧ Real.sin (2511/1024) ≤ (6361084379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((9297970299/10000000000) ≤ Real.cos (189/32) ∧ Real.cos (189/32) ≤ (92979703/100000000)) ∧ ((-1840363301/5000000000) ≤ Real.sin (189/32) ∧ Real.sin (189/32) ≤ (-3680726601/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-540401473/625000000) ≤ Real.cos (1339/512) ∧ Real.cos (1339/512) ≤ (-8646423567/10000000000)) ∧ ((5023878929/10000000000) ≤ Real.sin (1339/512) ∧ Real.sin (1339/512) ≤ (502387893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((5162733721/10000000000) ≤ Real.cos (5381/1024) ∧ Real.cos (5381/1024) ≤ (2581366861/5000000000)) ∧ ((-2141059617/2500000000) ≤ Real.sin (5381/1024) ∧ Real.sin (5381/1024) ≤ (-8564238467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((590071151/2500000000) ≤ Real.cos (2729/2048) ∧ Real.cos (2729/2048) ≤ (472056921/2000000000)) ∧ ((9717461427/10000000000) ≤ Real.sin (2729/2048) ∧ Real.sin (2729/2048) ≤ (2429365357/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-2367791149/2500000000) ≤ Real.cos (7103/2048) ∧ Real.cos (7103/2048) ≤ (-1894232919/2000000000)) ∧ ((-401112539/1250000000) ≤ Real.sin (7103/2048) ∧ Real.sin (7103/2048) ≤ (-3208900311/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((3242376399/5000000000) ≤ Real.cos (1387/256) ∧ Real.cos (1387/256) ≤ (6484752799/10000000000)) ∧ ((-1522471427/2000000000) ≤ Real.sin (1387/256) ∧ Real.sin (1387/256) ≤ (-3806178567/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (128919/5888) ≤ t) (h4 : t ≤ (517875/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (128919/5888) ≤ t ∧ t ≤ (517875/23552) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (44679920685243762933/2944000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1435854384531767631/94208000000000000) := imul_nn (44679920685243762933/2944000000000000000) (1435854384531767631/94208000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (684249/262144) (701223/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1353/512) (8487/262144) (by norm_num) hx2
  have hc2r : (-8935481519/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8621008679/10000000000) := cos_encl2 _ (1353/512) (isub (-8935481519/10000000000) (-8621008679/10000000000) (imul_py (-8780545959/10000000000) (-8775944239/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-3873389/250000000) (3873389/250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (899764713/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2534938929/5000000000) := sin_encl2 _ (1353/512) (iadd (899764713/2000000000) (2534938929/5000000000) (imul_nn (298943543/625000000) (957120947/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-284273123/10000000000) (284273123/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8935481519/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8621008679/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (899764713/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2534938929/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-83016727/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1175159207/2500000000) := imul_px (-83016727/156250000) (-1175159207/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2453000167/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3014568221/10000000000) := imul_nn (2453000167/10000000000) (3014568221/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (73233273/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1324840793/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2453000167/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3014568221/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (70815998821341960291/2944000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4551550711955662857/188416000000000000) := imul_nn (70815998821341960291/2944000000000000000) (4551550711955662857/188416000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2728577/524288) (2782591/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2691/512) (27007/524288) (by norm_num) hx3
  have hc3r : (4723335003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (561199389/1000000000) := cos_encl2 _ (2691/512) (isub (4723335003/10000000000) (561199389/1000000000) (imul_nn (129105853/250000000) (5171094773/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-440899117/10000000000) (440899117/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-882556487/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8281464689/10000000000) := sin_encl2 _ (2691/512) (iadd (-882556487/1000000000) (-8281464689/10000000000) (imul_py (-8559192653/10000000000) (-4273918453/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-266372217/10000000000) (266372217/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4723335003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (561199389/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-882556487/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8281464689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (451551713/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1230967/5000000) := imul_nn (451551713/2500000000) (1230967/5000000) hp3 hc3 (by norm_num)
  have hi3 : (-483962533/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3166838317/10000000000) := imul_px (-483962533/1250000000) (-3166838317/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1623284081/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1940324293/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1418700097/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-9516881/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (89359841370547473201/2944000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (287170876906169577/9420800000000000) := imul_nn (89359841370547473201/2944000000000000000) (287170876906169577/9420800000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (684249/131072) (701223/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (1353/256) (8487/131072) (by norm_num) hx4
  have hc4r : (2432034353/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1490941247/2500000000) := cos_encl2 _ (1353/256) (isub (2432034353/5000000000) (1490941247/2500000000) (imul_nn (1352059057/2500000000) (2709798733/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-272083761/5000000000) (272083761/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-8754967037/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8035504279/10000000000) := sin_encl2 _ (1353/256) (iadd (-8754967037/10000000000) (-8035504279/10000000000) (imul_py (-4202022231/5000000000) (-4193213427/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-14036903/400000000) (14036903/400000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2432034353/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1490941247/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-8754967037/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8035504279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (361523913/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (421702037/2000000000) := imul_nn (361523913/2500000000) (421702037/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3095349533/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2388968681/10000000000) := imul_px (-3095349533/10000000000) (-2388968681/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (992403997/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9869807357/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-451404963/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2541238777/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (207487126232971456473/5888000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (666790127121816357/18841600000000000) := imul_nn (207487126232971456473/5888000000000000000) (666790127121816357/18841600000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4008251/1048576) (4166341/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7983/2048) (79045/1048576) (by norm_num) hx5
  have hc5r : (-7790749053/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6735409603/10000000000) := cos_encl2 _ (7983/2048) (isub (-7790749053/10000000000) (-6735409603/10000000000) (imul_py (-7273412347/10000000000) (-7252746309/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-258668353/5000000000) (258668353/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1482210571/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6294967611/10000000000) := sin_encl2 _ (7983/2048) (iadd (-1482210571/2000000000) (-6294967611/10000000000) (imul_py (-428922491/625000000) (-684326061/1000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-548292999/10000000000) (548292999/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-7790749053/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6735409603/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1482210571/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6294967611/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-582494599/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1647270809/10000000000) := imul_px (-582494599/2500000000) (-1647270809/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2216422699/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-307910491/2000000000) := imul_px (-2216422699/10000000000) (-307910491/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (280462679/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2055634137/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6730472329/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-63762363/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (230991839013291212199/5888000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1484651896203103827/37683200000000000) := imul_nn (230991839013291212199/5888000000000000000) (1484651896203103827/37683200000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1606245/1048576) (1782171/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3309/2048) (87963/1048576) (by norm_num) hx6
  have hc6r : (-643573137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (390502163/10000000000) := cos_encl2 _ (3309/2048) (isub (-643573137/5000000000) (390502163/10000000000) (imul_py (-22455609/500000000) (-447531931/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-419017047/5000000000) (419017047/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9917084149/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10027584969/10000000000) := sin_encl2 _ (3309/2048) (iadd (9917084149/10000000000) (10027584969/10000000000) (imul_nn (77771557/78125000) (4994954911/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-37675147/10000000000) (37675147/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-643573137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (390502163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9917084149/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (10027584969/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-20984311/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (5093077/500000000) := imul_px (-20984311/625000000) (5093077/500000000) hp6 hc6 (by norm_num)
  have hi6 : (1033882759/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1307835579/5000000000) := imul_nn (1033882759/5000000000) (1307835579/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1318376151/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1040549761/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4662706811/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-732560037/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (250864790505941486301/5888000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2015476436884963293/47104000000000000) := imul_nn (250864790505941486301/5888000000000000000) (2015476436884963293/47104000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2572679/524288) (2668153/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2559/512) (47737/524288) (by norm_num) hx7
  have hc7r : (386518599/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3691501367/10000000000) := cos_encl2 _ (2559/512) (isub (386518599/2000000000) (3691501367/10000000000) (imul_nn (561241379/2000000000) (2817887467/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-8736139/100000000) (8736139/100000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-985133649/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9298421217/10000000000) := sin_encl2 _ (2559/512) (iadd (-985133649/1000000000) (-9298421217/10000000000) (imul_py (-9594764731/10000000000) (-597187061/625000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-256571759/10000000000) (256571759/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (386518599/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3691501367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-985133649/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9298421217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (176055377/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (428893821/5000000000) := imul_nn (176055377/5000000000) (428893821/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-71535551/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-423533837/2500000000) := imul_px (-71535551/312500000) (-423533837/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2812807679/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (918218573/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6951844443/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1579627711/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (268079524111702238019/5888000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (8615126307183251961/188416000000000000) := imul_nn (268079524111702238019/5888000000000000000) (8615126307183251961/188416000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (202819/131072) (228285/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (421/256) (12733/131072) (by norm_num) hx8
  have hc8r : (-341098493/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (58901503/2500000000) := cos_encl2 _ (421/256) (isub (-341098493/2000000000) (58901503/2500000000) (imul_py (-736681273/10000000000) (-36660259/500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-121101399/1250000000) (121101399/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (307943923/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5022196541/5000000000) := sin_encl2 _ (421/256) (iadd (307943923/312500000) (5022196541/5000000000) (imul_nn (4962885249/5000000000) (249320703/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-35782481/5000000000) (35782481/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-341098493/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (58901503/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (307943923/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (5022196541/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-35853591/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (49530103/10000000000) := imul_px (-35853591/1000000000) (49530103/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (798706937/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (527893803/2500000000) := imul_nn (798706937/5000000000) (527893803/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (658384931/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9231715833/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5354430569/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-104768021/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (70815998821371869499/1472000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (9103101423907650873/188416000000000000) := imul_nn (70815998821371869499/1472000000000000000) (9103101423907650873/188416000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1081709/262144) (1135507/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (8661/2048) (26899/262144) (by norm_num) hx9
  have hc9r : (-1389085163/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928693027/2500000000) := cos_encl2 _ (8661/2048) (isub (-1389085163/2500000000) (-928693027/2500000000) (imul_py (-4647790677/10000000000) (-4623322083/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-36341999/400000000) (36341999/400000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-58319899/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4165368023/5000000000) := sin_encl2 _ (8661/2048) (iadd (-58319899/62500000) (-4165368023/5000000000) (imul_py (-1106783359/1250000000) (-4403826507/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-59614621/1250000000) (59614621/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1389085163/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-928693027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-58319899/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4165368023/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1069319011/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-271606083/5000000000) := imul_px (-1069319011/10000000000) (-271606083/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1795788433/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1218205867/10000000000) := imul_px (-1795788433/10000000000) (-1218205867/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4197760437/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8688503667/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3575109501/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2265886077/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (29684696760357874809/588800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (207382826962565829/4096000000000000) := imul_nn (29684696760357874809/588800000000000000) (207382826962565829/4096000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (39347/262144) (95821/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (33/128) (28237/262144) (by norm_num) hx10
  have hc10r : (2334691559/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (397765537/400000000) := cos_encl2 _ (33/128) (isub (2334691559/2500000000) (397765537/400000000) (imul_nn (600837773/625000000) (9669500293/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-68659533/2500000000) (68659533/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (746656053/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (224450981/625000000) := sin_encl2 _ (33/128) (iadd (746656053/5000000000) (224450981/625000000) (imul_nn (2534868197/10000000000) (509931921/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-1041556091/10000000000) (1041556091/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2334691559/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (397765537/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (746656053/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (224450981/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1245342983/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1768346979/10000000000) := imul_nn (1245342983/10000000000) (1768346979/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1555751/78125000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (638618969/10000000000) := imul_nn (1555751/78125000) (638618969/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (272155171/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5228425323/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3475541437/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-406816777/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1307106331/5000000000) (-680387927/10000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-15284443119/1000000000) (-8907339007/2500000000) hT hI10 (by norm_num)
  have e3 := icmul (1245342983/1000000000) (1768346979/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-71502607011/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-3725254833/2000000000) := iadd (-71502607011/5000000000) (-3725254833/2000000000) (iadd (-38864660963/2500000000) (-7261948791/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (59588947843/5000000000) (229931280923/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (50852097/2500000000) (1737770719/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (1555751/7812500) (638618969/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (111053935277/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (45547302251/2000000000) := isub (111053935277/10000000000) (45547302251/2000000000) (isub (117440124967/10000000000) (45945574507/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-88417349/2000000000) (-4864621/312500000) hM hr10 (by norm_num)
  have u2 := imul_nn (218006373/500000000) (14042323309/10000000000) hT hi10 (by norm_num)
  have hY := iadd (783608143/2000000000) (13886655437/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (27267046879/10000000000) (38883436301/10000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-159654743/10000000000) (-1555751/625000000) hM hi10 (by norm_num)
  have hYI := isub (5458387779/2000000000) (9760772761/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1209290832243/2500000000) (-4794939971231/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (109476052989/10000000000) (82457169243/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-213844578993/2500000000) (-597134484707/10000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (218006373/1000000000) (5265871241/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-426599126121/5000000000) (-23464109689/400000000) g1 g2 (by norm_num)
  have g3 := imul_nn (13633523439/10000000000) (14581288613/5000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-77227606451/2500000000) (-47742288993/5000000000) hw hi10 (by norm_num)
  have hZI := isub (4364724057/400000000) (33807300303/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-157058527177/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-25473650707/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (46220853633/5000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (108453908417/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (25473650707/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (25473650707/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (46220853633/5000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (3/4) (7/8) (517875/23552) (745865/4194304) (25473650707/10000000000) (46220853633/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (517875/23552) ≤ t) (h4 : t ≤ (260037/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (517875/23552) ≤ t ∧ t ≤ (260037/11776) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1435854384527997501/94208000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (90121956695748795429/5888000000000000000) := imul_nn (1435854384527997501/94208000000000000) (90121956695748795429/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2804887/1048576) (2873193/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5545/2048) (34153/1048576) (by norm_num) hx2
  have hc2r : (-4604792777/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4465403519/5000000000) := cos_encl2 _ (5545/2048) (isub (-4604792777/5000000000) (-4465403519/5000000000) (imul_py (-4536301243/5000000000) (-4533895053/5000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-34245767/2500000000) (34245767/2500000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1953981763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (562649863/1250000000) := sin_encl2 _ (5545/2048) (iadd (1953981763/5000000000) (562649863/1250000000) (imul_nn (4203465801/10000000000) (4205696629/10000000000) pt27.2 hd2.1 (by norm_num)) (imul_nx (-11820091/400000000) (11820091/400000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4604792777/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4465403519/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1953981763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (562649863/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2738026903/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-608694441/1250000000) := imul_px (-2738026903/5000000000) (-608694441/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (532707887/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2676429601/10000000000) := imul_nn (532707887/2500000000) (2676429601/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2261973097/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (641305559/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (532707887/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2676429601/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (2275775355974059227/94208000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (285679843708620492963/11776000000000000000) := imul_nn (2275775355974059227/94208000000000000) (285679843708620492963/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5565175/1048576) (5673225/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (10975/2048) (54025/1048576) (by norm_num) hx3
  have hc3r : (5604700817/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3217597947/5000000000) := cos_encl2 _ (10975/2048) (isub (5604700817/10000000000) (3217597947/5000000000) (imul_nn (6015950649/10000000000) (3011973031/5000000000) pt28.1 hd3.1 (by norm_num)) (imul_nx (-51406229/1250000000) (51406229/1250000000) pt28.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-64783997/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1532204557/2000000000) := sin_encl2 _ (10975/2048) (iadd (-64783997/78125000) (-1532204557/2000000000) (imul_py (-7981984331/10000000000) (-797139007/1000000000) pt28.2 hd3.1 (by norm_num)) (imul_px (-62073457/2000000000) (62073457/2000000000) pt28.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (5604700817/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3217597947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-64783997/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1532204557/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1071620901/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (70576643/250000000) := imul_nn (1071620901/5000000000) (70576643/250000000) hp3 hc3 (by norm_num)
  have hi3 : (-3637784143/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2929580867/10000000000) := imul_px (-3637784143/10000000000) (-2929580867/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1666796999/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (497094387/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-301390519/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-126575633/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2871708769057921497/94208000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (18024391339138213443/588800000000000000) := imul_nn (2871708769057921497/94208000000000000) (18024391339138213443/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5609629/1048576) (5745507/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11089/2048) (67939/1048576) (by norm_num) hx4
  have hc4r : (1487622221/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6953346779/10000000000) := cos_encl2 _ (11089/2048) (isub (1487622221/2500000000) (6953346779/10000000000) (imul_nn (6445139491/10000000000) (1614674043/2500000000) pt29.1 hd4.1 (by norm_num)) (imul_nx (-494650607/10000000000) (494650607/10000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-8052947081/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3599991457/5000000000) := sin_encl2 _ (11089/2048) (iadd (-8052947081/10000000000) (-3599991457/5000000000) (imul_py (-7634477309/10000000000) (-3809226343/5000000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-104617443/2500000000) (104617443/2500000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1487622221/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6953346779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-8052947081/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3599991457/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1769090163/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (614595081/2500000000) := imul_nn (1769090163/10000000000) (614595081/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-2847147897/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-5351417/25000000) := imul_px (-2847147897/10000000000) (-5351417/25000000) hp4 hs4 (by norm_num)
  have hS4 : (8436278159/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2602972629/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1088525123/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1196859033/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (6667901271210610881/188416000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41851340643585749463/1177600000000000000) := imul_nn (6667901271210610881/188416000000000000) (41851340643585749463/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (2083037/524288) (2161955/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (8291/2048) (39459/524288) (by norm_num) hx5
  have hc5r : (-337789861/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2776479883/5000000000) := cos_encl2 _ (8291/2048) (isub (-337789861/500000000) (-2776479883/5000000000) (imul_py (-1540776509/2500000000) (-122913019/200000000) pt30.1 hd5.1 (by norm_num)) (imul_nx (-37043199/625000000) (37043199/625000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-41694399/50000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3694439991/5000000000) := sin_encl2 _ (8291/2048) (iadd (-41694399/50000000) (-3694439991/5000000000) (imul_py (-7875031683/10000000000) (-7852728099/10000000000) pt30.2 hd5.1 (by norm_num)) (imul_nx (-463848117/10000000000) (463848117/10000000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-337789861/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2776479883/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-41694399/50000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3694439991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1010227737/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2652501/19531250) := imul_px (-1010227737/5000000000) (-2652501/19531250) hp5 hc5 (by norm_num)
  have hi5 : (-1246953897/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1807089253/10000000000) := imul_px (-1246953897/5000000000) (-1807089253/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1283164537/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2263452501/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3424004143/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4200807319/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (7423259481007962303/188416000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (93184751419977434193/2355200000000000000) := imul_nn (7423259481007962303/188416000000000000) (93184751419977434193/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1781527/1048576) (1957097/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3651/2048) (87785/1048576) (by norm_num) hx6
  have hc6r : (-292181337/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-638766673/5000000000) := cos_encl2 _ (3651/2048) (isub (-292181337/1000000000) (-638766673/5000000000) (imul_py (-52583971/250000000) (-523996969/2500000000) pt31.1 hd6.1 (by norm_num)) (imul_px (-81845453/1000000000) (81845453/1000000000) pt31.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9565942373/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9952381439/10000000000) := sin_encl2 _ (3651/2048) (iadd (9565942373/10000000000) (9952381439/10000000000) (imul_nn (608877/625000) (2444072953/2500000000) pt31.2 hd6.1 (by norm_num)) (imul_nx (-176089627/10000000000) (176089627/10000000000) pt31.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-292181337/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-638766673/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9565942373/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9952381439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-381073957/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-266372591/10000000000) := imul_px (-381073957/5000000000) (-266372591/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (398910113/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (5192109/20000000) := imul_nn (398910113/2000000000) (5192109/20000000) hp6 hs6 (by norm_num)
  have hS6 : (5653674771/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8787437413/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4853457721/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1604752819/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (8061905747532292197/188416000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (126502159357532029887/2944000000000000000) := imul_nn (8061905747532292197/188416000000000000) (126502159357532029887/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5335869/1048576) (5526723/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (663/128) (95427/1048576) (by norm_num) hx7
  have hc7r : (1836806343/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2658627203/5000000000) := cos_encl2 _ (663/128) (isub (1836806343/5000000000) (2658627203/5000000000) (imul_nn (4486106277/10000000000) (900952163/2000000000) pt32.1 hd7.1 (by norm_num)) (imul_nx (-812493591/10000000000) (812493591/10000000000) pt32.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1167230811/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8480952437/10000000000) := sin_encl2 _ (663/128) (iadd (-1167230811/1250000000) (-8480952437/10000000000) (imul_py (-1115985621/1250000000) (-8890913957/10000000000) pt32.2 hd7.1 (by norm_num)) (imul_px (-5124519/125000000) (5124519/125000000) pt32.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1836806343/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2658627203/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1167230811/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8480952437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (334658807/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1235561/10000000) := imul_nn (334658807/5000000000) (1235561/10000000) hp7 hc7 (by norm_num)
  have hi7 : (-2169818869/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-386298947/2500000000) := imul_px (-2169818869/10000000000) (-386298947/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1264598477/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10022998413/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-702327659/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3149948607/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (8615126307175686843/188416000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (540731740174031206899/11776000000000000000) := imul_nn (8615126307175686843/188416000000000000) (540731740174031206899/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (228283/131072) (253765/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1883/1024) (12741/131072) (by norm_num) hx8
  have hc8r : (-3586059629/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-849430167/5000000000) := cos_encl2 _ (1883/1024) (isub (-3586059629/10000000000) (-849430167/5000000000) (imul_py (-2648716933/10000000000) (-263620303/1000000000) pt33.1 hd8.1 (by norm_num)) (imul_px (-117167837/1250000000) (117167837/1250000000) pt33.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (116747593/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9900308133/10000000000) := sin_encl2 _ (1883/1024) (iadd (116747593/125000000) (9900308133/10000000000) (imul_nn (383891157/400000000) (1205354581/1250000000) pt33.2 hd8.1 (by norm_num)) (imul_nx (-51494297/2000000000) (51494297/2000000000) pt33.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3586059629/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-849430167/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (116747593/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9900308133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-753876771/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-275393389/10000000000) := imul_px (-753876771/10000000000) (-275393389/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1514027481/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2081285059/10000000000) := imul_nn (1514027481/10000000000) (2081285059/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2784557807/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (304612657/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5509249109/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-267165887/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (2275775355975020403/47104000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (571359687417010333107/11776000000000000000) := imul_nn (2275775355975020403/47104000000000000) (571359687417010333107/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4541861/1048576) (4757083/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9081/2048) (107611/1048576) (by norm_num) hx9
  have hc9r : (-746810283/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1746044063/10000000000) := cos_encl2 _ (9081/2048) (isub (-746810283/2000000000) (-1746044063/10000000000) (imul_py (-85852543/312500000) (-1366407051/5000000000) pt34.1 hd9.1 (by norm_num)) (imul_nx (-986770039/10000000000) (986770039/10000000000) pt34.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9897161527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4641321657/5000000000) := sin_encl2 _ (9081/2048) (iadd (-9897161527/10000000000) (-4641321657/5000000000) (imul_py (-9615219449/10000000000) (-597786587/625000000) pt34.2 hd9.1 (by norm_num)) (imul_nx (-140971039/5000000000) (140971039/5000000000) pt34.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-746810283/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1746044063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9897161527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4641321657/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-718619037/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-7978891/312500000) := imul_px (-718619037/10000000000) (-7978891/312500000) hp9 hc9 (by norm_num)
  have hi9 : (-1904710967/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-678701767/5000000000) := imul_px (-1904710967/10000000000) (-678701767/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4850496577/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (148316883/156250000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1853490019/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1213033541/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-148316883/625000000) (-75789009/1250000000) hM hS9 (by norm_num)
  have e2 := imul_px (-163714668503/10000000000) (-53345766393/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-6467571333/10000000000) (-71810019/312500000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-43138827491/2500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-56249999073/10000000000) := iadd (-43138827491/2500000000) (-56249999073/10000000000) (iadd (-166087738631/10000000000) (-10790415693/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4266220983/400000000) (20960802883/1000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (60651677/2000000000) (1853490019/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-17142398703/10000000000) (-6108315903/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (58509333181/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (56611792287/2500000000) := isub (58509333181/5000000000) (56611792287/2500000000) (isub (26200508639/2500000000) (41860954089/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (7978891/2500000000) (4491369/250000000) hM hr9 (by norm_num)
  have u2 := imul_px (-42059725351/10000000000) (-5969474823/2000000000) hT hi9 (by norm_num)
  have hY := iadd (-42027809787/10000000000) (-5933543871/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-123972711/78125000) (-2807111533/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (169675441/10000000000) (238088871/5000000000) hM hi9 (by norm_num)
  have hYI := isub (-65378739/40000000) (-5783898507/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4878311037883/10000000000) (-4835913328971/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (109942892323/10000000000) (165614597487/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (123472721079/10000000000) (350564718023/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-31544794013/10000000000) (-14923687057/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (45963963533/5000000000) (167820515483/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-371918133/312500000) (-2807111533/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (328214292143/5000000000) (92917725343/1000000000) hw hi9 (by norm_num)
  have hZI := isub (-470539316843/5000000000) (-659235695819/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-78435132889/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-6425661371/2000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (55598462281/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (228515477303/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6425661371/2000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (6425661371/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (55598462281/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (3/4) (7/8) (260037/11776) (3228779/16777216) (6425661371/2000000000) (55598462281/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (128919/5888) ≤ t) (h4 : t ≤ (260037/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (128919/5888) ≤ t ∧ t ≤ (260037/11776) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2r : (44679920685243762933/2944000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (90121956695748795429/5888000000000000000) := imul_nn (44679920685243762933/2944000000000000000) (90121956695748795429/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1368359/524288) (1436377/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2739/1024) (34009/524288) (by norm_num) hx2
  have hc2r : (-4611049211/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4309740563/5000000000) := cos_encl2 _ (2739/1024) (isub (-4611049211/5000000000) (-4309740563/5000000000) (imul_py (-4465091863/5000000000) (-4455697911/5000000000) pt35.1 hd2.1 (by norm_num)) (imul_px (-36489337/1250000000) (36489337/1250000000) pt35.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3911459841/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5079476469/10000000000) := sin_encl2 _ (2739/1024) (iadd (3911459841/10000000000) (5079476469/10000000000) (imul_nn (898146849/2000000000) (900040413/2000000000) pt35.2 hd2.1 (by norm_num)) (imul_nx (-144818601/2500000000) (144818601/2500000000) pt35.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4611049211/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4309740563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3911459841/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5079476469/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-251419299/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-861947907/2000000000) := imul_px (-251419299/500000000) (-861947907/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (977864727/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2769604823/10000000000) := imul_nn (977864727/5000000000) (2769604823/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (248580701/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1138052093/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (977864727/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2769604823/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp39 rp40 h1 h2
  have hx3r : (70815998821341960291/2944000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (285679843708620492963/11776000000000000000) := imul_nn (70815998821341960291/2944000000000000000) (285679843708620492963/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1364279/262144) (1418185/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (10869/2048) (26953/262144) (by norm_num) hx3
  have hc3r : (18444087/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1290913057/2000000000) := cos_encl2 _ (10869/2048) (isub (18444087/39062500) (1290913057/2000000000) (imul_nn (5573318001/10000000000) (1400733389/2500000000) pt38.1 hd3.1 (by norm_num)) (imul_nx (-851631729/10000000000) (851631729/10000000000) pt38.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-8859022267/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-957885161/1250000000) := sin_encl2 _ (10869/2048) (iadd (-8859022267/10000000000) (-957885161/1250000000) (imul_py (-8282942447/10000000000) (-2059790277/2500000000) pt38.2 hd3.1 (by norm_num)) (imul_px (-28803991/500000000) (28803991/500000000) pt38.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (18444087/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1290913057/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-8859022267/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-957885161/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1573894767/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2468232537/10000000000) := imul_nn (1573894767/10000000000) (2468232537/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-338769941/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2554359363/10000000000) := imul_px (-338769941/1000000000) (-2554359363/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6545508787/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4079246501/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-357992489/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10762273/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp42 rp43 h1 h2
  have hx4r : (89359841370547473201/2944000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (18024391339138213443/588800000000000000) := imul_nn (89359841370547473201/2944000000000000000) (18024391339138213443/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1368513/262144) (1436479/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (10957/2048) (33983/262144) (by norm_num) hx4
  have hc4r : (4861967923/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3497563491/5000000000) := cos_encl2 _ (10957/2048) (isub (4861967923/10000000000) (3497563491/5000000000) (imul_nn (1180706953/2000000000) (297678007/500000000) pt41.1 hd4.1 (by norm_num)) (imul_nx (-520783421/5000000000) (520783421/5000000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4403204557/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-719531959/1000000000) := sin_encl2 _ (10957/2048) (iadd (-4403204557/5000000000) (-719531959/1000000000) (imul_py (-1606924039/2000000000) (-7967108509/10000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-771788919/10000000000) (771788919/10000000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4861967923/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3497563491/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4403204557/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-719531959/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1215491401/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2079664879/10000000000) := imul_nn (1215491401/10000000000) (2079664879/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1309081293/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1798829039/10000000000) := imul_px (-1309081293/5000000000) (-1798829039/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1940250047/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10238157881/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2025066271/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1583583579/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5r : (207487126232971456473/5888000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41851340643585749463/1177600000000000000) := imul_nn (207487126232971456473/5888000000000000000) (41851340643585749463/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (2004189/524288) (2161955/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (8137/2048) (78883/524288) (by norm_num) hx5
  have hc5r : (-7849144351/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-554919349/1000000000) := cos_encl2 _ (8137/2048) (isub (-7849144351/10000000000) (-554919349/1000000000) (imul_py (-6737297687/10000000000) (-3330520077/5000000000) pt44.1 hd5.1 (by norm_num)) (imul_nx (-138980833/1250000000) (138980833/1250000000) pt44.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4201727121/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6292459123/10000000000) := sin_encl2 _ (8137/2048) (iadd (-4201727121/5000000000) (-6292459123/10000000000) (imul_py (-1847444517/2500000000) (-7306135297/10000000000) pt44.2 hd5.1 (by norm_num)) (imul_nx (-506838087/5000000000) (506838087/5000000000) pt44.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-7849144351/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-554919349/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4201727121/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6292459123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1919657881/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-110983797/1000000000) := imul_px (-1919657881/10000000000) (-110983797/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-513806233/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1258490999/10000000000) := imul_px (-513806233/2500000000) (-1258490999/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (5841342307/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9128319911/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3052678737/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1421037289/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp48 rp49 h1 h2
  have hx6r : (230991839013291212199/5888000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (93184751419977434193/2355200000000000000) := imul_nn (230991839013291212199/5888000000000000000) (93184751419977434193/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1606245/1048576) (1957275/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (435/256) (175515/1048576) (by norm_num) hx6
  have hc6r : (-2940754843/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (397301441/10000000000) := cos_encl2 _ (435/256) (isub (-2940754843/10000000000) (397301441/10000000000) (imul_py (-128069717/1000000000) (-157844529/1250000000) pt47.1 hd6.1 (by norm_num)) (imul_px (-1660057673/10000000000) (1660057673/10000000000) pt47.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (11955437/12500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10132020081/10000000000) := sin_encl2 _ (435/256) (iadd (11955437/12500000) (10132020081/10000000000) (imul_nn (1955743601/2000000000) (2479412919/2500000000) pt47.2 hd6.1 (by norm_num)) (imul_nx (-42873681/2000000000) (42873681/2000000000) pt47.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2940754843/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (397301441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (11955437/12500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (10132020081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-306582059/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (20709903/2500000000) := imul_px (-306582059/5000000000) (20709903/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (797028373/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (13203649/62500000) := imul_nn (797028373/5000000000) (13203649/62500000) hp6 hs6 (by norm_num)
  have hS6 : (5228178189/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9211159523/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-563912591/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-364745369/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp51 rp52 h1 h2
  have hx7r : (250864790505941486301/5888000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (126502159357532029887/2944000000000000000) := imul_nn (250864790505941486301/5888000000000000000) (126502159357532029887/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2572679/524288) (2763385/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (5211/1024) (95353/524288) (by norm_num) hx7
  have hc7r : (962165751/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2683908469/5000000000) := cos_encl2 _ (5211/1024) (isub (962165751/5000000000) (2683908469/5000000000) (imul_nn (144626893/400000000) (735295223/2000000000) pt50.1 hd7.1 (by norm_num)) (imul_nx (-1691340823/10000000000) (1691340823/10000000000) pt50.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-99682977/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8477202603/10000000000) := sin_encl2 _ (5211/1024) (iadd (-99682977/100000000) (-8477202603/10000000000) (imul_py (-9299651789/10000000000) (-4572924257/5000000000) pt50.2 hd7.1 (by norm_num)) (imul_px (-668645911/10000000000) (668645911/10000000000) pt50.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (962165751/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2683908469/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-99682977/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8477202603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (137452127/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (122249561/1250000000) := imul_nn (137452127/5000000000) (122249561/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (-1816187149/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-60551393/500000000) := imul_px (-1816187149/10000000000) (-60551393/500000000) hp7 hs7 (by norm_num)
  have hS7 : (5503082443/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10189156011/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6327487877/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-970259299/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 8 (by norm_num) rp54 rp55 h1 h2
  have hx8r : (268079524111702238019/5888000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (540731740174031206899/11776000000000000000) := imul_nn (268079524111702238019/5888000000000000000) (540731740174031206899/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (202835/131072) (253741/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (3567/2048) (25453/131072) (by norm_num) hx8
  have hc8r : (-3614340861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (30620619/1250000000) := cos_encl2 _ (3567/2048) (isub (-3614340861/10000000000) (30620619/1250000000) (imul_py (-850360783/5000000000) (-1668654343/10000000000) pt53.1 hd8.1 (by norm_num)) (imul_px (-382723859/2000000000) (382723859/2000000000) pt53.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9338247529/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2036916181/2000000000) := sin_encl2 _ (3567/2048) (iadd (9338247529/10000000000) (2036916181/2000000000) (imul_nn (1933702463/2000000000) (9854316119/10000000000) pt53.2 hd8.1 (by norm_num)) (imul_nx (-165132393/5000000000) (165132393/5000000000) pt53.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3614340861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (30620619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9338247529/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2036916181/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-585903027/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2481879/625000000) := imul_px (-585903027/10000000000) (2481879/625000000) hp8 hc8 (by norm_num)
  have hi8 : (1167279827/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (825486169/5000000000) := imul_nn (1167279827/10000000000) (825486169/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (614647427/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (409154643/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-103204161/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-14477313/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-63930413/500000000) (0) hM hS8 (by norm_num)
  have e2 := imul_px (-5697371861/500000000) (-316983817/500000000) hT hI8 (by norm_num)
  have e3 := icmul (-585903027/1250000000) (2481879/78125000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-1873644839/156250000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (-1505498957/2500000000) := iadd (-1873644839/156250000) (-1505498957/2500000000) (iadd (-2880651137/250000000) (-316983817/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5383133943/500000000) (225873271701/10000000000) hT hS8 (by norm_num)
  have f2 := imul_nx (0) (645026007/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (1167279827/1250000000) (825486169/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (93809874149/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (43307006617/2000000000) := isub (93809874149/10000000000) (43307006617/2000000000) (isub (107017652853/10000000000) (225873271701/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-2481879/5000000000) (73237879/10000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (12778918819/5000000000) (36456682563/10000000000) hT hi8 (by norm_num)
  have hY := iadd (638821847/250000000) (18264960221/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6468939599/5000000000) (876875503/10000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-206371543/10000000000) (0) hM hi8 (by norm_num)
  have hYI := isub (-6468939599/5000000000) (541623523/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4877373537883/10000000000) (-4794002471231/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (164214079483/10000000000) (55204865829/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (-3873616307/2000000000) (142883395983/5000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (4792094557/2500000000) (36456682563/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (-199703307/10000000000) (322223474529/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6468939599/5000000000) (876875503/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-402620439657/5000000000) (-22383769501/400000000) hw hi8 (by norm_num)
  have hZI := isub (546656358327/10000000000) (806117754817/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-1727253877/125000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (-15441938241/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (98962587691/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (231401032631/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15441938241/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_neg (d := (15441938241/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (98962587691/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (7/8) (1) (260037/11776) (339959/2097152) (15441938241/10000000000) (98962587691/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (260037/11776) ≤ t) (h4 : t ≤ (65559/2944)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (260037/11776) ≤ t ∧ t ≤ (65559/2944) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (90121956695512161759/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (22721018005193858103/1472000000000000000) := imul_nn (90121956695512161759/5888000000000000000) (22721018005193858103/1472000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (718089/262144) (752119/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (5743/2048) (17015/262144) (by norm_num) hx2
  have hc2r : (-2412767041/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9201469159/10000000000) := cos_encl2 _ (5743/2048) (isub (-2412767041/2500000000) (-9201469159/10000000000) (imul_py (-4718103589/5000000000) (-1883266029/2000000000) pt56.1 hd2.1 (by norm_num)) (imul_px (-107430493/5000000000) (107430493/5000000000) pt56.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (672709127/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (245172669/625000000) := sin_encl2 _ (5743/2048) (iadd (672709127/2500000000) (245172669/625000000) (imul_nn (1651656553/5000000000) (1655143053/5000000000) pt56.2 hd2.1 (by norm_num)) (imul_nx (-306238299/5000000000) (306238299/5000000000) pt56.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412767041/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9201469159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (672709127/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (245172669/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5738561007/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5017135049/10000000000) := imul_px (-5738561007/10000000000) (-5017135049/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (733594273/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1166244643/5000000000) := imul_nn (733594273/5000000000) (1166244643/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (4261438993/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4982864951/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (733594273/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1166244643/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (142839921854073482793/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (72023923032850905441/2944000000000000000) := imul_nn (142839921854073482793/5888000000000000000) (72023923032850905441/2944000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1418183/262144) (1472057/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5645/1024) (26937/262144) (by norm_num) hx3
  have hc3r : (6422125499/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7891380401/10000000000) := cos_encl2 _ (5645/1024) (isub (6422125499/10000000000) (7891380401/10000000000) (imul_nn (7137811091/10000000000) (7175694809/10000000000) pt57.1 hd3.1 (by norm_num)) (imul_nx (-89460699/1250000000) (89460699/1250000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-7702218561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3095374657/5000000000) := sin_encl2 _ (5645/1024) (iadd (-7702218561/10000000000) (-3095374657/5000000000) (imul_py (-278594771/400000000) (-34640493/50000000) pt57.2 hd3.1 (by norm_num)) (imul_px (-368674643/5000000000) (368674643/5000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (6422125499/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7891380401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-7702218561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3095374657/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1227912807/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3461881481/10000000000) := imul_nn (1227912807/5000000000) (3461881481/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-337889779/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2367347187/10000000000) := imul_px (-337889779/1000000000) (-2367347187/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6717264607/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (131949163/156250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-477927311/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-34857901/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (180243913391145240723/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (4544203601035860801/147200000000000000) := imul_nn (180243913391145240723/5888000000000000000) (4544203601035860801/147200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5745497/1048576) (6017191/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11487/2048) (135847/1048576) (by norm_num) hx4
  have hc4r : (1387405543/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (34481277/40000000) := cos_encl2 _ (11487/2048) (isub (1387405543/2000000000) (34481277/40000000) (imul_nn (484118517/625000000) (7811450693/10000000000) pt58.1 hd4.1 (by norm_num)) (imul_nx (-808868557/10000000000) (808868557/10000000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-7255498743/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-647387073/1250000000) := sin_encl2 _ (11487/2048) (iadd (-7255498743/10000000000) (-647387073/1250000000) (imul_py (-3121747831/5000000000) (-1238219933/2000000000) pt58.2 hd4.1 (by norm_num)) (imul_px (-1012003081/10000000000) (1012003081/10000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1387405543/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (34481277/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-7255498743/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-647387073/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1031194893/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (761936083/2500000000) := imul_nn (1031194893/5000000000) (761936083/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-2565207219/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-38493849/250000000) := imul_px (-2565207219/10000000000) (-38493849/250000000) hp4 hs4 (by norm_num)
  have hS4 : (8779654393/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2873122691/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4476916463/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1574611861/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (418513406435383447179/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (10551314010132550941/294400000000000000) := imul_nn (418513406435383447179/11776000000000000000) (10551314010132550941/294400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4323899/1048576) (4639173/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (8753/2048) (157637/1048576) (by norm_num) hx5
  have hc5r : (-280331023/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1418187727/5000000000) := cos_encl2 _ (8753/2048) (isub (-280331023/500000000) (-1418187727/5000000000) (imul_py (-849097079/2000000000) (-4197510519/10000000000) pt59.1 hd5.1 (by norm_num)) (imul_nx (-272227013/2000000000) (272227013/2000000000) pt59.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-969229411/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8313496779/10000000000) := sin_encl2 _ (8753/2048) (iadd (-969229411/1000000000) (-8313496779/10000000000) (imul_py (-9054051787/10000000000) (-4475869551/5000000000) pt59.2 hd5.1 (by norm_num)) (imul_nx (-638242323/10000000000) (638242323/10000000000) pt59.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-280331023/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1418187727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-969229411/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8313496779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1676771317/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-346844421/5000000000) := imul_px (-1676771317/10000000000) (-346844421/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2898673251/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2033221641/10000000000) := imul_px (-2898673251/10000000000) (-2033221641/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1775720769/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5399400961/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3687794857/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1803916751/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (465923757099412863477/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (23493191808636081051/588800000000000000) := imul_nn (465923757099412863477/11776000000000000000) (23493191808636081051/588800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1957025/1048576) (2307935/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (4165/2048) (175455/1048576) (by norm_num) hx6
  have hc6r : (-5962584097/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-726427941/2500000000) := cos_encl2 _ (4165/2048) (isub (-5962584097/10000000000) (-726427941/2500000000) (imul_py (-4465403861/10000000000) (-1100723/2500000) pt60.1 hd6.1 (by norm_num)) (imul_px (-374295059/2500000000) (374295059/2500000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8075193199/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9694817099/10000000000) := sin_encl2 _ (4165/2048) (iadd (8075193199/10000000000) (9694817099/10000000000) (imul_nn (4411187753/5000000000) (1118454349/1250000000) pt60.2 hd6.1 (by norm_num)) (imul_nx (-747182307/10000000000) (747182307/10000000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-5962584097/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-726427941/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8075193199/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9694817099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-388831391/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-60585657/1000000000) := imul_px (-388831391/2500000000) (-60585657/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (420930331/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (632217367/2500000000) := imul_nn (420930331/2500000000) (632217367/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (693444689/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1274118169/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-569186839/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-539482017/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (506008637429653552023/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (31892980865493919509/736000000000000000) := imul_nn (506008637429653552023/11776000000000000000) (31892980865493919509/736000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1381595/262144) (1476901/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (5583/1024) (47653/262144) (by norm_num) hx7
  have hc7r : (2643514009/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8083798599/10000000000) := cos_encl2 _ (5583/1024) (isub (2643514009/5000000000) (8083798599/10000000000) (imul_nn (6629724029/10000000000) (1685275647/2500000000) pt61.1 hd7.1 (by norm_num)) (imul_nx (-1342696011/10000000000) (1342696011/10000000000) pt61.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-8611716879/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-94357171/156250000) := sin_encl2 _ (5583/1024) (iadd (-8611716879/10000000000) (-94357171/156250000) (imul_py (-3693153663/5000000000) (-7264268497/10000000000) pt61.2 hd7.1 (by norm_num)) (imul_px (-1225409553/10000000000) (1225409553/10000000000) pt61.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2643514009/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (8083798599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-8611716879/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-94357171/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (240818867/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1878417979/10000000000) := imul_nn (240818867/2500000000) (1878417979/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-250136177/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1100256071/10000000000) := imul_px (-250136177/1250000000) (-1100256071/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (325541649/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12071363331/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3846478903/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-435844021/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (540731740173556379337/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (136326108031046781393/2944000000000000000) := imul_nn (540731740173556379337/11776000000000000000) (136326108031046781393/2944000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (253707/131072) (304629/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (2181/1024) (25461/131072) (by norm_num) hx8
  have hc8r : (-6950872001/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3557295513/10000000000) := cos_encl2 _ (2181/1024) (isub (-6950872001/10000000000) (-3557295513/10000000000) (imul_py (-165753749/312500000) (-2602023773/5000000000) pt62.1 hd8.1 (by norm_num)) (imul_px (-1646752033/10000000000) (1646752033/10000000000) pt62.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3643560799/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (380309441/400000000) := sin_encl2 _ (2181/1024) (iadd (3643560799/5000000000) (380309441/400000000) (imul_nn (4158728793/5000000000) (8477400037/10000000000) pt62.2 hd8.1 (by norm_num)) (imul_nx (-257583997/2500000000) (257583997/2500000000) pt62.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6950872001/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3557295513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3643560799/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (380309441/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-730620999/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-4613237/80000000) := imul_px (-730620999/5000000000) (-4613237/80000000) hp8 hc8 (by norm_num)
  have hi8 : (1181277283/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (999378437/5000000000) := imul_nn (1181277283/10000000000) (999378437/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (2524795491/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5747354353/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-6511680523/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-180463231/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (142839921854133811377/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (144047846065643660049/2944000000000000000) := imul_nn (142839921854133811377/2944000000000000000) (144047846065643660049/2944000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2378375/524288) (2593657/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (9711/2048) (107641/524288) (by norm_num) hx9
  have hc9r : (-882661699/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (234526773/1000000000) := cos_encl2 _ (9711/2048) (isub (-882661699/5000000000) (234526773/1000000000) (imul_nn (286883913/10000000000) (293060419/10000000000) pt63.1 hd9.1 (by norm_num)) (imul_nx (-2052207311/10000000000) (2052207311/10000000000) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-402234911/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1215608589/1250000000) := sin_encl2 _ (9711/2048) (iadd (-402234911/400000000) (-1215608589/1250000000) (imul_py (-4997852429/5000000000) (-9785036629/10000000000) pt63.2 hd9.1 (by norm_num)) (imul_px (-60167917/10000000000) (60167917/10000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-882661699/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (234526773/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-402234911/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1215608589/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-169868443/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (56418413/1250000000) := imul_px (-169868443/5000000000) (56418413/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-967627491/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-711035139/5000000000) := imul_px (-967627491/5000000000) (-711035139/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (294365881/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1194605601/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1689387101/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1602533509/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (59875731982664934507/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3281634263296850877/64000000000000000) := imul_nn (59875731982664934507/1177600000000000000) (3281634263296850877/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (607943/1048576) (1059129/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (407/512) (225593/1048576) (by norm_num) hx10
  have hc10r : (2652810181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (8539109859/10000000000) := cos_encl2 _ (407/512) (isub (2652810181/5000000000) (8539109859/10000000000) (imul_nn (1710331219/2500000000) (1400681069/2000000000) pt64.1 hd10.1 (by norm_num)) (imul_px (-767852257/5000000000) (767852257/5000000000) pt64.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2733081541/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161204329/2500000000) := sin_encl2 _ (407/512) (iadd (2733081541/5000000000) (2161204329/2500000000) (imul_nn (6972891467/10000000000) (7138088931/10000000000) pt64.2 hd10.1 (by norm_num)) (imul_px (-301345677/2000000000) (301345677/2000000000) pt64.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2652810181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8539109859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2733081541/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2161204329/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (707514989/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (94905841/625000000) := imul_nn (707514989/10000000000) (94905841/625000000) hp10 hc10 (by norm_num)
  have hi10 : (364461839/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (153729121/1000000000) := imul_nn (364461839/5000000000) (153729121/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (1083473817/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6732274733/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7718011827/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-65242299/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2058263/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11r : (311770746526213172529/5888000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (157203616189446883017/2944000000000000000) := imul_nn (311770746526213172529/5888000000000000000) (157203616189446883017/2944000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2815119/1048576) (3284849/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (5957/2048) (234865/1048576) (by norm_num) hx11
  have hc11r : (-320217771/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1121121969/1250000000) := cos_encl2 _ (5957/2048) (isub (-320217771/312500000) (-1121121969/1250000000) (imul_py (-973000879/1000000000) (-4742967817/5000000000) pt65.1 hd11.1 (by norm_num)) (imul_px (-258479941/5000000000) (258479941/5000000000) pt65.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (14149047/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4487387351/10000000000) := sin_encl2 _ (5957/2048) (iadd (14149047/2000000000) (4487387351/10000000000) (imul_nn (1125059257/5000000000) (288501759/1250000000) pt65.2 hd11.1 (by norm_num)) (imul_nx (-2179373279/10000000000) (2179373279/10000000000) pt65.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-320217771/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1121121969/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (14149047/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4487387351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1696490039/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-275083049/2500000000) := imul_px (-1696490039/10000000000) (-275083049/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (8679169/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (148586537/2000000000) := imul_nn (8679169/10000000000) (148586537/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1860439523/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1236421727/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-3854666329/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (338845193/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1545527159/5000000000) (-11627747/250000000) hM hS11 (by norm_num)
  have e2 := imul_px (-21459584737/1250000000) (3018254349/2000000000) hT hI11 (by norm_num)
  have e3 := icmul (-18661390429/10000000000) (-3025913539/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-193429122643/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (2522507709/10000000000) := iadd (-193429122643/10000000000) (2522507709/10000000000) (iadd (-87383866107/5000000000) (2925232373/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (82164251399/10000000000) (275334823371/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (-169422597/10000000000) (385466633/2000000000) hM hI11 (by norm_num)
  have f3 := icmul (95470859/10000000000) (1634451907/2000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (72064658699/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (275408775109/10000000000) := isub (72064658699/10000000000) (275408775109/10000000000) (isub (40118459117/5000000000) (17219015373/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (34385381/2500000000) (42412251/1000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (11978309/625000000) (16544131759/10000000000) hT hi11 (by norm_num)
  have hY := iadd (82298617/2500000000) (16968254269/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-18889298653/5000000000) (-12148738249/5000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-46433293/2500000000) (-33903/312500000) hM hi11 (by norm_num)
  have hYI := isub (-3777751241/1000000000) (-12055871663/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2480564754609/5000000000) (-2438530518941/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (110409731657/10000000000) (16701511549/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (536638728183/10000000000) (420825339729/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (11978309/1250000000) (12408098819/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (107346910931/2000000000) (854058778277/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1416697399/500000000) (-12148738249/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-92144631673/2500000000) (-4232883697/10000000000) hw hi11 (by norm_num)
  have hZI := isub (-24101064283/10000000000) (356429788443/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-19784707891/1000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (1765610547/2000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (83937946541/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (59399551397/2000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_zero
  have hdI : (83937946541/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (3/4) (7/8) (65559/2944) (2777639/16777216) (0) (83937946541/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (260037/11776) ≤ t) (h4 : t ≤ (65559/2944)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (260037/11776) ≤ t ∧ t ≤ (65559/2944) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2r : (90121956695512161759/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (22721018005193858103/1472000000000000000) := imul_nn (90121956695512161759/5888000000000000000) (22721018005193858103/1472000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (718089/262144) (752119/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (5743/2048) (17015/262144) (by norm_num) hx2
  have hc2r : (-2412767041/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9201469159/10000000000) := cos_encl2 _ (5743/2048) (isub (-2412767041/2500000000) (-9201469159/10000000000) (imul_py (-4718103589/5000000000) (-1883266029/2000000000) pt56.1 hd2.1 (by norm_num)) (imul_px (-107430493/5000000000) (107430493/5000000000) pt56.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (672709127/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (245172669/625000000) := sin_encl2 _ (5743/2048) (iadd (672709127/2500000000) (245172669/625000000) (imul_nn (1651656553/5000000000) (1655143053/5000000000) pt56.2 hd2.1 (by norm_num)) (imul_nx (-306238299/5000000000) (306238299/5000000000) pt56.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412767041/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9201469159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (672709127/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (245172669/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1052456689/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2300366741/5000000000) := imul_px (-1052456689/2000000000) (-2300366741/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1345417933/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (85556081/400000000) := imul_nn (1345417933/10000000000) (85556081/400000000) hp2 hs2 (by norm_num)
  have hS2 : (947543311/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2699633259/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1345417933/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (85556081/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp39 rp40 h1 h2
  have hx3r : (142839921854073482793/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (72023923032850905441/2944000000000000000) := imul_nn (142839921854073482793/5888000000000000000) (72023923032850905441/2944000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1418183/262144) (1472057/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5645/1024) (26937/262144) (by norm_num) hx3
  have hc3r : (6422125499/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7891380401/10000000000) := cos_encl2 _ (5645/1024) (isub (6422125499/10000000000) (7891380401/10000000000) (imul_nn (7137811091/10000000000) (7175694809/10000000000) pt57.1 hd3.1 (by norm_num)) (imul_nx (-89460699/1250000000) (89460699/1250000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-7702218561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3095374657/5000000000) := sin_encl2 _ (5645/1024) (iadd (-7702218561/10000000000) (-3095374657/5000000000) (imul_py (-278594771/400000000) (-34640493/50000000) pt57.2 hd3.1 (by norm_num)) (imul_px (-368674643/5000000000) (368674643/5000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (6422125499/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7891380401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-7702218561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3095374657/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1070353803/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (603534429/2000000000) := imul_nn (1070353803/5000000000) (603534429/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2945336459/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2063582243/10000000000) := imul_px (-2945336459/10000000000) (-2063582243/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6878424161/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8416938663/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-799959263/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (37659891/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp42 rp43 h1 h2
  have hx4r : (180243913391145240723/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (4544203601035860801/147200000000000000) := imul_nn (180243913391145240723/5888000000000000000) (4544203601035860801/147200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5745497/1048576) (6017191/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11487/2048) (135847/1048576) (by norm_num) hx4
  have hc4r : (1387405543/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (34481277/40000000) := cos_encl2 _ (11487/2048) (isub (1387405543/2000000000) (34481277/40000000) (imul_nn (484118517/625000000) (7811450693/10000000000) pt58.1 hd4.1 (by norm_num)) (imul_nx (-808868557/10000000000) (808868557/10000000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-7255498743/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-647387073/1250000000) := sin_encl2 _ (11487/2048) (iadd (-7255498743/10000000000) (-647387073/1250000000) (imul_py (-3121747831/5000000000) (-1238219933/2000000000) pt58.2 hd4.1 (by norm_num)) (imul_px (-1012003081/10000000000) (1012003081/10000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1387405543/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (34481277/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-7255498743/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-647387073/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1734256101/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2562837707/10000000000) := imul_nn (1734256101/10000000000) (2562837707/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2157073911/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-161846691/1250000000) := imul_px (-2157073911/10000000000) (-161846691/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (4306340131/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1097977637/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3756992437/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-609726873/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5r : (418513406435383447179/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (10551314010132550941/294400000000000000) := imul_nn (418513406435383447179/11776000000000000000) (10551314010132550941/294400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4323899/1048576) (4639173/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (8753/2048) (157637/1048576) (by norm_num) hx5
  have hc5r : (-280331023/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1418187727/5000000000) := cos_encl2 _ (8753/2048) (isub (-280331023/500000000) (-1418187727/5000000000) (imul_py (-849097079/2000000000) (-4197510519/10000000000) pt59.1 hd5.1 (by norm_num)) (imul_nx (-272227013/2000000000) (272227013/2000000000) pt59.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-969229411/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8313496779/10000000000) := sin_encl2 _ (8753/2048) (iadd (-969229411/1000000000) (-8313496779/10000000000) (imul_py (-9054051787/10000000000) (-4475869551/5000000000) pt59.2 hd5.1 (by norm_num)) (imul_nx (-638242323/10000000000) (638242323/10000000000) pt59.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-280331023/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1418187727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-969229411/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8313496779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-685602957/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-283637359/5000000000) := imul_px (-685602957/5000000000) (-283637359/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2370435291/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-332539653/2000000000) := imul_px (-2370435291/10000000000) (-332539653/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (1810368587/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2603125413/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-382964233/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2882152011/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp48 rp49 h1 h2
  have hx6r : (465923757099412863477/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (23493191808636081051/588800000000000000) := imul_nn (465923757099412863477/11776000000000000000) (23493191808636081051/588800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1957025/1048576) (2307935/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (4165/2048) (175455/1048576) (by norm_num) hx6
  have hc6r : (-5962584097/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-726427941/2500000000) := cos_encl2 _ (4165/2048) (isub (-5962584097/10000000000) (-726427941/2500000000) (imul_py (-4465403861/10000000000) (-1100723/2500000) pt60.1 hd6.1 (by norm_num)) (imul_px (-374295059/2500000000) (374295059/2500000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8075193199/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9694817099/10000000000) := sin_encl2 _ (4165/2048) (iadd (8075193199/10000000000) (9694817099/10000000000) (imul_nn (4411187753/5000000000) (1118454349/1250000000) pt60.2 hd6.1 (by norm_num)) (imul_nx (-747182307/10000000000) (747182307/10000000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-5962584097/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-726427941/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8075193199/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9694817099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-155404089/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-15133901/312500000) := imul_px (-155404089/1250000000) (-15133901/312500000) hp6 hc6 (by norm_num)
  have hi6 : (1345864249/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (202142453/1000000000) := imul_nn (1345864249/10000000000) (202142453/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1499560409/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (496410841/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4781563479/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-860727481/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp51 rp52 h1 h2
  have hx7r : (506008637429653552023/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (31892980865493919509/736000000000000000) := imul_nn (506008637429653552023/11776000000000000000) (31892980865493919509/736000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1381595/262144) (1476901/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (5583/1024) (47653/262144) (by norm_num) hx7
  have hc7r : (2643514009/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8083798599/10000000000) := cos_encl2 _ (5583/1024) (isub (2643514009/5000000000) (8083798599/10000000000) (imul_nn (6629724029/10000000000) (1685275647/2500000000) pt61.1 hd7.1 (by norm_num)) (imul_nx (-1342696011/10000000000) (1342696011/10000000000) pt61.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-8611716879/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-94357171/156250000) := sin_encl2 _ (5583/1024) (iadd (-8611716879/10000000000) (-94357171/156250000) (imul_py (-3693153663/5000000000) (-7264268497/10000000000) pt61.2 hd7.1 (by norm_num)) (imul_px (-1225409553/10000000000) (1225409553/10000000000) pt61.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2643514009/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (8083798599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-8611716879/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-94357171/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (755289041/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (29456767/200000000) := imul_nn (755289041/10000000000) (29456767/200000000) hp7 hc7 (by norm_num)
  have hi7 : (-1569023117/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-862693363/10000000000) := imul_px (-1569023117/10000000000) (-862693363/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (6753530677/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1140105517/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1587646649/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-430855211/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1425131897/10000000000) (0) hM hS7 (by norm_num)
  have e2 := imul_px (-70709596917/5000000000) (-38056486583/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (5287023287/10000000000) (206197369/200000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-34389325611/2500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (-27746618133/10000000000) := iadd (-34389325611/2500000000) (-27746618133/10000000000) (iadd (-142844325731/10000000000) (-38056486583/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (149131101957/10000000000) (253886472789/10000000000) hT hS7 (by norm_num)
  have f2 := imul_nx (0) (31752933/400000000) hM hI7 (by norm_num)
  have f3 := icmul (-10983161819/10000000000) (-6038853541/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (154376132173/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (16554352163/625000000) := isub (154376132173/10000000000) (16554352163/625000000) (isub (18542159829/1250000000) (253886472789/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-92052397/5000000000) (0) hM hr7 (by norm_num)
  have u2 := imul_px (-17470038473/5000000000) (-9524974271/5000000000) hT hi7 (by norm_num)
  have hY := iadd (-1756209087/500000000) (-9524974271/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4169563017/2500000000) (655963379/200000000) hT hr7 (by norm_num)
  have v2 := imul_nx (0) (19612789/1000000000) hM hi7 (by norm_num)
  have hYI := isub (8241062089/5000000000) (655963379/200000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2480096004609/5000000000) (-2438061768941/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (82807298743/5000000000) (222686820653/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-365278050727/5000000000) (-5754504173/156250000) hw hr7 (by norm_num)
  have g2 := imul_px (-17470038473/5000000000) (-7143730703/5000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-956870223/12500000) (-191287864239/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (12508689051/10000000000) (655963379/200000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (420659941329/10000000000) (778265592723/10000000000) hw hi7 (by norm_num)
  have hZI := isub (-95719612959/1250000000) (-387861772379/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-34286344479/2500000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (-14739000221/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (64430447041/5000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (252011170467/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14739000221/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_neg (d := (14739000221/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (64430447041/5000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (7/8) (1) (65559/2944) (3056747/16777216) (14739000221/10000000000) (64430447041/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (65559/2944) ≤ t) (h4 : t ≤ (526671/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (65559/2944) ≤ t ∧ t ≤ (526671/23552) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp69 rp70 h1 h2
  have hx2r : (22721018005134199413/1472000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (182530259366577501807/11776000000000000000) := imul_nn (22721018005134199413/1472000000000000000) (182530259366577501807/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1504135/524288) (1538169/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2971/1024) (17017/524288) (by norm_num) hx2
  have hc2r : (-4895033311/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630504361/10000000000) := cos_encl2 _ (2971/1024) (isub (-4895033311/5000000000) (-9630504361/10000000000) (imul_py (-9712843563/10000000000) (-485386371/500000000) pt68.1 hd2.1 (by norm_num)) (imul_px (-77223059/10000000000) (77223059/10000000000) pt68.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2062709833/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1347234711/5000000000) := sin_encl2 _ (2971/1024) (iadd (2062709833/10000000000) (1347234711/5000000000) (imul_nn (2377963013/10000000000) (1189608121/5000000000) pt68.2 hd2.1 (by norm_num)) (imul_nx (-15762659/500000000) (15762659/500000000) pt68.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4895033311/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630504361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2062709833/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1347234711/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6922624129/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3260540151/5000000000) := imul_px (-6922624129/10000000000) (-3260540151/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (698358879/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (38105561/200000000) := imul_nn (698358879/5000000000) (38105561/200000000) hp2 hs2 (by norm_num)
  have hS2 : (3077375871/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1739459849/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (698358879/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (38105561/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp72 rp73 h1 h2
  have hx3r : (36011961516365761251/1472000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (578607232685590372329/23552000000000000000) := imul_nn (36011961516365761251/1472000000000000000) (578607232685590372329/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (735981/131072) (749459/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (11605/2048) (6739/131072) (by norm_num) hx3
  have hc3r : (1962473333/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2113841973/2500000000) := cos_encl2 _ (11605/2048) (isub (1962473333/2500000000) (2113841973/2500000000) (imul_nn (8147239281/10000000000) (8158021943/10000000000) pt71.1 hd3.1 (by norm_num)) (imul_nx (-297345949/10000000000) (297345949/10000000000) pt71.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-3101375417/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1071245163/2000000000) := sin_encl2 _ (11605/2048) (iadd (-3101375417/5000000000) (-1071245163/2000000000) (imul_py (-2891655149/5000000000) (-5775666351/10000000000) pt71.2 hd3.1 (by norm_num)) (imul_px (-52430067/1250000000) (52430067/1250000000) pt71.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1962473333/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2113841973/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-3101375417/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1071245163/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (4231388949/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4881710353/10000000000) := imul_nn (4231388949/10000000000) (4881710353/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3581160909/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2887207987/10000000000) := imul_px (-3581160909/10000000000) (-2887207987/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (365438241/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8360630051/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2184443151/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-981929937/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp75 rp76 h1 h2
  have hx4r : (45442036010298883761/1472000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (36506051873292116169/1177600000000000000) := imul_nn (45442036010298883761/1472000000000000000) (36506051873292116169/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (6016541/1048576) (6152675/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2971/512) (68067/1048576) (by norm_num) hx4
  have hc4r : (8549164543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167883803/10000000000) := cos_encl2 _ (2971/512) (isub (8549164543/10000000000) (9167883803/10000000000) (imul_nn (884918233/1000000000) (277120813/312500000) pt74.1 hd4.1 (by norm_num)) (imul_nx (-300017787/10000000000) (300017787/10000000000) pt74.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5197437467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1009101739/2500000000) := sin_encl2 _ (2971/512) (iadd (-5197437467/10000000000) (-1009101739/2500000000) (imul_py (-577723879/1250000000) (-4612053391/10000000000) pt74.2 hd4.1 (by norm_num)) (imul_px (-115129287/2000000000) (115129287/2000000000) pt74.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8549164543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9167883803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5197437467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1009101739/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (489975997/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (916788599/2000000000) := imul_nn (489975997/1250000000) (916788599/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1299359677/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1850700159/10000000000) := imul_px (-1299359677/5000000000) (-1850700159/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2807143199/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6472286523/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-956632501/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-177039381/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp78 rp79 h1 h2
  have hx5r : (105513140101205995353/2944000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (84764427478004861829/2355200000000000000) := imul_nn (105513140101205995353/2944000000000000000) (84764427478004861829/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4639037/1048576) (4797123/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (9215/2048) (79043/1048576) (by norm_num) hx5
  have hc5r : (-284952787/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85620699/625000000) := cos_encl2 _ (9215/2048) (isub (-284952787/1000000000) (-85620699/625000000) (imul_py (-52818271/250000000) (-1053364107/5000000000) pt77.1 hd5.1 (by norm_num)) (imul_nx (-73679703/1000000000) (73679703/1000000000) pt77.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9933531089/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-958724003/1000000000) := sin_encl2 _ (9215/2048) (iadd (-9933531089/10000000000) (-958724003/1000000000) (imul_py (-610891921/625000000) (-9746500383/10000000000) pt77.2 hd5.1 (by norm_num)) (imul_nx (-159260353/10000000000) (159260353/10000000000) pt77.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-284952787/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-85620699/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9933531089/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-958724003/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1274348099/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-110804637/2000000000) := imul_px (-1274348099/10000000000) (-110804637/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2221205939/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-3877240929/10000000000) := imul_px (-2221205939/5000000000) (-3877240929/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9954224697/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (12390549861/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-9225574383/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-268394841/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp81 rp82 h1 h2
  have hx6r : (117465959043060825639/2944000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (188733550283655538419/4710400000000000000) := imul_nn (117465959043060825639/2944000000000000000) (188733550283655538419/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1153961/524288) (1241687/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (4679/2048) (43863/524288) (by norm_num) hx6
  have hc6r : (-7179994703/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-736548797/1250000000) := cos_encl2 _ (4679/2048) (isub (-7179994703/10000000000) (-736548797/1250000000) (imul_py (-81845623/125000000) (-6524735239/10000000000) pt80.1 hd6.1 (by norm_num)) (imul_px (-632344863/10000000000) (632344863/10000000000) pt80.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1746020997/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4053057507/5000000000) := sin_encl2 _ (4679/2048) (iadd (1746020997/2500000000) (4053057507/5000000000) (imul_nn (3765936843/5000000000) (1889581329/2500000000) pt80.2 hd6.1 (by norm_num)) (imul_nx (-273894849/5000000000) (273894849/5000000000) pt80.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-7179994703/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-736548797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1746020997/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4053057507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1465610763/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-215070709/1000000000) := imul_px (-1465610763/5000000000) (-215070709/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (509834481/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (827327171/2500000000) := imul_nn (509834481/2000000000) (827327171/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (7023003171/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10239842771/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3338200989/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3400562341/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp84 rp85 h1 h2
  have hx7r : (127571923461856032861/2944000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (256213611028395004221/5888000000000000000) := imul_nn (127571923461856032861/2944000000000000000) (256213611028395004221/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2953701/524288) (3048987/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2931/512) (47643/524288) (by norm_num) hx7
  have hc7r : (7963492321/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1792341717/2000000000) := cos_encl2 _ (2931/512) (isub (7963492321/10000000000) (1792341717/2000000000) (imul_nn (8445093937/10000000000) (8480106969/10000000000) pt83.1 hd7.1 (by norm_num)) (imul_nx (-30100101/625000000) (30100101/625000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1517598447/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180292257/400000000) := sin_encl2 _ (2931/512) (iadd (-1517598447/2500000000) (-180292257/400000000) (imul_py (-529979111/1000000000) (-5277909103/10000000000) pt83.2 hd7.1 (by norm_num)) (imul_px (-385301339/5000000000) (385301339/5000000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (7963492321/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1792341717/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1517598447/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-180292257/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (266523649/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3387208743/10000000000) := imul_nn (266523649/1000000000) (3387208743/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-286799257/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-188564217/1250000000) := imul_px (-286799257/1250000000) (-188564217/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (9688239661/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6813525757/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4485398017/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4909076077/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp87 rp88 h1 h2
  have hx8r : (136326108030927070659/2944000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1095181556198530169817/23552000000000000000) := imul_nn (136326108030927070659/2944000000000000000) (1095181556198530169817/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (2437017/1048576) (2640999/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (4959/2048) (101991/1048576) (by norm_num) hx8
  have hc8r : (-8158208203/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1709908397/2500000000) := cos_encl2 _ (4959/2048) (isub (-8158208203/10000000000) (-1709908397/2500000000) (imul_py (-751669923/1000000000) (-7481142561/10000000000) pt86.1 hd8.1 (by norm_num)) (imul_px (-641508973/10000000000) (641508973/10000000000) pt86.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (5833075489/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (183162889/250000000) := sin_encl2 _ (4959/2048) (iadd (5833075489/10000000000) (183162889/250000000) (imul_nn (6564196239/10000000000) (659539481/1000000000) pt86.2 hd8.1 (by norm_num)) (imul_nx (-2924483/40000000) (2924483/40000000) pt86.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8158208203/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1709908397/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (5833075489/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (183162889/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1442181669/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-33179097/156250000) := imul_px (-1442181669/5000000000) (-33179097/156250000) hp8 hc8 (by norm_num)
  have hi8 : (181096183/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (518063093/2000000000) := imul_nn (181096183/1000000000) (518063093/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (6803876323/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5751794653/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1789958551/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-579690153/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp90 rp91 h1 h2
  have hx9r : (36011961516380970939/736000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1157214465370713587481/23552000000000000000) := imul_nn (36011961516380970939/736000000000000000) (1157214465370713587481/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2593649/524288) (2701455/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5171/1024) (53903/524288) (by norm_num) hx9
  have hc9r : (2322853861/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140321131/5000000000) := cos_encl2 _ (5171/1024) (isub (2322853861/10000000000) (2140321131/5000000000) (imul_nn (823249963/2500000000) (3310496271/10000000000) pt89.1 hd9.1 (by norm_num)) (imul_nx (-970145991/10000000000) (970145991/10000000000) pt89.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9776491573/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9045904087/10000000000) := sin_encl2 _ (5171/1024) (iadd (-9776491573/10000000000) (-9045904087/10000000000) (imul_py (-1179516681/1250000000) (-2346565553/2500000000) pt89.2 hd9.1 (by norm_num)) (imul_px (-544573/16000000) (544573/16000000) pt89.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2322853861/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2140321131/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9776491573/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9045904087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (674932311/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (285376287/2000000000) := imul_nn (674932311/10000000000) (285376287/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3258832079/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-657098263/2500000000) := imul_px (-3258832079/10000000000) (-657098263/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (3739404317/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (12930470741/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-10418666283/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-19324819/39062500) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp93 rp94 h1 h2
  have hx10r : (15095517611153529849/294400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26363147685059499813/512000000000000000) := imul_nn (15095517611153529849/294400000000000000) (26363147685059499813/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (1059111/1048576) (1284825/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (2289/2048) (112857/1048576) (by norm_num) hx10
  have hc10r : (3384702211/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2672703999/5000000000) := cos_encl2 _ (2289/2048) (isub (3384702211/10000000000) (2672703999/5000000000) (imul_nn (4352377229/10000000000) (218886649/500000000) pt92.1 hd10.1 (by norm_num)) (imul_px (-483837509/5000000000) (483837509/5000000000) pt92.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4233804399/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462024153/10000000000) := sin_encl2 _ (2289/2048) (iadd (4233804399/5000000000) (9462024153/10000000000) (imul_nn (2234694761/2500000000) (8990853907/10000000000) pt92.2 hd10.1 (by norm_num)) (imul_px (-235585123/5000000000) (235585123/5000000000) pt92.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3384702211/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2672703999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4233804399/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (9462024153/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (46343647/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (338073443/2000000000) := imul_nn (46343647/500000000) (338073443/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (115939261/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (59843123/200000000) := imul_nn (115939261/500000000) (59843123/200000000) hp10 hs10 (by norm_num)
  have hS10 : (4202840787/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3655209489/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-8099881063/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-977498757/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp96 rp97 h1 h2
  have hx11r : (78601808094663487803/1472000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1262901901220460643473/23552000000000000000) := imul_nn (78601808094663487803/1472000000000000000) (1262901901220460643473/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1642321/524288) (1759919/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (6645/2048) (58799/524288) (by norm_num) hx11
  have hc11r : (-10062315599/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24422647/25000000) := cos_encl2 _ (6645/2048) (isub (-10062315599/10000000000) (-24422647/25000000) (imul_py (-9946964599/10000000000) (-49422049/50000000) pt95.1 hd11.1 (by norm_num)) (imul_nx (-115351/10000000) (115351/10000000) pt95.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-134005897/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (46740977/5000000000) := sin_encl2 _ (6645/2048) (iadd (-134005897/625000000) (46740977/5000000000) (imul_py (-1028540359/10000000000) (-1022072039/10000000000) pt95.2 hd11.1 (by norm_num)) (imul_nx (-1115553993/10000000000) (1115553993/10000000000) pt95.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-10062315599/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-24422647/25000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-134005897/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (46740977/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-3033903533/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1267766093/5000000000) := imul_px (-3033903533/10000000000) (-1267766093/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (-646469033/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (14092941/5000000000) := imul_px (-646469033/10000000000) (14092941/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (5371778041/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1208530577/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-546646881/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-120425727/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12r : (162907995053390063217/2944000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1308728270150966065203/23552000000000000000) := imul_nn (162907995053390063217/2944000000000000000) (1308728270150966065203/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (1329053/262144) (1389923/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (10621/2048) (30435/262144) (by norm_num) hx12
  have hc12r : (3497409509/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (5594530339/10000000000) := cos_encl2 _ (10621/2048) (isub (3497409509/10000000000) (5594530339/10000000000) (imul_nn (4530599023/10000000000) (182453633/400000000) pt98.1 hd12.1 (by norm_num)) (imul_nx (-516594757/5000000000) (516594757/5000000000) pt98.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9428683713/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8309560719/10000000000) := sin_encl2 _ (10621/2048) (iadd (-9428683713/10000000000) (-8309560719/10000000000) (imul_py (-8899110623/10000000000) (-8839133809/10000000000) pt98.2 hd12.1 (by norm_num)) (imul_px (-52957309/1000000000) (52957309/1000000000) pt98.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (3497409509/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (5594530339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9428683713/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8309560719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (216096037/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (161500277/1000000000) := imul_nn (216096037/2500000000) (161500277/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1360914089/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1026853239/5000000000) := imul_px (-1360914089/5000000000) (-1026853239/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (6236162189/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (685015427/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5734089137/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-398051811/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp102 rp103 h1 h2
  have hx13r : (168155514925759409841/2944000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (135088444304409547053/2355200000000000000) := imul_nn (168155514925759409841/2944000000000000000) (135088444304409547053/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 9 (298351/524288) (424081/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (1411/2048) (62865/524288) (by norm_num) hx13
  have hc13r : (1380254069/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4240665199/5000000000) := cos_encl2 _ (1411/2048) (isub (1380254069/2000000000) (4240665199/5000000000) (imul_nn (7663555571/10000000000) (1929761293/2500000000) pt101.1 hd13.1 (by norm_num)) (imul_px (-381142613/5000000000) (381142613/5000000000) pt101.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (1346531993/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3641470283/5000000000) := sin_encl2 _ (1411/2048) (iadd (1346531993/2500000000) (3641470283/5000000000) (imul_nn (3155841863/5000000000) (1589346203/2500000000) pt101.2 hd13.1 (by norm_num)) (imul_px (-462777877/5000000000) (462777877/5000000000) pt101.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (1380254069/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (4240665199/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (1346531993/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3641470283/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (407638953/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (58807477/250000000) := imul_nn (407638953/2500000000) (58807477/250000000) hp13 hc13 (by norm_num)
  have hi13 : (1272574733/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (403985073/2000000000) := imul_nn (1272574733/10000000000) (403985073/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (7866718001/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (802630381/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-10195603541/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-392118549/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp105 rp106 h1 h2
  have hx14r : (2162674493402315061/36800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (173739370355783548749/2944000000000000000) := imul_nn (2162674493402315061/36800000000000000) (173739370355783548749/2944000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (581821/262144) (646467/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (2399/1024) (32323/262144) (by norm_num) hx14
  have hc14r : (-7859035389/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3019501843/5000000000) := cos_encl2 _ (2399/1024) (isub (-7859035389/10000000000) (-3019501843/5000000000) (imul_py (-348776633/500000000) (-1384501283/2000000000) pt104.1 hd14.1 (by norm_num)) (imul_px (-883502729/10000000000) (883502729/10000000000) pt104.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (781344993/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1605085929/2000000000) := sin_encl2 _ (2399/1024) (iadd (781344993/1250000000) (1605085929/2000000000) (imul_nn (7110860279/10000000000) (716532931/1000000000) pt104.2 hd14.1 (by norm_num)) (imul_nx (-172020067/2000000000) (172020067/2000000000) pt104.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-7859035389/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3019501843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (781344993/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1605085929/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-2100416691/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-273714633/2000000000) := imul_px (-2100416691/10000000000) (-273714633/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (177070233/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (42897749/200000000) := imul_nn (177070233/1250000000) (42897749/200000000) hp14 hs14 (by norm_num)
  have hS14 : (576630131/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2936806891/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-8779041677/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (36858941/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp108 rp109 h1 h2
  have hx15r : (177537063133998225489/2944000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (5571294951035831589/92000000000000000) := imul_nn (177537063133998225489/2944000000000000000) (5571294951035831589/92000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (3938189/1048576) (4203635/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (7951/2048) (132723/1048576) (by norm_num) hx15
  have hc15r : (-1646782199/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-51731797/80000000) := cos_encl2 _ (7951/2048) (isub (-1646782199/2000000000) (-51731797/80000000) (imul_py (-7379750757/10000000000) (-7320634863/10000000000) pt107.1 hd15.1 (by norm_num)) (imul_nx (-427080119/5000000000) (427080119/5000000000) pt107.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3841184037/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5760133847/10000000000) := sin_encl2 _ (7951/2048) (iadd (-3841184037/5000000000) (-5760133847/10000000000) (imul_py (-6748279691/10000000000) (-669422223/1000000000) pt107.2 hd15.1 (by norm_num)) (imul_nx (-934088383/10000000000) (934088383/10000000000) pt107.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-1646782199/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-51731797/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3841184037/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-5760133847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-2125987883/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-176208153/1250000000) := imul_px (-2125987883/10000000000) (-176208153/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-15496719/78125000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1255685801/10000000000) := imul_px (-15496719/78125000) (-1255685801/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (3640313427/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (13274369231/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-10762621709/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-133923887/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp111 rp112 h1 h2
  have hx16r : (90884072020628121339/1472000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (365060518732804767399/5888000000000000000) := imul_nn (90884072020628121339/1472000000000000000) (365060518732804767399/5888000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (340343/65536) (357321/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (10901/2048) (8489/65536) (by norm_num) hx16
  have hc16r : (4622146481/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (424568737/625000000) := cos_encl2 _ (10901/2048) (isub (4622146481/10000000000) (424568737/625000000) (imul_nn (1136716189/2000000000) (358229083/625000000) pt110.1 hd16.1 (by norm_num)) (imul_nx (-33169827/312500000) (33169827/312500000) pt110.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-1787364473/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7383211027/10000000000) := sin_encl2 _ (10901/2048) (iadd (-1787364473/2000000000) (-7383211027/10000000000) (imul_py (-2048597273/2500000000) (-81256443/100000000) pt110.2 hd16.1 (by norm_num)) (imul_px (-742433273/10000000000) (742433273/10000000000) pt110.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4622146481/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (424568737/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-1787364473/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-7383211027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (242921499/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (849137879/5000000000) := imul_nn (242921499/2500000000) (849137879/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-2234206657/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-776063977/5000000000) := imul_px (-2234206657/10000000000) (-776063977/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (4611999423/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (14972644989/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-6498414183/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-52470381/200000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp114 rp115 h1 h2
  have hx17r : (46435658405729959821/736000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1492171305127902707481/23552000000000000000) := imul_nn (46435658405729959821/736000000000000000) (1492171305127902707481/23552000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 10 (68175/262144) (137649/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (201/512) (34737/262144) (by norm_num) hx17
  have hc17r : (8651191047/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ≤ (974620823/1000000000) := cos_encl2 _ (201/512) (isub (8651191047/10000000000) (974620823/1000000000) (imul_nn (4579070569/5000000000) (9239258139/10000000000) pt113.1 hd17.1 (by norm_num)) (imul_px (-506950091/10000000000) (506950091/10000000000) pt113.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (513564783/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ≤ (5050021421/10000000000) := sin_encl2 _ (201/512) (iadd (513564783/2000000000) (5050021421/10000000000) (imul_nn (1896064267/5000000000) (1912858401/5000000000) pt113.2 hd17.1 (by norm_num)) (imul_px (-1224304619/10000000000) (1224304619/10000000000) pt113.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (8651191047/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (974620823/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (513564783/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (5050021421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (1757713547/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (1181902059/5000000000) := imul_nn (1757713547/10000000000) (1181902059/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (521719941/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (612405417/5000000000) := imul_nn (521719941/10000000000) (612405417/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (636971297/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (17336449107/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-499004337/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-174838527/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-4334112277/5000000000) (-174171839/625000000) hM hS17 (by norm_num)
  have e2 := imul_px (-69742249377/2500000000) (-7786847141/2500000000) hT hI17 (by norm_num)
  have e3 := icmul (29881130299/10000000000) (20092335003/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (-257756091763/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (3125266009/5000000000) := iadd (-257756091763/10000000000) (3125266009/5000000000) (iadd (-143818611031/5000000000) (-8483534497/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5673804519/400000000) (12114954393/312500000) hT hS17 (by norm_num)
  have f2 := imul_nx (152983711/2500000000) (6237554213/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (8869238997/10000000000) (10410892089/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (14348221823/1250000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (75639473347/2000000000) := isub (14348221823/1250000000) (75639473347/2000000000) (isub (67803779381/5000000000) (96766651433/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1181902059/10000000000) (-192249919/2500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (11618015493/10000000000) (6847320257/2500000000) hT hi17 (by norm_num)
  have hY := iadd (5218056717/5000000000) (3327535169/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (39141964139/10000000000) (52859505717/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-612405417/10000000000) (-114126237/5000000000) hM hi17 (by norm_num)
  have hYI := isub (39370216613/10000000000) (26735955567/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2501712635821/5000000000) (-4961129509217/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1747035151/625000000) hT h2s (by norm_num)
  have g1 := imul_py (-591355863061/5000000000) (-872024454677/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (0) (3423660129/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-591355863061/5000000000) (-217150198637/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (1321487643/2000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-306412473991/5000000000) (-64708004871/2500000000) hw hi17 (by norm_num)
  have hZI := isub (64708004871/2500000000) (619432386197/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-13843191947/500000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (-3225371731/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (44659301713/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (72309738339/2000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3225371731/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_neg (d := (3225371731/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (44659301713/5000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (1/2) (9/16) (526671/23552) (4069075/16777216) (3225371731/10000000000) (44659301713/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (65559/2944) ≤ t) (h4 : t ≤ (526671/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (65559/2944) ≤ t ∧ t ≤ (526671/23552) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp116 rp117 h1 h2
  have hx2r : (22721018005134199413/1472000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (182530259366577501807/11776000000000000000) := imul_nn (22721018005134199413/1472000000000000000) (182530259366577501807/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1504135/524288) (1538169/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2971/1024) (17017/524288) (by norm_num) hx2
  have hc2r : (-4895033311/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630504361/10000000000) := cos_encl2 _ (2971/1024) (isub (-4895033311/5000000000) (-9630504361/10000000000) (imul_py (-9712843563/10000000000) (-485386371/500000000) pt68.1 hd2.1 (by norm_num)) (imul_px (-77223059/10000000000) (77223059/10000000000) pt68.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2062709833/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1347234711/5000000000) := sin_encl2 _ (2971/1024) (iadd (2062709833/10000000000) (1347234711/5000000000) (imul_nn (2377963013/10000000000) (1189608121/5000000000) pt68.2 hd2.1 (by norm_num)) (imul_nx (-15762659/500000000) (15762659/500000000) pt68.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4895033311/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630504361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2062709833/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1347234711/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6629127231/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1561151991/2500000000) := imul_px (-6629127231/10000000000) (-1561151991/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (1337501523/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (28507819/156250000) := imul_nn (1337501523/10000000000) (28507819/156250000) hp2 hs2 (by norm_num)
  have hS2 : (3370872769/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (938848009/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1337501523/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (28507819/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp118 rp119 h1 h2
  have hx3r : (36011961516365761251/1472000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (578607232685590372329/23552000000000000000) := imul_nn (36011961516365761251/1472000000000000000) (578607232685590372329/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (735981/131072) (749459/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (11605/2048) (6739/131072) (by norm_num) hx3
  have hc3r : (1962473333/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2113841973/2500000000) := cos_encl2 _ (11605/2048) (isub (1962473333/2500000000) (2113841973/2500000000) (imul_nn (8147239281/10000000000) (8158021943/10000000000) pt71.1 hd3.1 (by norm_num)) (imul_nx (-297345949/10000000000) (297345949/10000000000) pt71.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-3101375417/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1071245163/2000000000) := sin_encl2 _ (11605/2048) (iadd (-3101375417/5000000000) (-1071245163/2000000000) (imul_py (-2891655149/5000000000) (-5775666351/10000000000) pt71.2 hd3.1 (by norm_num)) (imul_px (-52430067/1250000000) (52430067/1250000000) pt71.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1962473333/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2113841973/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-3101375417/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1071245163/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (790119561/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4557765123/10000000000) := imul_nn (790119561/2000000000) (4557765123/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-334351879/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-107824619/400000000) := imul_px (-334351879/1000000000) (-107824619/400000000) hp3 hs3 (by norm_num)
  have hS3 : (3660735287/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8313157159/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2006017267/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-871115059/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp120 rp121 h1 h2
  have hx4r : (45442036010298883761/1472000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (36506051873292116169/1177600000000000000) := imul_nn (45442036010298883761/1472000000000000000) (36506051873292116169/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (6016541/1048576) (6152675/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2971/512) (68067/1048576) (by norm_num) hx4
  have hc4r : (8549164543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167883803/10000000000) := cos_encl2 _ (2971/512) (isub (8549164543/10000000000) (9167883803/10000000000) (imul_nn (884918233/1000000000) (277120813/312500000) pt74.1 hd4.1 (by norm_num)) (imul_nx (-300017787/10000000000) (300017787/10000000000) pt74.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5197437467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1009101739/2500000000) := sin_encl2 _ (2971/512) (iadd (-5197437467/10000000000) (-1009101739/2500000000) (imul_py (-577723879/1250000000) (-4612053391/10000000000) pt74.2 hd4.1 (by norm_num)) (imul_px (-115129287/2000000000) (115129287/2000000000) pt74.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8549164543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9167883803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5197437467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1009101739/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3594479687/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (84069893/200000000) := imul_nn (3594479687/10000000000) (84069893/200000000) hp4 hc4 (by norm_num)
  have hi4 : (-19064291/80000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1697099493/10000000000) := imul_px (-19064291/80000000) (-1697099493/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10915950261/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (12516651809/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2194526821/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-321026819/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp122 rp123 h1 h2
  have hx5r : (105513140101205995353/2944000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (84764427478004861829/2355200000000000000) := imul_nn (105513140101205995353/2944000000000000000) (84764427478004861829/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4639037/1048576) (4797123/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (9215/2048) (79043/1048576) (by norm_num) hx5
  have hc5r : (-284952787/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85620699/625000000) := cos_encl2 _ (9215/2048) (isub (-284952787/1000000000) (-85620699/625000000) (imul_py (-52818271/250000000) (-1053364107/5000000000) pt77.1 hd5.1 (by norm_num)) (imul_nx (-73679703/1000000000) (73679703/1000000000) pt77.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9933531089/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-958724003/1000000000) := sin_encl2 _ (9215/2048) (iadd (-9933531089/10000000000) (-958724003/1000000000) (imul_py (-610891921/625000000) (-9746500383/10000000000) pt77.2 hd5.1 (by norm_num)) (imul_nx (-159260353/10000000000) (159260353/10000000000) pt77.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-284952787/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-85620699/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9933531089/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-958724003/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1152397791/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-501005317/10000000000) := imul_px (-1152397791/10000000000) (-501005317/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1004322453/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-350620403/1000000000) := imul_px (-1004322453/2500000000) (-350620403/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (976355247/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3003911623/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4203171727/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3037209291/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp124 rp125 h1 h2
  have hx6r : (117465959043060825639/2944000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (188733550283655538419/4710400000000000000) := imul_nn (117465959043060825639/2944000000000000000) (188733550283655538419/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1153961/524288) (1241687/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (4679/2048) (43863/524288) (by norm_num) hx6
  have hc6r : (-7179994703/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-736548797/1250000000) := cos_encl2 _ (4679/2048) (isub (-7179994703/10000000000) (-736548797/1250000000) (imul_py (-81845623/125000000) (-6524735239/10000000000) pt80.1 hd6.1 (by norm_num)) (imul_px (-632344863/10000000000) (632344863/10000000000) pt80.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1746020997/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4053057507/5000000000) := sin_encl2 _ (4679/2048) (iadd (1746020997/2500000000) (4053057507/5000000000) (imul_nn (3765936843/5000000000) (1889581329/2500000000) pt80.2 hd6.1 (by norm_num)) (imul_nx (-273894849/5000000000) (273894849/5000000000) pt80.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-7179994703/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-736548797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1746020997/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4053057507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-524136289/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-96142803/500000000) := imul_px (-524136289/2000000000) (-96142803/500000000) hp6 hc6 (by norm_num)
  have hi6 : (569776753/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (591742643/2000000000) := imul_nn (569776753/2500000000) (591742643/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (285714841/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (315399701/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3063618221/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3115705367/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp126 rp127 h1 h2
  have hx7r : (127571923461856032861/2944000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (256213611028395004221/5888000000000000000) := imul_nn (127571923461856032861/2944000000000000000) (256213611028395004221/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2953701/524288) (3048987/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2931/512) (47643/524288) (by norm_num) hx7
  have hc7r : (7963492321/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1792341717/2000000000) := cos_encl2 _ (2931/512) (isub (7963492321/10000000000) (1792341717/2000000000) (imul_nn (8445093937/10000000000) (8480106969/10000000000) pt83.1 hd7.1 (by norm_num)) (imul_nx (-30100101/625000000) (30100101/625000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1517598447/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180292257/400000000) := sin_encl2 _ (2931/512) (iadd (-1517598447/2500000000) (-180292257/400000000) (imul_py (-529979111/1000000000) (-5277909103/10000000000) pt83.2 hd7.1 (by norm_num)) (imul_px (-385301339/5000000000) (385301339/5000000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (7963492321/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1792341717/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1517598447/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-180292257/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (590006871/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1499662023/5000000000) := imul_nn (590006871/2500000000) (1499662023/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-406330509/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1335766597/10000000000) := imul_px (-406330509/2000000000) (-1335766597/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (9502898509/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6546057239/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8158888987/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1112867991/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp128 rp129 h1 h2
  have hx8r : (136326108030927070659/2944000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1095181556198530169817/23552000000000000000) := imul_nn (136326108030927070659/2944000000000000000) (1095181556198530169817/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (2437017/1048576) (2640999/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (4959/2048) (101991/1048576) (by norm_num) hx8
  have hc8r : (-8158208203/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1709908397/2500000000) := cos_encl2 _ (4959/2048) (isub (-8158208203/10000000000) (-1709908397/2500000000) (imul_py (-751669923/1000000000) (-7481142561/10000000000) pt86.1 hd8.1 (by norm_num)) (imul_px (-641508973/10000000000) (641508973/10000000000) pt86.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (5833075489/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (183162889/250000000) := sin_encl2 _ (4959/2048) (iadd (5833075489/10000000000) (183162889/250000000) (imul_nn (6564196239/10000000000) (659539481/1000000000) pt86.2 hd8.1 (by norm_num)) (imul_nx (-2924483/40000000) (2924483/40000000) pt86.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8158208203/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1709908397/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (5833075489/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (183162889/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-506567003/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-233083391/1250000000) := imul_px (-506567003/2000000000) (-233083391/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (1590252457/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1137311937/5000000000) := imul_nn (1590252457/10000000000) (1137311937/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (3485031747/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (224548947/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-656863653/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-217684809/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp130 rp131 h1 h2
  have hx9r : (36011961516380970939/736000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1157214465370713587481/23552000000000000000) := imul_nn (36011961516380970939/736000000000000000) (1157214465370713587481/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2593649/524288) (2701455/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5171/1024) (53903/524288) (by norm_num) hx9
  have hc9r : (2322853861/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140321131/5000000000) := cos_encl2 _ (5171/1024) (isub (2322853861/10000000000) (2140321131/5000000000) (imul_nn (823249963/2500000000) (3310496271/10000000000) pt89.1 hd9.1 (by norm_num)) (imul_nx (-970145991/10000000000) (970145991/10000000000) pt89.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9776491573/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9045904087/10000000000) := sin_encl2 _ (5171/1024) (iadd (-9776491573/10000000000) (-9045904087/10000000000) (imul_py (-1179516681/1250000000) (-2346565553/2500000000) pt89.2 hd9.1 (by norm_num)) (imul_px (-544573/16000000) (544573/16000000) pt89.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2322853861/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2140321131/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9776491573/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9045904087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (147082197/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (621895933/5000000000) := imul_nn (147082197/2500000000) (621895933/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2840676691/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2291132423/10000000000) := imul_px (-2840676691/10000000000) (-2291132423/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3779196141/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (779452451/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9409313221/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4467980513/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp132 rp133 h1 h2
  have hx10r : (15095517611153529849/294400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26363147685059499813/512000000000000000) := imul_nn (15095517611153529849/294400000000000000) (26363147685059499813/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (1059111/1048576) (1284825/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (2289/2048) (112857/1048576) (by norm_num) hx10
  have hc10r : (3384702211/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2672703999/5000000000) := cos_encl2 _ (2289/2048) (isub (3384702211/10000000000) (2672703999/5000000000) (imul_nn (4352377229/10000000000) (218886649/500000000) pt92.1 hd10.1 (by norm_num)) (imul_px (-483837509/5000000000) (483837509/5000000000) pt92.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4233804399/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462024153/10000000000) := sin_encl2 _ (2289/2048) (iadd (4233804399/5000000000) (9462024153/10000000000) (imul_nn (2234694761/2500000000) (8990853907/10000000000) pt92.2 hd10.1 (by norm_num)) (imul_px (-235585123/5000000000) (235585123/5000000000) pt92.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3384702211/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2672703999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4233804399/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (9462024153/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (802638799/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (365949433/2500000000) := imul_nn (802638799/10000000000) (365949433/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (2007985027/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (259110053/1000000000) := imul_nn (2007985027/10000000000) (259110053/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (8361031081/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3483759237/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3700664097/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1876879983/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp134 rp135 h1 h2
  have hx11r : (78601808094663487803/1472000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1262901901220460643473/23552000000000000000) := imul_nn (78601808094663487803/1472000000000000000) (1262901901220460643473/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1642321/524288) (1759919/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (6645/2048) (58799/524288) (by norm_num) hx11
  have hc11r : (-10062315599/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24422647/25000000) := cos_encl2 _ (6645/2048) (isub (-10062315599/10000000000) (-24422647/25000000) (imul_py (-9946964599/10000000000) (-49422049/50000000) pt95.1 hd11.1 (by norm_num)) (imul_nx (-115351/10000000) (115351/10000000) pt95.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-134005897/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (46740977/5000000000) := sin_encl2 _ (6645/2048) (iadd (-134005897/625000000) (46740977/5000000000) (imul_py (-1028540359/10000000000) (-1022072039/10000000000) pt95.2 hd11.1 (by norm_num)) (imul_nx (-1115553993/10000000000) (1115553993/10000000000) pt95.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-10062315599/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-24422647/25000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-134005897/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (46740977/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-326456147/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-545659863/2500000000) := imul_px (-326456147/1250000000) (-545659863/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (-556494397/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (24263011/10000000000) := imul_px (-556494397/10000000000) (24263011/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1149876381/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1469049687/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-7957822591/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-463154243/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1028334781/2000000000) (-1078009107/5000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-177953226131/10000000000) (-20627669169/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-3591017617/1250000000) (-6002258493/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-52955760243/2500000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-16855097631/2500000000) := iadd (-52955760243/2500000000) (-16855097631/2500000000) (iadd (-45773725009/2500000000) (-5426419569/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (128031157713/10000000000) (65701924907/2500000000) hT hS11 (by norm_num)
  have f2 := imul_nx (173682841/2500000000) (435193423/1250000000) hM hI11 (by norm_num)
  have f3 := icmul (-6121438367/10000000000) (266893121/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (15535339651/1250000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (268234406631/10000000000) := isub (15535339651/1250000000) (268234406631/10000000000) (isub (124549610329/10000000000) (32764121033/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (409244897/5000000000) (228519303/2000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-12444355493/10000000000) (67821333/1250000000) hT hi11 (by norm_num)
  have hY := iadd (-11625865699/10000000000) (1685167179/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-58401829279/10000000000) (-48604504019/10000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (-2653767/2500000000) (243466299/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-29322647789/5000000000) (-48593888951/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2501673573321/5000000000) (-4961051384217/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (27835852581/10000000000) (55905124831/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1082818647459/10000000000) (1306698745277/10000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-1555544437/5000000000) (67821333/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (215941511717/2000000000) (1306834387943/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-365011433/250000000) (-3037781501/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (-6069813343/5000000000) (34804183167/1250000000) hw hi11 (by norm_num)
  have hZI := isub (-9157310083/312500000) (1516015921/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-102243010923/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-51707197159/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (146359707723/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (297602994297/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (51707197159/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (51707197159/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (146359707723/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (9/16) (5/8) (526671/23552) (4354485/16777216) (51707197159/10000000000) (146359707723/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (526671/23552) ≤ t) (h4 : t ≤ (264435/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (526671/23552) ≤ t ∧ t ≤ (264435/11776) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp69 rp70 h1 h2
  have hx2r : (182530259366098231197/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (18329237469160413879/1177600000000000000) := imul_nn (182530259366098231197/11776000000000000000) (18329237469160413879/1177600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (3076333/1048576) (3144467/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6075/2048) (34067/1048576) (by norm_num) hx2
  have hc2r : (-4951713491/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9784917109/10000000000) := cos_encl2 _ (6075/2048) (isub (-4951713491/5000000000) (-9784917109/10000000000) (imul_py (-9846770421/10000000000) (-984157367/1000000000) pt136.1 hd2.1 (by norm_num)) (imul_px (-56656561/10000000000) (56656561/10000000000) pt136.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (177881023/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4127577/20000000) := sin_encl2 _ (6075/2048) (iadd (177881023/1250000000) (4127577/20000000) (imul_nn (348591633/2000000000) (1743878519/10000000000) pt136.2 hd2.1 (by norm_num)) (imul_nx (-319909981/10000000000) (319909981/10000000000) pt136.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4951713491/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9784917109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (177881023/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4127577/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7002782027/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1325127487/2000000000) := imul_px (-7002782027/10000000000) (-1325127487/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (963585201/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (364829797/2500000000) := imul_nn (963585201/10000000000) (364829797/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (2997217973/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (674872513/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (963585201/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (364829797/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp72 rp73 h1 h2
  have hx3r : (289303616342315652219/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (58102308110837350113/2355200000000000000) := imul_nn (289303616342315652219/11776000000000000000) (58102308110837350113/2355200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2997703/524288) (3051577/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (11815/2048) (26937/524288) (by norm_num) hx3
  have hc3r : (2110745967/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4479910251/5000000000) := cos_encl2 _ (11815/2048) (isub (2110745967/2500000000) (4479910251/5000000000) (imul_nn (4347828033/5000000000) (544196769/625000000) pt137.1 hd3.1 (by norm_num)) (imul_nx (-126336099/5000000000) (126336099/5000000000) pt137.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2682620279/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4464033541/10000000000) := sin_encl2 _ (11815/2048) (iadd (-2682620279/5000000000) (-4464033541/10000000000) (imul_py (-2458941257/5000000000) (-982278317/2000000000) pt137.2 hd3.1 (by norm_num)) (imul_px (-111839511/2500000000) (111839511/2500000000) pt137.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2110745967/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4479910251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2682620279/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4464033541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2275543573/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (5172956289/10000000000) := imul_nn (2275543573/5000000000) (5172956289/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-619524797/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1203141329/5000000000) := imul_px (-619524797/2000000000) (-1203141329/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (7548305119/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4273659427/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-8336089/39062500) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-94696347/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp75 rp76 h1 h2
  have hx4r : (365060518732441364409/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3665847493829734593/117760000000000000) := imul_nn (365060518732441364409/11776000000000000000) (3665847493829734593/117760000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (3076089/524288) (3144199/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12149/2048) (34055/524288) (by norm_num) hx4
  have hc4r : (9146917633/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9613472409/10000000000) := cos_encl2 _ (12149/2048) (isub (9146917633/10000000000) (9613472409/10000000000) (imul_nn (937029053/1000000000) (1173762439/1250000000) pt138.1 hd4.1 (by norm_num)) (imul_nx (-223372897/10000000000) (223372897/10000000000) pt138.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4048831341/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564342699/2000000000) := sin_encl2 _ (12149/2048) (iadd (-4048831341/10000000000) (-564342699/2000000000) (imul_py (-1719449851/5000000000) (-1715822567/5000000000) pt138.2 hd4.1 (by norm_num)) (imul_px (-609931639/10000000000) (609931639/10000000000) pt138.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9146917633/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9613472409/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4048831341/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-564342699/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (524234861/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4806737351/10000000000) := imul_nn (524234861/1250000000) (4806737351/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1012208077/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1293760929/10000000000) := imul_px (-1012208077/5000000000) (-1293760929/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (11742184007/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2670811241/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2079227469/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2240724399/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp78 rp79 h1 h2
  have hx5r : (847644274779088497057/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (8511834287494931613/235520000000000000) := imul_nn (847644274779088497057/23552000000000000000) (8511834287494931613/235520000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4796341/1048576) (4954187/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (4761/1024) (78923/1048576) (by norm_num) hx5
  have hc5r : (-1380509407/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (123625997/10000000000) := cos_encl2 _ (4761/1024) (isub (-1380509407/10000000000) (123625997/10000000000) (imul_py (-314666507/5000000000) (-156887599/2500000000) pt139.1 hd5.1 (by norm_num)) (imul_nx (-751176393/10000000000) (751176393/10000000000) pt139.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-10027545259/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2476135027/2500000000) := sin_encl2 _ (4761/1024) (iadd (-10027545259/10000000000) (-2476135027/2500000000) (imul_py (-1247522169/1250000000) (-1990381603/2000000000) pt139.2 hd5.1 (by norm_num)) (imul_nx (-47367907/10000000000) (47367907/10000000000) pt139.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1380509407/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (123625997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-10027545259/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2476135027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-123476563/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (55287249/10000000000) := imul_px (-123476563/2000000000) (55287249/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-4484456309/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-4005562411/10000000000) := imul_px (-4484456309/10000000000) (-4005562411/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1390600149/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6704671727/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-8642911247/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-624628681/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp81 rp82 h1 h2
  have hx6r : (943667751417317044191/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (18952156609822242843/471040000000000000) := imul_nn (943667751417317044191/23552000000000000000) (18952156609822242843/471040000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (2483341/1048576) (2659187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2511/1024) (87923/1048576) (by norm_num) hx6
  have hc6r : (-1031171633/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7155495553/10000000000) := cos_encl2 _ (2511/1024) (isub (-1031171633/1250000000) (-7155495553/10000000000) (imul_py (-771599673/1000000000) (-7688871887/10000000000) pt140.1 hd6.1 (by norm_num)) (imul_px (-266688167/5000000000) (266688167/5000000000) pt140.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (177866781/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7008069987/10000000000) := sin_encl2 _ (2511/1024) (iadd (177866781/312500000) (7008069987/10000000000) (imul_nn (31693613/50000000) (6361084379/10000000000) pt140.2 hd6.1 (by norm_num)) (imul_nx (-80873201/1250000000) (80873201/1250000000) pt140.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1031171633/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7155495553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (177866781/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (7008069987/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3367793557/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2611737179/10000000000) := imul_px (-3367793557/10000000000) (-2611737179/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2077469129/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (715258383/2500000000) := imul_nn (2077469129/10000000000) (715258383/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1551401527/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (431904251/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3282721059/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1692626639/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp84 rp85 h1 h2
  have hx7r : (1024854444112618842309/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (25728337513283865237/588800000000000000) := imul_nn (1024854444112618842309/23552000000000000000) (25728337513283865237/588800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (3048933/524288) (3144219/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (189/32) (47643/524288) (by norm_num) hx7
  have hc7r : (8925106147/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (602027787/625000000) := cos_encl2 _ (189/32) (isub (8925106147/10000000000) (602027787/625000000) (imul_nn (9259580439/10000000000) (92979703/100000000) pt141.1 hd7.1 (by norm_num)) (imul_nx (-83618573/2500000000) (83618573/2500000000) pt141.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-4525650001/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2820606059/10000000000) := sin_encl2 _ (189/32) (iadd (-4525650001/10000000000) (-2820606059/10000000000) (imul_py (-1840363301/5000000000) (-1832764729/5000000000) pt141.2 hd7.1 (by norm_num)) (imul_px (-844923399/10000000000) (844923399/10000000000) pt141.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (8925106147/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (602027787/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-4525650001/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2820606059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1493535601/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (182036161/500000000) := imul_nn (1493535601/5000000000) (182036161/500000000) hp7 hc7 (by norm_num)
  have hi7 : (-427633891/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-472002853/5000000000) := imul_px (-427633891/2500000000) (-472002853/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (10744078837/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2887665899/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4137988841/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-541157373/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp87 rp88 h1 h2
  have hx8r : (1095181556197568468571/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (109975424814868608849/2355200000000000000) := imul_nn (1095181556197568468571/23552000000000000000) (109975424814868608849/2355200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (2640343/1048576) (2844201/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1339/512) (101929/1048576) (by norm_num) hx8
  have hc8r : (-2283695029/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-126831501/156250000) := cos_encl2 _ (1339/512) (isub (-2283695029/2500000000) (-126831501/156250000) (imul_py (-540401473/625000000) (-2151393153/2500000000) pt142.1 hd8.1 (by norm_num)) (imul_px (-122089137/2500000000) (122089137/2500000000) pt142.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2079824789/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2932186213/5000000000) := sin_encl2 _ (1339/512) (iadd (2079824789/5000000000) (2932186213/5000000000) (imul_nn (2500071537/5000000000) (502387893/1000000000) pt142.2 hd8.1 (by norm_num)) (imul_nx (-105061687/1250000000) (105061687/1250000000) pt142.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2283695029/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-126831501/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2079824789/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2932186213/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3229633789/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1260052993/5000000000) := imul_px (-3229633789/10000000000) (-1260052993/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (322855697/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1036684797/5000000000) := imul_nn (322855697/2500000000) (1036684797/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (939305631/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11918223509/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-3492277447/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-225588939/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp90 rp91 h1 h2
  have hx9r : (289303616342437839891/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (116204616221627789457/2355200000000000000) := imul_nn (289303616342437839891/5888000000000000000) (116204616221627789457/2355200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2701207/524288) (2808937/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5381/1024) (53865/524288) (by norm_num) hx9
  have hc9r : (2127801139/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (151065447/250000000) := cos_encl2 _ (5381/1024) (isub (2127801139/5000000000) (151065447/250000000) (imul_nn (1283871609/2500000000) (2581366861/5000000000) pt143.1 hd9.1 (by norm_num)) (imul_nx (-439942079/5000000000) (439942079/5000000000) pt143.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9094654293/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1597724657/2000000000) := sin_encl2 _ (5381/1024) (iadd (-9094654293/10000000000) (-1597724657/2000000000) (imul_py (-2141059617/2500000000) (-851903911/1000000000) pt143.2 hd9.1 (by norm_num)) (imul_px (-21216633/400000000) (21216633/400000000) pt143.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2127801139/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (151065447/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9094654293/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1597724657/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (123651493/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2014206921/10000000000) := imul_nn (123651493/1000000000) (2014206921/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3031552877/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-232118777/1000000000) := imul_px (-3031552877/10000000000) (-232118777/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (4375479989/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1393243043/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-10016107771/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-114426929/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp93 rp94 h1 h2
  have hx10r : (121270479351177423681/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2647322126374419261/51200000000000000) := imul_nn (121270479351177423681/2355200000000000000) (2647322126374419261/51200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (642253/524288) (754995/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (2729/2048) (56371/524288) (by norm_num) hx10
  have hc10r : (650914267/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (851274449/2500000000) := cos_encl2 _ (2729/2048) (isub (650914267/5000000000) (851274449/2500000000) (imul_nn (93865669/400000000) (472056921/2000000000) pt144.1 hd10.1 (by norm_num)) (imul_px (-1044813191/10000000000) (1044813191/10000000000) pt144.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (235187923/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4985618611/5000000000) := sin_encl2 _ (2729/2048) (iadd (235187923/250000000) (4985618611/5000000000) (imul_nn (4830646357/5000000000) (2429365357/2500000000) pt144.2 hd10.1 (by norm_num)) (imul_px (-126887897/5000000000) (126887897/5000000000) pt144.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (650914267/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (851274449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (235187923/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4985618611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (178247533/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (107678697/1000000000) := imul_nn (178247533/5000000000) (107678697/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (51523427/200000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (197073971/625000000) := imul_nn (51523427/200000000) (197073971/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2276863761/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (75046087/50000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7439936421/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-177986703/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp96 rp97 h1 h2
  have hx11r : (631450950609748681107/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (126817487292534622281/2355200000000000000) := imul_nn (631450950609748681107/11776000000000000000) (126817487292534622281/2355200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (439911/131072) (469273/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (7103/2048) (14681/131072) (by norm_num) hx11
  have hc11r : (-9830584347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2263083531/2500000000) := cos_encl2 _ (7103/2048) (isub (-9830584347/10000000000) (-2263083531/2500000000) (imul_py (-2367791149/2500000000) (-75294031/80000000) pt145.1 hd11.1 (by norm_num)) (imul_nx (-359419751/10000000000) (359419751/10000000000) pt145.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-2134869191/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2127933451/10000000000) := sin_encl2 _ (7103/2048) (iadd (-2134869191/5000000000) (-2127933451/10000000000) (imul_py (-401112539/1250000000) (-3188771521/10000000000) pt145.2 hd11.1 (by norm_num)) (imul_nx (-106083807/1000000000) (106083807/1000000000) pt145.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-9830584347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2263083531/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-2134869191/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2127933451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-185252119/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2349508279/10000000000) := imul_px (-185252119/625000000) (-2349508279/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-643687541/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-13807481/250000000) := imul_px (-643687541/5000000000) (-13807481/250000000) hp11 hs11 (by norm_num)
  have hS11 : (307171057/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (12659709121/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-8727311503/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-61756027/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12r : (1308728270150002257273/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (131419257987385184091/2355200000000000000) := imul_nn (1308728270150002257273/23552000000000000000) (131419257987385184091/2355200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (1389833/262144) (1450743/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (1387/256) (30455/262144) (by norm_num) hx12
  have hc12r : (2778306311/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (7369130609/10000000000) := cos_encl2 _ (1387/256) (isub (2778306311/5000000000) (7369130609/10000000000) (imul_nn (201280951/312500000) (6484752799/10000000000) pt146.1 hd12.1 (by norm_num)) (imul_nx (-88437781/1000000000) (88437781/1000000000) pt146.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-8365733701/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3403804281/5000000000) := sin_encl2 _ (1387/256) (iadd (-8365733701/10000000000) (-3403804281/5000000000) (imul_py (-1522471427/2000000000) (-945123141/1250000000) pt146.2 hd12.1 (by norm_num)) (imul_px (-376688283/5000000000) (376688283/5000000000) pt146.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (2778306311/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (7369130609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-8365733701/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3403804281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (1373315837/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (42545721/200000000) := imul_nn (1373315837/10000000000) (42545721/200000000) hp12 hc12 (by norm_num)
  have hi12 : (-482996151/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-336499853/2000000000) := imul_px (-482996151/2000000000) (-336499853/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (7516736977/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (14786995171/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5571146129/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-3658692129/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-3696748793/5000000000) (-3288572427/10000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-250204827891/10000000000) (-40907928037/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (4119947511/2500000000) (127637163/50000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-241118535433/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-59576995901/10000000000) := iadd (-241118535433/10000000000) (-59576995901/10000000000) (iadd (-257598325477/10000000000) (-85104428501/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (33617929521/2000000000) (83012038639/2500000000) hT hS12 (by norm_num)
  have f2 := imul_nx (800338903/5000000000) (5571146129/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (-1448988453/500000000) (-1009499559/500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (11419280791/625000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (35942724581/1000000000) := isub (11419280791/625000000) (35942724581/1000000000) (isub (40629625369/2500000000) (1321789907/40000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-42545721/400000000) (-300412839/5000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-5422940183/1000000000) (-18812066287/5000000000) hT hi12 (by norm_num)
  have hY := iadd (-11058608971/2000000000) (-9556239563/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (30710157319/10000000000) (47769097031/10000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (184023357/2500000000) (603745189/5000000000) hM hi12 (by norm_num)
  have hYI := isub (29502666941/10000000000) (47033003603/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2522635192619/5000000000) (-5002800271641/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (28069272249/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-10732733309/100000000) (-687042484239/10000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-6778675229/10000000000) (0) hwi hi12 (by norm_num)
  have hZ := iadd (-1080052006129/10000000000) (-687042484239/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (5971137129/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (841720777997/10000000000) (1218423088413/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-1218423088413/10000000000) (-208937410217/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-229506417461/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-7340320367/2000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (75365359703/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (33887209539/1000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7340320367/2000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (7340320367/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (75365359703/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (1/2) (9/16) (264435/11776) (151349/524288) (7340320367/2000000000) (75365359703/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

end RB2_H2_c13
end EM

#print axioms EM.RB2_H2_c13.tile0
#print axioms EM.RB2_H2_c13.tile1
#print axioms EM.RB2_H2_c13.tile2
#print axioms EM.RB2_H2_c13.tile3
#print axioms EM.RB2_H2_c13.tile4
#print axioms EM.RB2_H2_c13.tile5
#print axioms EM.RB2_H2_c13.tile6
#print axioms EM.RB2_H2_c13.tile7
