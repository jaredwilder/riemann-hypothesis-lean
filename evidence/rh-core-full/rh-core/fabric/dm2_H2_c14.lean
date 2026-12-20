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
namespace RB2_H2_c14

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

theorem pt0 : ((-9846770421/10000000000) ≤ Real.cos (6075/2048) ∧ Real.cos (6075/2048) ≤ (-492338521/500000000)) ∧ ((871939259/5000000000) ≤ Real.sin (6075/2048) ∧ Real.sin (6075/2048) ≤ (1743878519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((8707148303/10000000000) ≤ Real.cos (11815/2048) ∧ Real.cos (11815/2048) ≤ (544196769/625000000)) ∧ ((-2458941257/5000000000) ≤ Real.sin (11815/2048) ∧ Real.sin (11815/2048) ≤ (-4917882513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9390099511/10000000000) ≤ Real.cos (12149/2048) ∧ Real.cos (12149/2048) ≤ (1173762439/1250000000)) ∧ ((-1719449851/5000000000) ≤ Real.sin (12149/2048) ∧ Real.sin (12149/2048) ≤ (-3438899701/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-314666507/5000000000) ≤ Real.cos (4761/1024) ∧ Real.cos (4761/1024) ≤ (-629333013/10000000000)) ∧ ((-1247522169/1250000000) ≤ Real.sin (4761/1024) ∧ Real.sin (4761/1024) ≤ (-9980177351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-771599673/1000000000) ≤ Real.cos (2511/1024) ∧ Real.cos (2511/1024) ≤ (-7715996729/10000000000)) ∧ ((3180542189/5000000000) ≤ Real.sin (2511/1024) ∧ Real.sin (2511/1024) ≤ (6361084379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((9297970299/10000000000) ≤ Real.cos (189/32) ∧ Real.cos (189/32) ≤ (92979703/100000000)) ∧ ((-1840363301/5000000000) ≤ Real.sin (189/32) ∧ Real.sin (189/32) ≤ (-3680726601/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-540401473/625000000) ≤ Real.cos (1339/512) ∧ Real.cos (1339/512) ≤ (-8646423567/10000000000)) ∧ ((5023878929/10000000000) ≤ Real.sin (1339/512) ∧ Real.sin (1339/512) ≤ (502387893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5162733721/10000000000) ≤ Real.cos (5381/1024) ∧ Real.cos (5381/1024) ≤ (2581366861/5000000000)) ∧ ((-2141059617/2500000000) ≤ Real.sin (5381/1024) ∧ Real.sin (5381/1024) ≤ (-8564238467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((590071151/2500000000) ≤ Real.cos (2729/2048) ∧ Real.cos (2729/2048) ≤ (472056921/2000000000)) ∧ ((9717461427/10000000000) ≤ Real.sin (2729/2048) ∧ Real.sin (2729/2048) ≤ (2429365357/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-9712843563/10000000000) ≤ Real.cos (2971/1024) ∧ Real.cos (2971/1024) ≤ (-4856421781/5000000000)) ∧ ((2379216241/10000000000) ≤ Real.sin (2971/1024) ∧ Real.sin (2971/1024) ≤ (1189608121/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((4079010971/5000000000) ≤ Real.cos (11605/2048) ∧ Real.cos (11605/2048) ≤ (8158021943/10000000000)) ∧ ((-2891655149/5000000000) ≤ Real.sin (11605/2048) ∧ Real.sin (11605/2048) ≤ (-5783310297/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((1773573203/2000000000) ≤ Real.cos (2971/512) ∧ Real.cos (2971/512) ≤ (277120813/312500000)) ∧ ((-577723879/1250000000) ≤ Real.sin (2971/512) ∧ Real.sin (2971/512) ≤ (-4621791031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-52818271/250000000) ≤ Real.cos (9215/2048) ∧ Real.cos (9215/2048) ≤ (-2112730839/10000000000)) ∧ ((-610891921/625000000) ≤ Real.sin (9215/2048) ∧ Real.sin (9215/2048) ≤ (-1954854147/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-81845623/125000000) ≤ Real.cos (4679/2048) ∧ Real.cos (4679/2048) ≤ (-6547649839/10000000000)) ∧ ((1511665063/2000000000) ≤ Real.sin (4679/2048) ∧ Real.sin (4679/2048) ≤ (1889581329/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1060013371/1250000000) ≤ Real.cos (2931/512) ∧ Real.cos (2931/512) ≤ (8480106969/10000000000)) ∧ ((-529979111/1000000000) ≤ Real.sin (2931/512) ∧ Real.sin (2931/512) ≤ (-5299791109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 6 8 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 5 8 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-751669923/1000000000) ≤ Real.cos (4959/2048) ∧ Real.cos (4959/2048) ≤ (-7516699229/10000000000)) ∧ ((6595394809/10000000000) ≤ Real.sin (4959/2048) ∧ Real.sin (4959/2048) ≤ (659539481/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 6 8 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 5 8 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((331049627/1000000000) ≤ Real.cos (5171/1024) ∧ Real.cos (5171/1024) ≤ (3310496271/10000000000)) ∧ ((-1179516681/1250000000) ≤ Real.sin (5171/1024) ∧ Real.sin (5171/1024) ≤ (-9436133447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 6 8 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 5 8 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((4377732979/10000000000) ≤ Real.cos (2289/2048) ∧ Real.cos (2289/2048) ≤ (218886649/500000000)) ∧ ((4495426953/5000000000) ≤ Real.sin (2289/2048) ∧ Real.sin (2289/2048) ≤ (8990853907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 6 8 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 5 8 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9946964599/10000000000) ≤ Real.cos (6645/2048) ∧ Real.cos (6645/2048) ≤ (-4973482299/5000000000)) ∧ ((-1028540359/10000000000) ≤ Real.sin (6645/2048) ∧ Real.sin (6645/2048) ≤ (-514270179/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 6 8 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 5 8 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-9938645363/10000000000) ≤ Real.cos (6207/2048) ∧ Real.cos (6207/2048) ≤ (-4969322681/5000000000)) ∧ ((221208351/2000000000) ≤ Real.sin (6207/2048) ∧ Real.sin (6207/2048) ≤ (276510439/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((2291201409/2500000000) ≤ Real.cos (12025/2048) ∧ Real.cos (12025/2048) ≤ (9164805637/10000000000)) ∧ ((-62512377/156250000) ≤ Real.sin (12025/2048) ∧ Real.sin (12025/2048) ≤ (-4000792127/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((1951281331/2000000000) ≤ Real.cos (12415/2048) ∧ Real.cos (12415/2048) ≤ (76221927/78125000)) ∧ ((-438749549/2000000000) ≤ Real.sin (12415/2048) ∧ Real.sin (12415/2048) ≤ (-68554617/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((873044183/10000000000) ≤ Real.cos (4915/1024) ∧ Real.cos (4915/1024) ≤ (109130523/1250000000)) ∧ ((-1992363359/2000000000) ≤ Real.sin (4915/1024) ∧ Real.sin (4915/1024) ≤ (-4980908397/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-4332991039/5000000000) ≤ Real.cos (1341/512) ∧ Real.cos (1341/512) ≤ (-8665982077/10000000000)) ∧ ((2495032797/5000000000) ≤ Real.sin (1341/512) ∧ Real.sin (1341/512) ≤ (998013119/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((4904952637/5000000000) ≤ Real.cos (3117/512) ∧ Real.cos (3117/512) ≤ (392396211/400000000)) ∧ ((-1940556239/10000000000) ≤ Real.sin (3117/512) ∧ Real.sin (3117/512) ≤ (-970278119/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-9453850839/10000000000) ≤ Real.cos (2877/1024) ∧ Real.cos (2877/1024) ≤ (-4726925419/5000000000)) ∧ ((3259555847/10000000000) ≤ Real.sin (2877/1024) ∧ Real.sin (2877/1024) ≤ (407444481/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((1359720361/2000000000) ≤ Real.cos (5591/1024) ∧ Real.cos (5591/1024) ≤ (3399300903/5000000000)) ∧ ((-3666708793/5000000000) ≤ Real.sin (5591/1024) ∧ Real.sin (5591/1024) ≤ (-1466683517/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((23430901/1000000000) ≤ Real.cos (3169/2048) ∧ Real.cos (3169/2048) ≤ (234309011/10000000000)) ∧ ((9997254587/10000000000) ≤ Real.sin (3169/2048) ∧ Real.sin (3169/2048) ≤ (2499313647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 9 16 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 8 16 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-681689/800000) ≤ Real.cos (3781/1024) ∧ Real.cos (3781/1024) ≤ (-8521112499/10000000000)) ∧ ((-1308401739/2500000000) ≤ Real.sin (3781/1024) ∧ Real.sin (3781/1024) ≤ (-1046721391/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 9 16 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 8 16 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-2497368151/2500000000) ≤ Real.cos (1585/512) ∧ Real.cos (1585/512) ≤ (-9989472603/10000000000)) ∧ ((229367121/5000000000) ≤ Real.sin (1585/512) ∧ Real.sin (1585/512) ≤ (458734243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 5 8 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 4 8 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((4763093113/5000000000) ≤ Real.cos (12235/2048) ∧ Real.cos (12235/2048) ≤ (9526186227/10000000000)) ∧ ((-3041673221/10000000000) ≤ Real.sin (12235/2048) ∧ Real.sin (12235/2048) ≤ (-152083661/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 5 8 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 4 8 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((9957912579/10000000000) ≤ Real.cos (1585/256) ∧ Real.cos (1585/256) ≤ (497895629/500000000)) ∧ ((-916502629/10000000000) ≤ Real.sin (1585/256) ∧ Real.sin (1585/256) ≤ (-229125657/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 5 8 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 4 8 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((294464079/1250000000) ≤ Real.cos (5069/1024) ∧ Real.cos (5069/1024) ≤ (2355712633/10000000000)) ∧ ((-485928539/500000000) ≤ Real.sin (5069/1024) ∧ Real.sin (5069/1024) ≤ (-9718570779/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 5 8 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 4 8 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-468828187/500000000) ≤ Real.cos (5707/2048) ∧ Real.cos (5707/2048) ≤ (-9376563739/10000000000)) ∧ ((1737818491/5000000000) ≤ Real.sin (5707/2048) ∧ Real.sin (5707/2048) ≤ (3475636983/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 5 8 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 4 8 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((1249883481/1250000000) ≤ Real.cos (1605/256) ∧ Real.cos (1605/256) ≤ (9999067849/10000000000)) ∧ ((-13653633/1000000000) ≤ Real.sin (1605/256) ∧ Real.sin (1605/256) ≤ (-136536329/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 5 8 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 4 8 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-4952680961/5000000000) ≤ Real.cos (769/256) ∧ Real.cos (769/256) ≤ (-9905361921/10000000000)) ∧ ((137251783/1000000000) ≤ Real.sin (769/256) ∧ Real.sin (769/256) ≤ (1372517831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 5 8 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 4 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((4074770773/5000000000) ≤ Real.cos (5801/1024) ∧ Real.cos (5801/1024) ≤ (8149541547/10000000000)) ∧ ((-1448813579/2500000000) ≤ Real.sin (5801/1024) ∧ Real.sin (5801/1024) ≤ (-1159050863/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 5 8 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 4 8 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-953616827/5000000000) ≤ Real.cos (1805/1024) ∧ Real.cos (1805/1024) ≤ (-1907233653/10000000000)) ∧ ((9816438243/10000000000) ≤ Real.sin (1805/1024) ∧ Real.sin (1805/1024) ≤ (2454109561/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 5 8 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 4 8 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-7148246713/10000000000) ≤ Real.cos (2005/512) ∧ Real.cos (2005/512) ≤ (-893530839/1250000000)) ∧ ((-874129647/1250000000) ≤ Real.sin (2005/512) ∧ Real.sin (2005/512) ≤ (-279721487/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 5 8 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 4 8 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((9207253289/10000000000) ≤ Real.cos (12047/2048) ∧ Real.cos (12047/2048) ≤ (920725329/1000000000)) ∧ ((-3902113129/10000000000) ≤ Real.sin (12047/2048) ∧ Real.sin (12047/2048) ≤ (-487764141/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 5 8 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 4 8 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((324719139/2000000000) ≤ Real.cos (2883/2048) ∧ Real.cos (2883/2048) ≤ (101474731/625000000)) ∧ ((4933658303/5000000000) ≤ Real.sin (2883/2048) ∧ Real.sin (2883/2048) ≤ (9867316607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 5 8 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 4 8 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-4984752447/5000000000) ≤ Real.cos (3137/1024) ∧ Real.cos (3137/1024) ≤ (-9969504893/10000000000)) ∧ ((97545837/1250000000) ≤ Real.sin (3137/1024) ∧ Real.sin (3137/1024) ≤ (780366697/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((9357792019/10000000000) ≤ Real.cos (6065/1024) ∧ Real.cos (6065/1024) ≤ (467889601/500000000)) ∧ ((-3525865643/10000000000) ≤ Real.sin (6065/1024) ∧ Real.sin (6065/1024) ≤ (-1762932821/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((9877444633/10000000000) ≤ Real.cos (12547/2048) ∧ Real.cos (12547/2048) ≤ (4938722317/5000000000)) ∧ ((-1560797077/10000000000) ≤ Real.sin (12547/2048) ∧ Real.sin (12547/2048) ≤ (-390199269/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((202369163/1250000000) ≤ Real.cos (39/8) ∧ Real.cos (39/8) ≤ (323790661/2000000000)) ∧ ((-4934039679/5000000000) ≤ Real.sin (39/8) ∧ Real.sin (39/8) ≤ (-9868079357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-2263508219/2500000000) ≤ Real.cos (173/64) ∧ Real.cos (173/64) ≤ (-72432263/80000000)) ∧ ((169821029/400000000) ≤ Real.sin (173/64) ∧ Real.sin (173/64) ≤ (2122762863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((9945475151/10000000000) ≤ Real.cos (6327/1024) ∧ Real.cos (6327/1024) ≤ (621592197/625000000)) ∧ ((-104284419/1000000000) ≤ Real.sin (6327/1024) ∧ Real.sin (6327/1024) ≤ (-1042844189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-4862741197/5000000000) ≤ Real.cos (5953/2048) ∧ Real.cos (5953/2048) ≤ (-9725482393/10000000000)) ∧ ((116350679/500000000) ≤ Real.sin (5953/2048) ∧ Real.sin (5953/2048) ≤ (2327013581/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((1502707343/2000000000) ≤ Real.cos (89/16) ∧ Real.cos (89/16) ≤ (1878384179/2500000000)) ∧ ((-131979947/200000000) ≤ Real.sin (89/16) ∧ Real.sin (89/16) ≤ (-6598997349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-838901197/10000000000) ≤ Real.cos (3389/2048) ∧ Real.cos (3389/2048) ≤ (-209725299/2500000000)) ∧ ((9964750111/10000000000) ≤ Real.sin (3389/2048) ∧ Real.sin (3389/2048) ≤ (311398441/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-4892230523/5000000000) ≤ Real.cos (751/256) ∧ Real.cos (751/256) ≤ (-1956892209/2000000000)) ∧ ((258127937/1250000000) ≤ Real.sin (751/256) ∧ Real.sin (751/256) ≤ (2065023497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((1055460009/1250000000) ≤ Real.cos (5855/1024) ∧ Real.cos (5855/1024) ≤ (8443680073/10000000000)) ∧ ((-5357636311/10000000000) ≤ Real.sin (5855/1024) ∧ Real.sin (5855/1024) ≤ (-535763631/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 4 4 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 3 4 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((9149107659/10000000000) ≤ Real.cos (12017/2048) ∧ Real.cos (12017/2048) ≤ (457455383/500000000)) ∧ ((-31535637/78125000) ≤ Real.sin (12017/2048) ∧ Real.sin (12017/2048) ≤ (-807312307/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 4 4 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 3 4 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-27546203/200000000) ≤ Real.cos (1171/256) ∧ Real.cos (1171/256) ≤ (-1377310149/10000000000)) ∧ ((-4952348351/5000000000) ≤ Real.sin (1171/256) ∧ Real.sin (1171/256) ≤ (-9904696701/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 4 4 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 3 4 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-7155196917/10000000000) ≤ Real.cos (2425/1024) ∧ Real.cos (2425/1024) ≤ (-1788799229/2500000000)) ∧ ((6985925643/10000000000) ≤ Real.sin (2425/1024) ∧ Real.sin (2425/1024) ≤ (1746481411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 4 4 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 3 4 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((2231456227/2500000000) ≤ Real.cos (5955/1024) ∧ Real.cos (5955/1024) ≤ (8925824909/10000000000)) ∧ ((-4508841281/10000000000) ≤ Real.sin (5955/1024) ∧ Real.sin (5955/1024) ≤ (-14090129/31250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 4 4 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 3 4 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-1014780659/1250000000) ≤ Real.cos (5157/2048) ∧ Real.cos (5157/2048) ≤ (-8118245271/10000000000)) ∧ ((5839014789/10000000000) ≤ Real.sin (5157/2048) ∧ Real.sin (5157/2048) ≤ (583901479/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 8 (by norm_num) (1) 4 4 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 3 4 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((4258985423/10000000000) ≤ Real.cos (1319/256) ∧ Real.cos (1319/256) ≤ (266186589/625000000)) ∧ ((-4523854639/5000000000) ≤ Real.sin (1319/256) ∧ Real.sin (1319/256) ≤ (-9047709277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 9 (by norm_num) (1) 4 4 (1864133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 3 4 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((3388540963/10000000000) ≤ Real.cos (2509/2048) ∧ Real.cos (2509/2048) ≤ (847135241/2500000000)) ∧ ((2352097337/2500000000) ≤ Real.sin (2509/2048) ∧ Real.sin (2509/2048) ≤ (9408389349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (1677719/16777216) ≤ (((10:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 10 (by norm_num) (1) 4 4 (1677719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 3 4 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((-1954015637/2000000000) ≤ Real.cos (3437/1024) ∧ Real.cos (3437/1024) ≤ (-1221259773/1250000000)) ∧ ((-2132034773/10000000000) ≤ Real.sin (3437/1024) ∧ Real.sin (3437/1024) ≤ (-533008693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (1525199/16777216) ≤ (((11:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 11 (by norm_num) (1) 4 4 (1525199/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((11:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (2777639/16777216) :=
  rpow_hi 11 (by norm_num) (3/4) 3 4 (2777639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (526671/23552) ≤ t) (h4 : t ≤ (264435/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (526671/23552) ≤ t ∧ t ≤ (264435/11776) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (182530259366098231197/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (18329237469160413879/1177600000000000000) := imul_nn (182530259366098231197/11776000000000000000) (18329237469160413879/1177600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (3076333/1048576) (3144467/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6075/2048) (34067/1048576) (by norm_num) hx2
  have hc2r : (-4951713491/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9784917109/10000000000) := cos_encl2 _ (6075/2048) (isub (-4951713491/5000000000) (-9784917109/10000000000) (imul_py (-9846770421/10000000000) (-984157367/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-56656561/10000000000) (56656561/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (177881023/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4127577/20000000) := sin_encl2 _ (6075/2048) (iadd (177881023/1250000000) (4127577/20000000) (imul_nn (348591633/2000000000) (1743878519/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-319909981/10000000000) (319909981/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4951713491/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9784917109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (177881023/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4127577/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6705886693/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6344732219/10000000000) := imul_px (-6705886693/10000000000) (-6344732219/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (23068309/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1397448769/10000000000) := imul_nn (23068309/250000000) (1397448769/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3294113307/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3655267781/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (23068309/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1397448769/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (289303616342315652219/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (58102308110837350113/2355200000000000000) := imul_nn (289303616342315652219/11776000000000000000) (58102308110837350113/2355200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2997703/524288) (3051577/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (11815/2048) (26937/524288) (by norm_num) hx3
  have hc3r : (2110745967/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4479910251/5000000000) := cos_encl2 _ (11815/2048) (isub (2110745967/2500000000) (4479910251/5000000000) (imul_nn (4347828033/5000000000) (544196769/625000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-126336099/5000000000) (126336099/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2682620279/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4464033541/10000000000) := sin_encl2 _ (11815/2048) (iadd (-2682620279/5000000000) (-4464033541/10000000000) (imul_py (-2458941257/5000000000) (-982278317/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-111839511/2500000000) (111839511/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2110745967/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4479910251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2682620279/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4464033541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2124540559/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4829684281/10000000000) := imul_nn (2124540559/5000000000) (4829684281/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1446034437/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2246603917/10000000000) := imul_px (-1446034437/5000000000) (-2246603917/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (301727777/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4242476031/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-984668257/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-212288787/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (365060518732441364409/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3665847493829734593/117760000000000000) := imul_nn (365060518732441364409/11776000000000000000) (3665847493829734593/117760000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (3076089/524288) (3144199/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12149/2048) (34055/524288) (by norm_num) hx4
  have hc4r : (9146917633/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9613472409/10000000000) := cos_encl2 _ (12149/2048) (isub (9146917633/10000000000) (9613472409/10000000000) (imul_nn (937029053/1000000000) (1173762439/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-223372897/10000000000) (223372897/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4048831341/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564342699/2000000000) := sin_encl2 _ (12149/2048) (iadd (-4048831341/10000000000) (-564342699/2000000000) (imul_py (-1719449851/5000000000) (-1715822567/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-609931639/10000000000) (609931639/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9146917633/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9613472409/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4048831341/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-564342699/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3845803817/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2203898997/5000000000) := imul_nn (3845803817/10000000000) (2203898997/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-185639797/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-593191989/5000000000) := imul_px (-185639797/1000000000) (-593191989/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (5694499121/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1611593757/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-956433621/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1017769563/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (847644274779088497057/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (8511834287494931613/235520000000000000) := imul_nn (847644274779088497057/23552000000000000000) (8511834287494931613/235520000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4796341/1048576) (4954187/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (4761/1024) (78923/1048576) (by norm_num) hx5
  have hc5r : (-1380509407/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (123625997/10000000000) := cos_encl2 _ (4761/1024) (isub (-1380509407/10000000000) (123625997/10000000000) (imul_py (-314666507/5000000000) (-156887599/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-751176393/10000000000) (751176393/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-10027545259/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2476135027/2500000000) := sin_encl2 _ (4761/1024) (iadd (-10027545259/10000000000) (-2476135027/2500000000) (imul_py (-1247522169/1250000000) (-1990381603/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-47367907/10000000000) (47367907/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1380509407/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (123625997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-10027545259/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2476135027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-69787701/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (49996467/10000000000) := imul_px (-69787701/1250000000) (49996467/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-16221243/40000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-724449129/2000000000) := imul_px (-16221243/40000000) (-724449129/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (5415348317/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (12942746523/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3940522617/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5657784771/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (943667751417317044191/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (18952156609822242843/471040000000000000) := imul_nn (943667751417317044191/23552000000000000000) (18952156609822242843/471040000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (2483341/1048576) (2659187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2511/1024) (87923/1048576) (by norm_num) hx6
  have hc6r : (-1031171633/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7155495553/10000000000) := cos_encl2 _ (2511/1024) (isub (-1031171633/1250000000) (-7155495553/10000000000) (imul_py (-771599673/1000000000) (-7688871887/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-266688167/5000000000) (266688167/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (177866781/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7008069987/10000000000) := sin_encl2 _ (2511/1024) (iadd (177866781/312500000) (7008069987/10000000000) (imul_nn (31693613/50000000) (6361084379/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-80873201/1250000000) (80873201/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1031171633/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7155495553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (177866781/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (7008069987/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3011002071/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-583760881/2500000000) := imul_px (-3011002071/10000000000) (-583760881/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1857377103/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1278964661/5000000000) := imul_nn (1857377103/10000000000) (1278964661/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7819694563/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10607702999/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-6023668131/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3099855449/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1024854444112618842309/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (25728337513283865237/588800000000000000) := imul_nn (1024854444112618842309/23552000000000000000) (25728337513283865237/588800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (3048933/524288) (3144219/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (189/32) (47643/524288) (by norm_num) hx7
  have hc7r : (8925106147/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (602027787/625000000) := cos_encl2 _ (189/32) (isub (8925106147/10000000000) (602027787/625000000) (imul_nn (9259580439/10000000000) (92979703/100000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-83618573/2500000000) (83618573/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-4525650001/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2820606059/10000000000) := sin_encl2 _ (189/32) (iadd (-4525650001/10000000000) (-2820606059/10000000000) (imul_py (-1840363301/5000000000) (-1832764729/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-844923399/10000000000) (844923399/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (8925106147/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (602027787/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-4525650001/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2820606059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (516603/1953125) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1611903713/5000000000) := imul_nn (516603/1953125) (1611903713/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-378663587/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-835903087/10000000000) := imul_px (-378663587/2500000000) (-835903087/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10464701923/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (553260417/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7538322479/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-491969817/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (1095181556197568468571/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (109975424814868608849/2355200000000000000) := imul_nn (1095181556197568468571/23552000000000000000) (109975424814868608849/2355200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (2640343/1048576) (2844201/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1339/512) (101929/1048576) (by norm_num) hx8
  have hc8r : (-2283695029/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-126831501/156250000) := cos_encl2 _ (1339/512) (isub (-2283695029/2500000000) (-126831501/156250000) (imul_py (-540401473/625000000) (-2151393153/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-122089137/2500000000) (122089137/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2079824789/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2932186213/5000000000) := sin_encl2 _ (1339/512) (iadd (2079824789/5000000000) (2932186213/5000000000) (imul_nn (2500071537/5000000000) (502387893/1000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-105061687/1250000000) (105061687/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2283695029/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-126831501/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2079824789/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2932186213/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2836026043/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-276621287/1250000000) := imul_px (-2836026043/10000000000) (-276621287/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (1134031777/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1820680161/10000000000) := imul_nn (1134031777/10000000000) (1820680161/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (190716897/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11618540129/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-3202145351/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-16920627/80000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (289303616342437839891/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (116204616221627789457/2355200000000000000) := imul_nn (289303616342437839891/5888000000000000000) (116204616221627789457/2355200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2701207/524288) (2808937/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5381/1024) (53865/524288) (by norm_num) hx9
  have hc9r : (2127801139/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (151065447/250000000) := cos_encl2 _ (5381/1024) (isub (2127801139/5000000000) (151065447/250000000) (imul_nn (1283871609/2500000000) (2581366861/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-439942079/5000000000) (439942079/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9094654293/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1597724657/2000000000) := sin_encl2 _ (5381/1024) (iadd (-9094654293/10000000000) (-1597724657/2000000000) (imul_py (-2141059617/2500000000) (-851903911/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-21216633/400000000) (21216633/400000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2127801139/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (151065447/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9094654293/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1597724657/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1077852281/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (87787749/500000000) := imul_nn (1077852281/10000000000) (87787749/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-528512141/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2023345997/10000000000) := imul_px (-528512141/2000000000) (-2023345997/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (8706528161/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (13374295109/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9046851407/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1034606093/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (121270479351177423681/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2647322126374419261/51200000000000000) := imul_nn (121270479351177423681/2355200000000000000) (2647322126374419261/51200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (642253/524288) (754995/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (2729/2048) (56371/524288) (by norm_num) hx10
  have hc10r : (650914267/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (851274449/2500000000) := cos_encl2 _ (2729/2048) (isub (650914267/5000000000) (851274449/2500000000) (imul_nn (93865669/400000000) (472056921/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1044813191/10000000000) (1044813191/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (235187923/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4985618611/5000000000) := sin_encl2 _ (2729/2048) (iadd (235187923/250000000) (4985618611/5000000000) (imul_nn (4830646357/5000000000) (2429365357/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-126887897/5000000000) (126887897/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (650914267/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (851274449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (235187923/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4985618611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (308711971/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (932459119/10000000000) := imul_nn (308711971/10000000000) (932459119/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1115436103/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (341318063/1250000000) := imul_nn (1115436103/5000000000) (341318063/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2253810033/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3576688557/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6815979201/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-351969967/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-250368199/400000000) (-3380715049/10000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-38263915167/2500000000) (-15741539953/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (308711971/1000000000) (932459119/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-156227745933/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-5107840753/2000000000) := iadd (-156227745933/10000000000) (-5107840753/2000000000) (iadd (-159314865643/10000000000) (-6972758991/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (201599249981/10000000000) (321264143537/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (10559099/200000000) (2981990901/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (1115436103/500000000) (341318063/125000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (4282795351/250000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (298427466527/10000000000) := isub (4282795351/250000000) (298427466527/10000000000) (isub (4965431477/250000000) (320736188587/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-81590173/2000000000) (-115766989/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (24943437831/5000000000) (7664439707/1250000000) hT hi10 (by norm_num)
  have hY := iadd (49478924797/10000000000) (61199750667/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (690343251/1000000000) (10469379549/5000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-1194613221/10000000000) (-836577077/10000000000) hM hi10 (by norm_num)
  have hYI := isub (7740009587/10000000000) (22133372319/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2522596130119/5000000000) (-5002722146641/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5590512483/2000000000) (28069272249/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-470443553017/10000000000) (-6177600857/400000000) hw hr10 (by norm_num)
  have g2 := imul_nn (6235859457/10000000000) (3065775883/2000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-11605192339/250000000) (-13911114201/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (862929063/10000000000) (209387591/400000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-688806099891/5000000000) (-139505422391/1250000000) hw hi10 (by norm_num)
  have hZI := isub (1116906308191/10000000000) (1382846889557/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-95348009357/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-51437925679/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (331157579/19531250) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (153040592907/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (51437925679/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (51437925679/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (331157579/19531250)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (9/16) (5/8) (264435/11776) (1148577/4194304) (51437925679/10000000000) (331157579/19531250) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (65559/2944) ≤ t) (h4 : t ≤ (526671/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (65559/2944) ≤ t ∧ t ≤ (526671/23552) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (22721018005134199413/1472000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (182530259366577501807/11776000000000000000) := imul_nn (22721018005134199413/1472000000000000000) (182530259366577501807/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1504135/524288) (1538169/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2971/1024) (17017/524288) (by norm_num) hx2
  have hc2r : (-4895033311/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630504361/10000000000) := cos_encl2 _ (2971/1024) (isub (-4895033311/5000000000) (-9630504361/10000000000) (imul_py (-9712843563/10000000000) (-485386371/500000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-77223059/10000000000) (77223059/10000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2062709833/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1347234711/5000000000) := sin_encl2 _ (2971/1024) (iadd (2062709833/10000000000) (1347234711/5000000000) (imul_nn (2377963013/10000000000) (1189608121/5000000000) pt27.2 hd2.1 (by norm_num)) (imul_nx (-15762659/500000000) (15762659/500000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4895033311/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630504361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2062709833/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1347234711/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6348074183/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2863165411/5000000000) := imul_px (-6348074183/10000000000) (-2863165411/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1226494319/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (873573819/5000000000) := imul_nn (1226494319/10000000000) (873573819/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3651925817/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2136834589/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1226494319/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (873573819/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (36011961516365761251/1472000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (578607232685590372329/23552000000000000000) := imul_nn (36011961516365761251/1472000000000000000) (578607232685590372329/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (735981/131072) (749459/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (11605/2048) (6739/131072) (by norm_num) hx3
  have hc3r : (1962473333/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2113841973/2500000000) := cos_encl2 _ (11605/2048) (isub (1962473333/2500000000) (2113841973/2500000000) (imul_nn (8147239281/10000000000) (8158021943/10000000000) pt30.1 hd3.1 (by norm_num)) (imul_nx (-297345949/10000000000) (297345949/10000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-3101375417/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1071245163/2000000000) := sin_encl2 _ (11605/2048) (iadd (-3101375417/5000000000) (-1071245163/2000000000) (imul_py (-2891655149/5000000000) (-5775666351/10000000000) pt30.2 hd3.1 (by norm_num)) (imul_px (-52430067/1250000000) (52430067/1250000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1962473333/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2113841973/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-3101375417/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1071245163/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (860919779/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2127658059/5000000000) := imul_nn (860919779/2500000000) (2127658059/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3121646029/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2349729123/10000000000) := imul_px (-3121646029/10000000000) (-2349729123/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (7095604933/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (533061581/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-189515171/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-120516297/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (45442036010298883761/1472000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (36506051873292116169/1177600000000000000) := imul_nn (45442036010298883761/1472000000000000000) (36506051873292116169/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (6016541/1048576) (6152675/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2971/512) (68067/1048576) (by norm_num) hx4
  have hc4r : (8549164543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167883803/10000000000) := cos_encl2 _ (2971/512) (isub (8549164543/10000000000) (9167883803/10000000000) (imul_nn (884918233/1000000000) (277120813/312500000) pt33.1 hd4.1 (by norm_num)) (imul_nx (-300017787/10000000000) (300017787/10000000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5197437467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1009101739/2500000000) := sin_encl2 _ (2971/512) (iadd (-5197437467/10000000000) (-1009101739/2500000000) (imul_py (-577723879/1250000000) (-4612053391/10000000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-115129287/2000000000) (115129287/2000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8549164543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9167883803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5197437467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1009101739/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (604516957/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (481827717/1250000000) := imul_nn (604516957/2000000000) (481827717/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-1092627037/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1427084739/10000000000) := imul_px (-1092627037/5000000000) (-1427084739/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (5059094859/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1547950879/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-510050723/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-126854139/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (105513140101205995353/2944000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (84764427478004861829/2355200000000000000) := imul_nn (105513140101205995353/2944000000000000000) (84764427478004861829/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4639037/1048576) (4797123/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (9215/2048) (79043/1048576) (by norm_num) hx5
  have hc5r : (-284952787/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85620699/625000000) := cos_encl2 _ (9215/2048) (isub (-284952787/1000000000) (-85620699/625000000) (imul_py (-52818271/250000000) (-1053364107/5000000000) pt36.1 hd5.1 (by norm_num)) (imul_nx (-73679703/1000000000) (73679703/1000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9933531089/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-958724003/1000000000) := sin_encl2 _ (9215/2048) (iadd (-9933531089/10000000000) (-958724003/1000000000) (imul_py (-610891921/625000000) (-9746500383/10000000000) pt36.2 hd5.1 (by norm_num)) (imul_nx (-159260353/10000000000) (159260353/10000000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-284952787/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-85620699/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9933531089/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-958724003/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-26052947/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-102426187/2500000000) := imul_px (-26052947/250000000) (-102426187/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-3632851063/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2867251881/10000000000) := imul_px (-3632851063/10000000000) (-2867251881/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4538035919/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2993475571/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7713256847/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-979383621/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (117465959043060825639/2944000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (188733550283655538419/4710400000000000000) := imul_nn (117465959043060825639/2944000000000000000) (188733550283655538419/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1153961/524288) (1241687/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (4679/2048) (43863/524288) (by norm_num) hx6
  have hc6r : (-7179994703/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-736548797/1250000000) := cos_encl2 _ (4679/2048) (isub (-7179994703/10000000000) (-736548797/1250000000) (imul_py (-81845623/125000000) (-6524735239/10000000000) pt39.1 hd6.1 (by norm_num)) (imul_px (-632344863/10000000000) (632344863/10000000000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1746020997/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4053057507/5000000000) := sin_encl2 _ (4679/2048) (iadd (1746020997/2500000000) (4053057507/5000000000) (imul_nn (3765936843/5000000000) (1889581329/2500000000) pt39.2 hd6.1 (by norm_num)) (imul_nx (-273894849/5000000000) (273894849/5000000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-7179994703/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-736548797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1746020997/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4053057507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-2343040441/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-768506973/5000000000) := imul_px (-2343040441/10000000000) (-768506973/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (364355849/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2645260349/10000000000) := imul_nn (364355849/2000000000) (2645260349/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6733031397/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5218444169/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2945738801/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-562914439/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (127571923461856032861/2944000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (256213611028395004221/5888000000000000000) := imul_nn (127571923461856032861/2944000000000000000) (256213611028395004221/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2953701/524288) (3048987/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2931/512) (47643/524288) (by norm_num) hx7
  have hc7r : (7963492321/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1792341717/2000000000) := cos_encl2 _ (2931/512) (isub (7963492321/10000000000) (1792341717/2000000000) (imul_nn (8445093937/10000000000) (8480106969/10000000000) pt42.1 hd7.1 (by norm_num)) (imul_nx (-30100101/625000000) (30100101/625000000) pt42.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1517598447/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180292257/400000000) := sin_encl2 _ (2931/512) (iadd (-1517598447/2500000000) (-180292257/400000000) (imul_py (-529979111/1000000000) (-5277909103/10000000000) pt42.2 hd7.1 (by norm_num)) (imul_px (-385301339/5000000000) (385301339/5000000000) pt42.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (7963492321/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1792341717/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1517598447/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-180292257/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (231307531/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2655857379/10000000000) := imul_nn (231307531/1250000000) (2655857379/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1798998481/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-261838369/2500000000) := imul_px (-1798998481/10000000000) (-261838369/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1716698329/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13092745717/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7690476083/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-103094101/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp46 rp47 h1 h2
  have hx8r : (136326108030927070659/2944000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1095181556198530169817/23552000000000000000) := imul_nn (136326108030927070659/2944000000000000000) (1095181556198530169817/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (2437017/1048576) (2640999/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (4959/2048) (101991/1048576) (by norm_num) hx8
  have hc8r : (-8158208203/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1709908397/2500000000) := cos_encl2 _ (4959/2048) (isub (-8158208203/10000000000) (-1709908397/2500000000) (imul_py (-751669923/1000000000) (-7481142561/10000000000) pt45.1 hd8.1 (by norm_num)) (imul_px (-641508973/10000000000) (641508973/10000000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (5833075489/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (183162889/250000000) := sin_encl2 _ (4959/2048) (iadd (5833075489/10000000000) (183162889/250000000) (imul_nn (6564196239/10000000000) (659539481/1000000000) pt45.2 hd8.1 (by norm_num)) (imul_nx (-2924483/40000000) (2924483/40000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8158208203/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1709908397/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (5833075489/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (183162889/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1112074141/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-287570989/2000000000) := imul_px (-1112074141/5000000000) (-287570989/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (613126151/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (998703183/5000000000) := imul_nn (613126151/5000000000) (998703183/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (6359343363/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2913722693/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-6464223781/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-650802433/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp49 rp50 h1 h2
  have hx9r : (36011961516380970939/736000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1157214465370713587481/23552000000000000000) := imul_nn (36011961516380970939/736000000000000000) (1157214465370713587481/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2593649/524288) (2701455/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5171/1024) (53903/524288) (by norm_num) hx9
  have hc9r : (2322853861/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140321131/5000000000) := cos_encl2 _ (5171/1024) (isub (2322853861/10000000000) (2140321131/5000000000) (imul_nn (823249963/2500000000) (3310496271/10000000000) pt48.1 hd9.1 (by norm_num)) (imul_nx (-970145991/10000000000) (970145991/10000000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9776491573/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9045904087/10000000000) := sin_encl2 _ (5171/1024) (iadd (-9776491573/10000000000) (-9045904087/10000000000) (imul_py (-1179516681/1250000000) (-2346565553/2500000000) pt48.2 hd9.1 (by norm_num)) (imul_px (-544573/16000000) (544573/16000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2322853861/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2140321131/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9776491573/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9045904087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (13969783/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (542097823/5000000000) := imul_nn (13969783/312500000) (542097823/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-154761087/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-13600653/78125000) := imul_px (-154761087/625000000) (-13600653/78125000) hp9 hs9 (by norm_num)
  have hS9 : (6806376419/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6369543209/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-8940401173/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-60849769/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10r : (15095517611153529849/294400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26363147685059499813/512000000000000000) := imul_nn (15095517611153529849/294400000000000000) (26363147685059499813/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (1059111/1048576) (1284825/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (2289/2048) (112857/1048576) (by norm_num) hx10
  have hc10r : (3384702211/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2672703999/5000000000) := cos_encl2 _ (2289/2048) (isub (3384702211/10000000000) (2672703999/5000000000) (imul_nn (4352377229/10000000000) (218886649/500000000) pt51.1 hd10.1 (by norm_num)) (imul_px (-483837509/5000000000) (483837509/5000000000) pt51.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4233804399/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462024153/10000000000) := sin_encl2 _ (2289/2048) (iadd (4233804399/5000000000) (9462024153/10000000000) (imul_nn (2234694761/2500000000) (8990853907/10000000000) pt51.2 hd10.1 (by norm_num)) (imul_px (-235585123/5000000000) (235585123/5000000000) pt51.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3384702211/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2672703999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4233804399/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (9462024153/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (37618379/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1267596671/10000000000) := imul_nn (37618379/625000000) (1267596671/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (376444009/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (28047509/125000000) := imul_nn (376444009/2500000000) (28047509/125000000) hp10 hs10 (by norm_num)
  have hS10 : (7408270483/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (14006683089/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7434625137/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-79868773/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp55 rp56 h1 h2
  have hx11r : (78601808094663487803/1472000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1262901901220460643473/23552000000000000000) := imul_nn (78601808094663487803/1472000000000000000) (1262901901220460643473/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1642321/524288) (1759919/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (6645/2048) (58799/524288) (by norm_num) hx11
  have hc11r : (-10062315599/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24422647/25000000) := cos_encl2 _ (6645/2048) (isub (-10062315599/10000000000) (-24422647/25000000) (imul_py (-9946964599/10000000000) (-49422049/50000000) pt54.1 hd11.1 (by norm_num)) (imul_nx (-115351/10000000) (115351/10000000) pt54.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-134005897/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (46740977/5000000000) := sin_encl2 _ (6645/2048) (iadd (-134005897/625000000) (46740977/5000000000) (imul_py (-1028540359/10000000000) (-1022072039/10000000000) pt54.2 hd11.1 (by norm_num)) (imul_nx (-1115553993/10000000000) (1115553993/10000000000) pt54.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-10062315599/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-24422647/25000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-134005897/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (46740977/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-70255093/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1617364279/10000000000) := imul_px (-70255093/312500000) (-1617364279/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-239521087/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (10443057/5000000000) := imul_px (-239521087/5000000000) (10443057/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (5160107507/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1238931881/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-7913667311/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-48612601/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-2322997277/5000000000) (-322506719/2500000000) hM hS11 (by norm_num)
  have e2 := imul_px (-35393164711/2000000000) (-270634639/156250000) hT hI11 (by norm_num)
  have e3 := icmul (-772806023/312500000) (-17791007069/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-41268322169/2000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-36401650841/10000000000) := iadd (-41268322169/2000000000) (-36401650841/10000000000) (iadd (-181611818109/10000000000) (-4652660943/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (22981758699/2000000000) (138525282927/5000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (48612601/2500000000) (1483812621/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (-2634731957/5000000000) (114873627/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (111711420999/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (70531394841/2500000000) := isub (111711420999/10000000000) (70531394841/2500000000) (isub (111941168253/10000000000) (5537122309/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (404341069/10000000000) (210765279/2500000000) hM hr11 (by norm_num)
  have u2 := imul_px (-2142473003/2000000000) (18682253/400000000) hT hi11 (by norm_num)
  have hY := iadd (-5154011973/5000000000) (1310117441/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2010941309/400000000) (-1125517841/312500000) hT hr11 (by norm_num)
  have v2 := imul_nx (-7832293/10000000000) (11227551/625000000) hM hi11 (by norm_num)
  have hYI := isub (-50453173541/10000000000) (-36008738619/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2501712635821/5000000000) (-4960504509217/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (55671705163/10000000000) (111810249661/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (401147139951/5000000000) (1124851544889/10000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-1339045627/2500000000) (233528163/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (398469048697/5000000000) (281271268263/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-25136766363/10000000000) (-1125517841/1250000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (-5225105531/5000000000) (119842585979/5000000000) hw hi11 (by norm_num)
  have hZI := isub (-264821938321/10000000000) (723034167/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-100479629869/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-11362133551/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (63854781751/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (307363121199/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11362133551/5000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (11362133551/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (63854781751/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (5/8) (3/4) (526671/23552) (3748433/16777216) (11362133551/5000000000) (63854781751/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (526671/23552) ≤ t) (h4 : t ≤ (264435/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (526671/23552) ≤ t ∧ t ≤ (264435/11776) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (182530259366098231197/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (18329237469160413879/1177600000000000000) := imul_nn (182530259366098231197/11776000000000000000) (18329237469160413879/1177600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (3076333/1048576) (3144467/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6075/2048) (34067/1048576) (by norm_num) hx2
  have hc2r : (-4951713491/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9784917109/10000000000) := cos_encl2 _ (6075/2048) (isub (-4951713491/5000000000) (-9784917109/10000000000) (imul_py (-9846770421/10000000000) (-984157367/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-56656561/10000000000) (56656561/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (177881023/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4127577/20000000) := sin_encl2 _ (6075/2048) (iadd (177881023/1250000000) (4127577/20000000) (imul_nn (348591633/2000000000) (1743878519/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-319909981/10000000000) (319909981/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4951713491/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9784917109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (177881023/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4127577/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6421579299/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-581814517/1000000000) := imul_px (-6421579299/10000000000) (-581814517/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (211537329/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (41818799/312500000) := imul_nn (211537329/2500000000) (41818799/312500000) hp2 hs2 (by norm_num)
  have hS2 : (3578420701/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (418185483/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (211537329/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (41818799/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (289303616342315652219/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (58102308110837350113/2355200000000000000) := imul_nn (289303616342315652219/11776000000000000000) (58102308110837350113/2355200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2997703/524288) (3051577/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (11815/2048) (26937/524288) (by norm_num) hx3
  have hc3r : (2110745967/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4479910251/5000000000) := cos_encl2 _ (11815/2048) (isub (2110745967/2500000000) (4479910251/5000000000) (imul_nn (4347828033/5000000000) (544196769/625000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-126336099/5000000000) (126336099/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2682620279/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4464033541/10000000000) := sin_encl2 _ (11815/2048) (iadd (-2682620279/5000000000) (-4464033541/10000000000) (imul_py (-2458941257/5000000000) (-982278317/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-111839511/2500000000) (111839511/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2110745967/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4479910251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2682620279/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4464033541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1851931357/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (70456109/156250000) := imul_nn (1851931357/5000000000) (70456109/156250000) hp3 hc3 (by norm_num)
  have hi3 : (-168759619/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-78333289/400000000) := imul_px (-168759619/625000000) (-78333289/400000000) hp3 hs3 (by norm_num)
  have hS3 : (1456456683/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4345522903/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-463501147/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-620130657/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (365060518732441364409/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3665847493829734593/117760000000000000) := imul_nn (365060518732441364409/11776000000000000000) (3665847493829734593/117760000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (3076089/524288) (3144199/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12149/2048) (34055/524288) (by norm_num) hx4
  have hc4r : (9146917633/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9613472409/10000000000) := cos_encl2 _ (12149/2048) (isub (9146917633/10000000000) (9613472409/10000000000) (imul_nn (937029053/1000000000) (1173762439/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-223372897/10000000000) (223372897/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4048831341/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564342699/2000000000) := sin_encl2 _ (12149/2048) (iadd (-4048831341/10000000000) (-564342699/2000000000) (imul_py (-1719449851/5000000000) (-1715822567/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-609931639/10000000000) (609931639/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9146917633/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9613472409/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4048831341/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-564342699/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (808480581/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (126311523/312500000) := imul_nn (808480581/2500000000) (126311523/312500000) hp4 hc4 (by norm_num)
  have hi4 : (-1702324509/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-199525187/2000000000) := imul_px (-1702324509/10000000000) (-199525187/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (10516205739/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6366507271/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3556329097/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-101109787/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (847644274779088497057/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (8511834287494931613/235520000000000000) := imul_nn (847644274779088497057/23552000000000000000) (8511834287494931613/235520000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4796341/1048576) (4954187/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (4761/1024) (78923/1048576) (by norm_num) hx5
  have hc5r : (-1380509407/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (123625997/10000000000) := cos_encl2 _ (4761/1024) (isub (-1380509407/10000000000) (123625997/10000000000) (imul_py (-314666507/5000000000) (-156887599/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-751176393/10000000000) (751176393/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-10027545259/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2476135027/2500000000) := sin_encl2 _ (4761/1024) (iadd (-10027545259/10000000000) (-2476135027/2500000000) (imul_py (-1247522169/1250000000) (-1990381603/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-47367907/10000000000) (47367907/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1380509407/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (123625997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-10027545259/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2476135027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-31554647/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (45212003/10000000000) := imul_px (-31554647/625000000) (45212003/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3667233547/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-740536671/2500000000) := imul_px (-3667233547/10000000000) (-740536671/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (10011331387/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2555645309/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1805890661/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1144975819/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (943667751417317044191/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (18952156609822242843/471040000000000000) := imul_nn (943667751417317044191/23552000000000000000) (18952156609822242843/471040000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (2483341/1048576) (2659187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2511/1024) (87923/1048576) (by norm_num) hx6
  have hc6r : (-1031171633/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7155495553/10000000000) := cos_encl2 _ (2511/1024) (isub (-1031171633/1250000000) (-7155495553/10000000000) (imul_py (-771599673/1000000000) (-7688871887/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-266688167/5000000000) (266688167/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (177866781/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7008069987/10000000000) := sin_encl2 _ (2511/1024) (iadd (177866781/312500000) (7008069987/10000000000) (imul_nn (31693613/50000000) (6361084379/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-80873201/1250000000) (80873201/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1031171633/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7155495553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (177866781/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (7008069987/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-673002401/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1866491483/10000000000) := imul_px (-673002401/2500000000) (-1866491483/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (742337029/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2286936421/10000000000) := imul_nn (742337029/5000000000) (2286936421/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7319321783/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5455867531/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2869444293/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-458593371/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (1024854444112618842309/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (25728337513283865237/588800000000000000) := imul_nn (1024854444112618842309/23552000000000000000) (25728337513283865237/588800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (3048933/524288) (3144219/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (189/32) (47643/524288) (by norm_num) hx7
  have hc7r : (8925106147/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (602027787/625000000) := cos_encl2 _ (189/32) (isub (8925106147/10000000000) (602027787/625000000) (imul_nn (9259580439/10000000000) (92979703/100000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-83618573/2500000000) (83618573/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-4525650001/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2820606059/10000000000) := sin_encl2 _ (189/32) (iadd (-4525650001/10000000000) (-2820606059/10000000000) (imul_py (-1840363301/5000000000) (-1832764729/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-844923399/10000000000) (844923399/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (8925106147/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (602027787/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-4525650001/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2820606059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (414781693/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1427317057/5000000000) := imul_nn (414781693/2000000000) (1427317057/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1341204173/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-655418399/10000000000) := imul_px (-1341204173/10000000000) (-655418399/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1174153781/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1720796147/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7080092759/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1474192627/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp46 rp47 h1 h2
  have hx8r : (1095181556197568468571/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (109975424814868608849/2355200000000000000) := imul_nn (1095181556197568468571/23552000000000000000) (109975424814868608849/2355200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (2640343/1048576) (2844201/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1339/512) (101929/1048576) (by norm_num) hx8
  have hc8r : (-2283695029/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-126831501/156250000) := cos_encl2 _ (1339/512) (isub (-2283695029/2500000000) (-126831501/156250000) (imul_py (-540401473/625000000) (-2151393153/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-122089137/2500000000) (122089137/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2079824789/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2932186213/5000000000) := sin_encl2 _ (1339/512) (iadd (2079824789/5000000000) (2932186213/5000000000) (imul_nn (2500071537/5000000000) (502387893/1000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-105061687/1250000000) (105061687/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2283695029/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-126831501/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2079824789/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2932186213/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2490388207/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1706433409/10000000000) := imul_px (-2490388207/10000000000) (-1706433409/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (874458059/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (399696647/2500000000) := imul_nn (874458059/10000000000) (399696647/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (6902842041/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12059935767/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-62056347/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-674799333/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp49 rp50 h1 h2
  have hx9r : (289303616342437839891/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (116204616221627789457/2355200000000000000) := imul_nn (289303616342437839891/5888000000000000000) (116204616221627789457/2355200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2701207/524288) (2808937/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5381/1024) (53865/524288) (by norm_num) hx9
  have hc9r : (2127801139/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (151065447/250000000) := cos_encl2 _ (5381/1024) (isub (2127801139/5000000000) (151065447/250000000) (imul_nn (1283871609/2500000000) (2581366861/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-439942079/5000000000) (439942079/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9094654293/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1597724657/2000000000) := sin_encl2 _ (5381/1024) (iadd (-9094654293/10000000000) (-1597724657/2000000000) (imul_py (-2141059617/2500000000) (-851903911/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-21216633/400000000) (21216633/400000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2127801139/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (151065447/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9094654293/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1597724657/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (818990349/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1530466597/10000000000) := imul_nn (818990349/10000000000) (1530466597/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2303482511/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-153740997/1000000000) := imul_px (-2303482511/10000000000) (-153740997/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (772183239/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3397600591/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-8509117211/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-721752159/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10r : (121270479351177423681/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2647322126374419261/51200000000000000) := imul_nn (121270479351177423681/2355200000000000000) (2647322126374419261/51200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (642253/524288) (754995/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (2729/2048) (56371/524288) (by norm_num) hx10
  have hc10r : (650914267/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (851274449/2500000000) := cos_encl2 _ (2729/2048) (isub (650914267/5000000000) (851274449/2500000000) (imul_nn (93865669/400000000) (472056921/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1044813191/10000000000) (1044813191/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (235187923/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4985618611/5000000000) := sin_encl2 _ (2729/2048) (iadd (235187923/250000000) (4985618611/5000000000) (imul_nn (4830646357/5000000000) (2429365357/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-126887897/5000000000) (126887897/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (650914267/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (851274449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (235187923/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4985618611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (28937659/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (807476367/10000000000) := imul_nn (28937659/1250000000) (807476367/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (836458903/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (295569279/1250000000) := imul_nn (836458903/5000000000) (295569279/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (3976666831/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (14397878731/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1367239881/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-130613601/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-215968181/400000000) (-397666683/2000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-38377428449/2500000000) (-11683151469/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (28937659/125000000) (807476367/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-156593905601/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-2798360607/5000000000) := iadd (-156593905601/10000000000) (-2798360607/5000000000) (iadd (-158908918321/10000000000) (-3417871221/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (44463211119/2500000000) (323310382323/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (130613601/10000000000) (2563574777/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (836458903/500000000) (295569279/125000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (151643727379/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (153225295331/5000000000) := isub (151643727379/10000000000) (153225295331/5000000000) (isub (175289269699/10000000000) (161589884361/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-151401819/5000000000) (-28937659/5000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (3740987151/1000000000) (13274263297/2500000000) hT hi10 (by norm_num)
  have hY := iadd (1159595871/312500000) (5303917787/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5176843003/10000000000) (1133263699/625000000) hT hr10 (by norm_num)
  have v2 := imul_py (-886707837/10000000000) (-418229451/10000000000) hM hi10 (by norm_num)
  have hYI := isub (2797536227/5000000000) (19018927021/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2522635192619/5000000000) (-5002175271641/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5590512483/1000000000) (22455417799/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-407393660121/10000000000) (-23160198763/2000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (9352467877/10000000000) (13274263297/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-99510298061/2500000000) (-89252467221/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5176843/40000000) (1133263699/1250000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-11929815441/100000000) (-418411404033/5000000000) hw hi10 (by norm_num)
  have hZI := isub (13095578419/156250000) (300511913423/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-23303813059/1250000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-2489402571/1000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (74559286179/5000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (39208764777/1250000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2489402571/1000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (2489402571/1000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (74559286179/5000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (5/8) (3/4) (264435/11776) (3978507/16777216) (2489402571/1000000000) (74559286179/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (264435/11776) ≤ t) (h4 : t ≤ (531069/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (264435/11776) ≤ t ∧ t ≤ (531069/23552) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp58 rp59 h1 h2
  have hx2r : (18329237469112286709/1177600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (184054490016630775773/11776000000000000000) := imul_nn (18329237469112286709/1177600000000000000) (184054490016630775773/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (3143907/1048576) (3212061/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6207/2048) (34077/1048576) (by norm_num) hx2
  have hc2r : (-4987294953/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9897452501/10000000000) := cos_encl2 _ (6207/2048) (isub (-4987294953/5000000000) (-9897452501/10000000000) (imul_py (-9938645363/10000000000) (-2483349261/2500000000) pt57.1 hd2.1 (by norm_num)) (imul_px (-35944543/10000000000) (35944543/10000000000) pt57.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (782468013/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (357257857/2500000000) := sin_encl2 _ (6207/2048) (iadd (782468013/10000000000) (357257857/2500000000) (imul_nn (221091537/2000000000) (276510439/2500000000) pt57.2 hd2.1 (by norm_num)) (imul_nx (-40373709/1250000000) (40373709/1250000000) pt57.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4987294953/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9897452501/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (782468013/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (357257857/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-282124073/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1340367651/2000000000) := imul_px (-282124073/400000000) (-1340367651/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (529830687/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (252619513/2500000000) := imul_nn (529830687/10000000000) (252619513/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (117875927/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (659632349/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (529830687/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (252619513/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp61 rp62 h1 h2
  have hx3r : (29051154055370521443/1177600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (583438929531156629931/23552000000000000000) := imul_nn (29051154055370521443/1177600000000000000) (583438929531156629931/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (6102963/1048576) (6210637/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (12025/2048) (53837/1048576) (by norm_num) hx3
  have hc3r : (8947313437/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2342554541/2500000000) := cos_encl2 _ (12025/2048) (isub (8947313437/10000000000) (2342554541/2500000000) (imul_nn (2288181491/2500000000) (9164805637/10000000000) pt60.1 hd3.1 (by norm_num)) (imul_nx (-205412527/10000000000) (205412527/10000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-34932347/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1762485297/5000000000) := sin_encl2 _ (12025/2048) (iadd (-34932347/78125000) (-1762485297/5000000000) (imul_py (-62512377/156250000) (-1997759441/5000000000) pt60.2 hd3.1 (by norm_num)) (imul_px (-7352317/156250000) (7352317/156250000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (8947313437/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2342554541/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-34932347/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1762485297/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (4822939829/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2704949779/5000000000) := imul_nn (4822939829/10000000000) (2704949779/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2581530347/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1900092267/10000000000) := imul_px (-2581530347/10000000000) (-1900092267/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1942459501/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8708061303/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-102584983/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-177922843/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4r : (36658474938249165873/1177600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (36810898003302575691/1177600000000000000) := imul_nn (36658474938249165873/1177600000000000000) (36810898003302575691/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1572097/262144) (1606143/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (12415/2048) (17023/262144) (by norm_num) hx4
  have hc4r : (2398344777/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1237357919/1250000000) := cos_encl2 _ (12415/2048) (isub (2398344777/2500000000) (1237357919/1250000000) (imul_nn (2433958951/2500000000) (76221927/78125000) pt63.1 hd4.1 (by norm_num)) (imul_nx (-17807087/1250000000) (17807087/1250000000) pt63.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-176706581/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-311112959/2000000000) := sin_encl2 _ (12415/2048) (iadd (-176706581/625000000) (-311112959/2000000000) (imul_py (-438749549/2000000000) (-1094561173/5000000000) pt63.2 hd4.1 (by norm_num)) (imul_px (-633557551/10000000000) (633557551/10000000000) pt63.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2398344777/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1237357919/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-176706581/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-311112959/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (549822789/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4949432857/10000000000) := imul_nn (549822789/1250000000) (4949432857/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-706826493/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1141167/16000000) := imul_px (-706826493/5000000000) (-1141167/16000000) hp4 hs4 (by norm_num)
  have hS4 : (3042105079/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (170718677/125000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1732676323/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-160284359/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp67 rp68 h1 h2
  have hx5r : (85118342874852903129/2355200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (85472258271893770431/2355200000000000000) := imul_nn (85118342874852903129/2355200000000000000) (85472258271893770431/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4954163/1048576) (5111757/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (4915/1024) (78797/1048576) (by norm_num) hx5
  have hc5r : (121981721/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (324328319/2000000000) := cos_encl2 _ (4915/1024) (isub (121981721/10000000000) (324328319/2000000000) (imul_nn (217644783/2500000000) (109130523/1250000000) pt66.1 hd5.1 (by norm_num)) (imul_nx (-748597411/10000000000) (748597411/10000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-10027423163/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934041561/5000000000) := sin_encl2 _ (4915/1024) (iadd (-10027423163/10000000000) (-4934041561/5000000000) (imul_py (-1992363359/2000000000) (-993368949/1000000000) pt66.2 hd5.1 (by norm_num)) (imul_px (-2050199/312500000) (2050199/312500000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (121981721/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (324328319/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-10027423163/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4934041561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (49331457/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (14504409/200000000) := imul_nn (49331457/10000000000) (14504409/200000000) hp5 hc5 (by norm_num)
  have hi5 : (-2242200853/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-3990818593/10000000000) := imul_px (-2242200853/5000000000) (-3990818593/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (12217751773/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1438271461/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-496859647/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5593662183/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp70 rp71 h1 h2
  have hx6r : (94760783049014748327/2355200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (190309581912789318441/4710400000000000000) := imul_nn (94760783049014748327/2355200000000000000) (190309581912789318441/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (2658543/1048576) (2834193/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1341/512) (87825/1048576) (by norm_num) hx6
  have hc6r : (-4541966121/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8217635363/10000000000) := cos_encl2 _ (1341/512) (isub (-4541966121/5000000000) (-8217635363/10000000000) (imul_py (-4332991039/5000000000) (-8635585527/10000000000) pt69.1 hd6.1 (by norm_num)) (imul_px (-104487541/2500000000) (104487541/2500000000) pt69.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (849346143/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5715897463/10000000000) := sin_encl2 _ (1341/512) (iadd (849346143/2000000000) (5715897463/10000000000) (imul_nn (4972562583/10000000000) (998013119/2000000000) pt69.2 hd6.1 (by norm_num)) (imul_nx (-181457967/2500000000) (181457967/2500000000) pt69.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-4541966121/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8217635363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (849346143/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5715897463/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3708501027/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1499707717/5000000000) := imul_px (-3708501027/10000000000) (-1499707717/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1550045613/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (466701227/2000000000) := imul_nn (1550045613/10000000000) (466701227/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (4254625373/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1422912397/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-6399708739/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-203759753/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp73 rp74 h1 h2
  have hx7r : (102913350053038942173/2355200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (258353139237282300519/5888000000000000000) := imul_nn (102913350053038942173/2355200000000000000) (258353139237282300519/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (6288283/1048576) (6478949/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3117/512) (95333/1048576) (by norm_num) hx7
  have hc7r : (9592932907/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2496583529/2500000000) := cos_encl2 _ (3117/512) (isub (9592932907/10000000000) (2496583529/2500000000) (imul_nn (2442340437/2500000000) (392396211/400000000) pt72.1 hd7.1 (by norm_num)) (imul_nx (-176428841/10000000000) (176428841/10000000000) pt72.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2832439803/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-208130503/2000000000) := sin_encl2 _ (3117/512) (iadd (-2832439803/10000000000) (-208130503/2000000000) (imul_py (-1940556239/10000000000) (-1932536079/10000000000) pt72.2 hd7.1 (by norm_num)) (imul_px (-222970891/2500000000) (222970891/2500000000) pt72.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9592932907/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2496583529/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2832439803/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-208130503/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (321058071/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1887240469/5000000000) := imul_nn (321058071/1000000000) (1887240469/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-535281011/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-43535941/1250000000) := imul_px (-535281011/5000000000) (-43535941/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (366244733/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7578890057/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7470270761/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-451055447/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp76 rp77 h1 h2
  have hx8r : (109975424814772037187/2355200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1104326940098842007163/23552000000000000000) := imul_nn (109975424814772037187/2355200000000000000) (1104326940098842007163/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (2844185/1048576) (3047911/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2877/1024) (101863/1048576) (by norm_num) hx8
  have hc8r : (-4885248773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9092596223/10000000000) := cos_encl2 _ (2877/1024) (isub (-4885248773/5000000000) (-9092596223/10000000000) (imul_py (-9453850839/10000000000) (-940924293/1000000000) pt75.1 hd8.1 (by norm_num)) (imul_px (-316646707/10000000000) (316646707/10000000000) pt75.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2325789577/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2088970967/5000000000) := sin_encl2 _ (2877/1024) (iadd (2325789577/10000000000) (2088970967/5000000000) (imul_nn (3244175663/10000000000) (407444481/1250000000) pt75.2 hd8.1 (by norm_num)) (imul_nx (-459193043/5000000000) (459193043/5000000000) pt75.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4885248773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9092596223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2325789577/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2088970967/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-863598483/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1411463363/5000000000) := imul_px (-863598483/2500000000) (-1411463363/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (144414937/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (738563067/5000000000) := imul_nn (144414937/2000000000) (738563067/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (2066359381/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3083713347/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1687049019/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1065658721/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp79 rp80 h1 h2
  have hx9r : (29051154055382791227/588800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1166877859061842201659/23552000000000000000) := imul_nn (29051154055382791227/588800000000000000) (1166877859061842201659/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (5617529/1048576) (5832839/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5591/1024) (107655/1048576) (by norm_num) hx9
  have hc9r : (751233119/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7551507719/10000000000) := cos_encl2 _ (5591/1024) (isub (751233119/1250000000) (7551507719/10000000000) (imul_nn (1352554173/2000000000) (3399300903/5000000000) pt78.1 hd9.1 (by norm_num)) (imul_nx (-752905913/10000000000) (752905913/10000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1606283027/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1319354087/2000000000) := sin_encl2 _ (5591/1024) (iadd (-1606283027/2000000000) (-1319354087/2000000000) (imul_py (-3666708793/5000000000) (-455922999/625000000) pt78.2 hd9.1 (by norm_num)) (imul_px (-697997549/10000000000) (697997549/10000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (751233119/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7551507719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1606283027/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1319354087/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1746236433/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (62929261/250000000) := imul_nn (1746236433/10000000000) (62929261/250000000) hp9 hc9 (by norm_num)
  have hi9 : (-535427931/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1916768673/10000000000) := imul_px (-535427931/2000000000) (-1916768673/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (10011673957/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3713005957/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9425335731/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-809617223/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp82 rp83 h1 h2
  have hx10r : (12177681781312660857/235520000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26583294842428885407/512000000000000000) := imul_nn (12177681781312660857/235520000000000000) (26583294842428885407/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (1509635/1048576) (1735421/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (3169/2048) (112893/1048576) (by norm_num) hx10
  have hc10r : (-843384937/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (655322489/5000000000) := cos_encl2 _ (3169/2048) (isub (-843384937/10000000000) (655322489/5000000000) (imul_nn (23295103/1000000000) (234309011/10000000000) pt81.1 hd10.1 (by norm_num)) (imul_px (-1076335967/10000000000) (1076335967/10000000000) pt81.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2478521819/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2505620259/2500000000) := sin_encl2 _ (3169/2048) (iadd (2478521819/2500000000) (2505620259/2500000000) (imul_nn (2484828431/2500000000) (2499313647/2500000000) pt81.2 hd10.1 (by norm_num)) (imul_px (-1576653/625000000) (1576653/625000000) pt81.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-843384937/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (655322489/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2478521819/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2505620259/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-266701859/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (207231263/5000000000) := imul_px (-266701859/10000000000) (207231263/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (84840359/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (3169388261/10000000000) := imul_nn (84840359/312500000) (3169388261/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4872486049/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7633243177/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6710444243/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-439348927/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11r : (63408743646218945979/1177600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1273447844630231802147/23552000000000000000) := imul_nn (63408743646218945979/1177600000000000000) (1273447844630231802147/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1877083/524288) (1994661/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3781/1024) (58789/524288) (by norm_num) hx11
  have hc11r : (-569247669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7880692669/10000000000) := cos_encl2 _ (3781/1024) (isub (-569247669/625000000) (-7880692669/10000000000) (imul_py (-681689/800000) (-8467542873/10000000000) pt84.1 hd11.1 (by norm_num)) (imul_nx (-146712551/2500000000) (146712551/2500000000) pt84.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-3094544417/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265326437/625000000) := sin_encl2 _ (3781/1024) (iadd (-3094544417/5000000000) (-265326437/625000000) (imul_py (-1308401739/2500000000) (-520070487/1000000000) pt84.2 hd11.1 (by norm_num)) (imul_nx (-477740939/5000000000) (477740939/5000000000) pt84.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-569247669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7880692669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-3094544417/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-265326437/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-343269399/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-102270599/500000000) := imul_px (-343269399/1250000000) (-102270599/500000000) hp11 hc11 (by norm_num)
  have hi11 : (-1866081251/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1101835883/10000000000) := imul_px (-1866081251/10000000000) (-1101835883/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3499408453/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6610537187/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4288262747/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1980533737/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-6610537187/10000000000) (-765495599/2500000000) hM hS11 (by norm_num)
  have e2 := imul_px (-96695117561/5000000000) (-44473712529/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-3775963389/1250000000) (-1124976589/500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-230208479421/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-14007045341/2000000000) := iadd (-230208479421/10000000000) (-14007045341/2000000000) (iadd (-200000772309/10000000000) (-1901427797/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (78580678861/5000000000) (298119172331/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (866483509/10000000000) (4288262747/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (-20526893761/10000000000) (-12120194713/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (20624161211/1250000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (317779582583/10000000000) := isub (20624161211/1250000000) (317779582583/10000000000) (isub (6114923799/400000000) (148626344411/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (894867741/10000000000) (343269399/2500000000) hM hr11 (by norm_num)
  have u2 := imul_px (-10519466541/2500000000) (-12371092549/5000000000) hT hi11 (by norm_num)
  have hY := iadd (-41182998423/10000000000) (-11684553751/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6192246483/1000000000) (-45930580581/10000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (241026599/5000000000) (466520313/5000000000) hM hi11 (by norm_num)
  have hYI := isub (-3928469091/625000000) (-46412633779/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1017457970001/2000000000) (-5044645385237/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (28185982083/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1031837810581/10000000000) (1397048743481/10000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-5259733271/10000000000) (0) hwi hi11 (by norm_num)
  have hZ := iadd (102657807731/1000000000) (1397048743481/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-967538513/1250000000) (0) hwi hr11 (by norm_num)
  have g4 := imul_nx (277918565123/5000000000) (3797318483/40000000) hw hi11 (by norm_num)
  have hZI := isub (-478534964427/5000000000) (-277918565123/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-13171676189/625000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-3886002489/1000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (45237269203/2500000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (344996447961/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3886002489/1000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (3886002489/1000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (45237269203/2500000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (1/2) (9/16) (531069/23552) (5058523/16777216) (3886002489/1000000000) (45237269203/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (264435/11776) ≤ t) (h4 : t ≤ (531069/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (264435/11776) ≤ t ∧ t ≤ (531069/23552) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (18329237469112286709/1177600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (184054490016630775773/11776000000000000000) := imul_nn (18329237469112286709/1177600000000000000) (184054490016630775773/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (3143907/1048576) (3212061/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6207/2048) (34077/1048576) (by norm_num) hx2
  have hc2r : (-4987294953/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9897452501/10000000000) := cos_encl2 _ (6207/2048) (isub (-4987294953/5000000000) (-9897452501/10000000000) (imul_py (-9938645363/10000000000) (-2483349261/2500000000) pt57.1 hd2.1 (by norm_num)) (imul_px (-35944543/10000000000) (35944543/10000000000) pt57.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (782468013/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (357257857/2500000000) := sin_encl2 _ (6207/2048) (iadd (782468013/10000000000) (357257857/2500000000) (imul_nn (221091537/2000000000) (276510439/2500000000) pt57.2 hd2.1 (by norm_num)) (imul_nx (-40373709/1250000000) (40373709/1250000000) pt57.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4987294953/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9897452501/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (782468013/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (357257857/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3377036547/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-51341619/80000000) := imul_px (-3377036547/5000000000) (-51341619/80000000) hp2 hc2 (by norm_num)
  have hi2 : (50736761/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (967637047/10000000000) := imul_nn (50736761/1000000000) (967637047/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1622963453/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (28658381/80000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (50736761/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (967637047/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (29051154055370521443/1177600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (583438929531156629931/23552000000000000000) := imul_nn (29051154055370521443/1177600000000000000) (583438929531156629931/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (6102963/1048576) (6210637/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (12025/2048) (53837/1048576) (by norm_num) hx3
  have hc3r : (8947313437/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2342554541/2500000000) := cos_encl2 _ (12025/2048) (isub (8947313437/10000000000) (2342554541/2500000000) (imul_nn (2288181491/2500000000) (9164805637/10000000000) pt60.1 hd3.1 (by norm_num)) (imul_nx (-205412527/10000000000) (205412527/10000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-34932347/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1762485297/5000000000) := sin_encl2 _ (12025/2048) (iadd (-34932347/78125000) (-1762485297/5000000000) (imul_py (-62512377/156250000) (-1997759441/5000000000) pt60.2 hd3.1 (by norm_num)) (imul_px (-7352317/156250000) (7352317/156250000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (8947313437/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2342554541/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-34932347/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1762485297/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (4502893903/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (5050904241/10000000000) := imul_nn (4502893903/10000000000) (5050904241/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2410222673/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-887001931/5000000000) := imul_px (-2410222673/10000000000) (-887001931/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (7748820809/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4316600933/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1902855063/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-161273363/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (36658474938249165873/1177600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (36810898003302575691/1177600000000000000) := imul_nn (36658474938249165873/1177600000000000000) (36810898003302575691/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1572097/262144) (1606143/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (12415/2048) (17023/262144) (by norm_num) hx4
  have hc4r : (2398344777/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1237357919/1250000000) := cos_encl2 _ (12415/2048) (isub (2398344777/2500000000) (1237357919/1250000000) (imul_nn (2433958951/2500000000) (76221927/78125000) pt63.1 hd4.1 (by norm_num)) (imul_nx (-17807087/1250000000) (17807087/1250000000) pt63.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-176706581/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-311112959/2000000000) := sin_encl2 _ (12415/2048) (iadd (-176706581/625000000) (-311112959/2000000000) (imul_py (-438749549/2000000000) (-1094561173/5000000000) pt63.2 hd4.1 (by norm_num)) (imul_px (-633557551/10000000000) (633557551/10000000000) pt63.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2398344777/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1237357919/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-176706581/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-311112959/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (50418971/125000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2269325181/5000000000) := imul_nn (50418971/125000000) (2269325181/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-162040703/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-654034207/10000000000) := imul_px (-162040703/1250000000) (-654034207/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (11782338489/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3292963057/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3199180687/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-730200511/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (85118342874852903129/2355200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (85472258271893770431/2355200000000000000) := imul_nn (85118342874852903129/2355200000000000000) (85472258271893770431/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4954163/1048576) (5111757/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (4915/1024) (78797/1048576) (by norm_num) hx5
  have hc5r : (121981721/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (324328319/2000000000) := cos_encl2 _ (4915/1024) (isub (121981721/10000000000) (324328319/2000000000) (imul_nn (217644783/2500000000) (109130523/1250000000) pt66.1 hd5.1 (by norm_num)) (imul_nx (-748597411/10000000000) (748597411/10000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-10027423163/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934041561/5000000000) := sin_encl2 _ (4915/1024) (iadd (-10027423163/10000000000) (-4934041561/5000000000) (imul_py (-1992363359/2000000000) (-993368949/1000000000) pt66.2 hd5.1 (by norm_num)) (imul_px (-2050199/312500000) (2050199/312500000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (121981721/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (324328319/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-10027423163/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4934041561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (11152657/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (163954897/2500000000) := imul_nn (11152657/2500000000) (163954897/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1013815343/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-3608912753/10000000000) := imul_px (-1013815343/2500000000) (-3608912753/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (11826949117/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1728458977/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7254442059/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-202772551/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (94760783049014748327/2355200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (190309581912789318441/4710400000000000000) := imul_nn (94760783049014748327/2355200000000000000) (190309581912789318441/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (2658543/1048576) (2834193/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1341/512) (87825/1048576) (by norm_num) hx6
  have hc6r : (-4541966121/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8217635363/10000000000) := cos_encl2 _ (1341/512) (isub (-4541966121/5000000000) (-8217635363/10000000000) (imul_py (-4332991039/5000000000) (-8635585527/10000000000) pt69.1 hd6.1 (by norm_num)) (imul_px (-104487541/2500000000) (104487541/2500000000) pt69.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (849346143/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5715897463/10000000000) := sin_encl2 _ (1341/512) (iadd (849346143/2000000000) (5715897463/10000000000) (imul_nn (4972562583/10000000000) (998013119/2000000000) pt69.2 hd6.1 (by norm_num)) (imul_nx (-181457967/2500000000) (181457967/2500000000) pt69.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-4541966121/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8217635363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (849346143/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5715897463/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3315614239/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1340825111/5000000000) := imul_px (-3315614239/10000000000) (-1340825111/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1385830091/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1043144671/5000000000) := imul_nn (1385830091/10000000000) (1043144671/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4255667439/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5573010797/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-45848531/78125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2983024433/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (102913350053038942173/2355200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (258353139237282300519/5888000000000000000) := imul_nn (102913350053038942173/2355200000000000000) (258353139237282300519/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (6288283/1048576) (6478949/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3117/512) (95333/1048576) (by norm_num) hx7
  have hc7r : (9592932907/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2496583529/2500000000) := cos_encl2 _ (3117/512) (isub (9592932907/10000000000) (2496583529/2500000000) (imul_nn (2442340437/2500000000) (392396211/400000000) pt72.1 hd7.1 (by norm_num)) (imul_nx (-176428841/10000000000) (176428841/10000000000) pt72.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2832439803/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-208130503/2000000000) := sin_encl2 _ (3117/512) (iadd (-2832439803/10000000000) (-208130503/2000000000) (imul_py (-1940556239/10000000000) (-1932536079/10000000000) pt72.2 hd7.1 (by norm_num)) (imul_px (-222970891/2500000000) (222970891/2500000000) pt72.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9592932907/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2496583529/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2832439803/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-208130503/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2842921723/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3342247939/10000000000) := imul_nn (2842921723/10000000000) (3342247939/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-94796709/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-308403453/10000000000) := imul_px (-94796709/1000000000) (-308403453/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11354256601/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14488269533/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3408289529/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1645713943/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (109975424814772037187/2355200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1104326940098842007163/23552000000000000000) := imul_nn (109975424814772037187/2355200000000000000) (1104326940098842007163/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (2844185/1048576) (3047911/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2877/1024) (101863/1048576) (by norm_num) hx8
  have hc8r : (-4885248773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9092596223/10000000000) := cos_encl2 _ (2877/1024) (isub (-4885248773/5000000000) (-9092596223/10000000000) (imul_py (-9453850839/10000000000) (-940924293/1000000000) pt75.1 hd8.1 (by norm_num)) (imul_px (-316646707/10000000000) (316646707/10000000000) pt75.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2325789577/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2088970967/5000000000) := sin_encl2 _ (2877/1024) (iadd (2325789577/10000000000) (2088970967/5000000000) (imul_nn (3244175663/10000000000) (407444481/1250000000) pt75.2 hd8.1 (by norm_num)) (imul_nx (-459193043/5000000000) (459193043/5000000000) pt75.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4885248773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9092596223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2325789577/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2088970967/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1516696907/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1239442513/5000000000) := imul_px (-1516696907/5000000000) (-1239442513/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (634072471/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (648551579/5000000000) := imul_nn (634072471/10000000000) (648551579/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (8320862787/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12009384507/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-6182506587/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-249290591/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (29051154055382791227/588800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1166877859061842201659/23552000000000000000) := imul_nn (29051154055382791227/588800000000000000) (1166877859061842201659/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (5617529/1048576) (5832839/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5591/1024) (107655/1048576) (by norm_num) hx9
  have hc9r : (751233119/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7551507719/10000000000) := cos_encl2 _ (5591/1024) (isub (751233119/1250000000) (7551507719/10000000000) (imul_nn (1352554173/2000000000) (3399300903/5000000000) pt78.1 hd9.1 (by norm_num)) (imul_nx (-752905913/10000000000) (752905913/10000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1606283027/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1319354087/2000000000) := sin_encl2 _ (5591/1024) (iadd (-1606283027/2000000000) (-1319354087/2000000000) (imul_py (-3666708793/5000000000) (-455922999/625000000) pt78.2 hd9.1 (by norm_num)) (imul_px (-697997549/10000000000) (697997549/10000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (751233119/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7551507719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1606283027/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1319354087/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (304433837/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (219418099/1000000000) := imul_nn (304433837/2000000000) (219418099/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2333623837/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1670819687/10000000000) := imul_px (-2333623837/10000000000) (-1670819687/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2460757993/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (14203565497/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1064516303/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-733028883/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1242811981/2000000000) (-3691136989/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-192028399633/10000000000) (-20575587283/2500000000) hT hI9 (by norm_num)
  have e3 := icmul (2739904533/2000000000) (1974762891/1000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-184542936873/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-66245857211/10000000000) := iadd (-184542936873/10000000000) (-66245857211/10000000000) (iadd (-99121229769/5000000000) (-85993486121/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (221029395339/10000000000) (160136577041/5000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (274885831/2000000000) (3725807061/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-21002614533/10000000000) (-15037377183/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (232340965461/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (16995066973/500000000) := isub (232340965461/10000000000) (16995066973/500000000) (isub (108651794139/5000000000) (318898724927/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-119994273/1250000000) (-142703361/2500000000) hM hr9 (by norm_num)
  have u2 := imul_px (-26310191863/5000000000) (-18759477069/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-5358033791/1000000000) (-19044883791/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (34180945009/10000000000) (6184514607/1250000000) hT hr9 (by norm_num)
  have v2 := imul_nx (313278691/5000000000) (1020960429/10000000000) hM hi9 (by norm_num)
  have hYI := isub (1657999229/500000000) (24424779737/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1017442345001/2000000000) (-5044567260237/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3508659031/1250000000) (11274392833/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-139528290739/1250000000) (-767868483519/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-3288773983/2500000000) (-4689869267/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-282345355461/2500000000) (-386279176393/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2136309063/5000000000) (6184514607/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (842856229079/10000000000) (593581927267/5000000000) hw hi9 (by norm_num)
  have hZI := isub (-147861404551/1250000000) (-166097439973/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-17595528847/1000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-46609006337/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19696348909/1000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (2525053207/80000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (46609006337/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (46609006337/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (19696348909/1000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (9/16) (5/8) (531069/23552) (4874821/16777216) (46609006337/10000000000) (19696348909/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (531069/23552) ≤ t) (h4 : t ≤ (133317/5888)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (531069/23552) ≤ t ∧ t ≤ (133317/5888) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (184054490016147502983/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (46204151335414353189/2944000000000000000) := imul_nn (184054490016147502983/11776000000000000000) (46204151335414353189/2944000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (3212055/1048576) (3280105/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1585/512) (34025/1048576) (by norm_num) hx2
  have hc2r : (-5002178983/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-996932817/1000000000) := cos_encl2 _ (1585/512) (isub (-5002178983/5000000000) (-996932817/1000000000) (imul_py (-2497368151/2500000000) (-2496053383/2500000000) pt87.1 hd2.1 (by norm_num)) (imul_px (-7442681/5000000000) (7442681/5000000000) pt87.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2686933/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (782880329/10000000000) := sin_encl2 _ (1585/512) (iadd (2686933/200000000) (782880329/10000000000) (imul_nn (7163949/156250000) (458734243/10000000000) pt87.2 hd2.1 (by norm_num)) (imul_nx (-162073043/5000000000) (162073043/5000000000) pt87.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-5002178983/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-996932817/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2686933/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (782880329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1768537757/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6464307969/10000000000) := imul_px (-1768537757/2500000000) (-6464307969/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (87113003/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (553580121/10000000000) := imul_nn (87113003/10000000000) (553580121/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (731462243/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3535692031/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (87113003/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (553580121/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp91 rp92 h1 h2
  have hx3r : (291719464765094776641/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (146463694488484939683/5888000000000000000) := imul_nn (291719464765094776641/11776000000000000000) (146463694488484939683/5888000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (6210521/1048576) (6318119/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (12235/2048) (53799/1048576) (by norm_num) hx3
  have hc3r : (292424677/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4841122259/5000000000) := cos_encl2 _ (12235/2048) (isub (292424677/312500000) (4841122259/5000000000) (imul_nn (1902729591/2000000000) (9526186227/10000000000) pt90.1 hd3.1 (by norm_num)) (imul_nx (-156058291/10000000000) (156058291/10000000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1765215317/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2548912387/10000000000) := sin_encl2 _ (12235/2048) (iadd (-1765215317/5000000000) (-2548912387/10000000000) (imul_py (-3041673221/10000000000) (-15188349/50000000) pt90.2 hd3.1 (by norm_num)) (imul_px (-488757413/10000000000) (488757413/10000000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (292424677/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841122259/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1765215317/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2548912387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2354686339/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (559004811/1000000000) := imul_nn (2354686339/5000000000) (559004811/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-254786959/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-160348161/1250000000) := imul_px (-254786959/1250000000) (-160348161/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (152704433/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9125740141/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1951182669/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-729205167/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4r : (368108980032541953051/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (9240830267076951363/294400000000000000) := imul_nn (368108980032541953051/11776000000000000000) (9240830267076951363/294400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (6424111/1048576) (6560209/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1585/256) (68049/1048576) (by norm_num) hx4
  have hc4r : (9877465483/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1001739047/1000000000) := cos_encl2 _ (1585/256) (isub (9877465483/10000000000) (1001739047/1000000000) (imul_nn (9936943373/10000000000) (497895629/500000000) pt93.1 hd4.1 (by norm_num)) (imul_nx (-5947789/1000000000) (5947789/1000000000) pt93.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-312547427/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-134169083/5000000000) := sin_encl2 _ (1585/256) (iadd (-312547427/2000000000) (-134169083/5000000000) (imul_py (-916502629/10000000000) (-7145099/78125000) pt93.2 hd4.1 (by norm_num)) (imul_px (-323117253/5000000000) (323117253/5000000000) pt93.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9877465483/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1001739047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-312547427/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-134169083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4152961247/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (500869643/1000000000) := imul_nn (4152961247/10000000000) (500869643/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (-390684377/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-56411131/5000000000) := imul_px (-390684377/5000000000) (-56411131/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (11788182897/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (14134436571/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2732551423/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-842027429/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5r : (854722582717969565523/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (21456543417209556183/588800000000000000) := imul_nn (854722582717969565523/23552000000000000000) (21456543417209556183/588800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (5111745/1048576) (5269567/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5069/1024) (78911/1048576) (by norm_num) hx5
  have hc5r : (1617667117/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1543543753/5000000000) := cos_encl2 _ (5069/1024) (isub (1617667117/10000000000) (1543543753/5000000000) (imul_nn (234904199/1000000000) (2355712633/10000000000) pt96.1 hd5.1 (by norm_num)) (imul_nx (-731374873/10000000000) (731374873/10000000000) pt96.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9895850863/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9513770743/10000000000) := sin_encl2 _ (5069/1024) (iadd (-9895850863/10000000000) (-9513770743/10000000000) (imul_py (-485928539/500000000) (-4845525413/5000000000) pt96.2 hd5.1 (by norm_num)) (imul_px (-177280083/10000000000) (177280083/10000000000) pt96.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1617667117/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1543543753/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9895850863/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9513770743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (591606233/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1380588039/10000000000) := imul_nn (591606233/10000000000) (1380588039/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2212780381/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-86983379/250000000) := imul_px (-2212780381/5000000000) (-86983379/250000000) hp5 hs5 (by norm_num)
  have hS5 : (1237978913/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1551502461/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1431622437/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4321362589/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (951547909562977922349/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (47774399431839052113/1177600000000000000) := imul_nn (951547909562977922349/23552000000000000000) (47774399431839052113/1177600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (2834179/1048576) (3009789/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5707/2048) (87805/1048576) (by norm_num) hx6
  have hc6r : (-2416901113/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9052649039/10000000000) := cos_encl2 _ (5707/2048) (isub (-2416901113/2500000000) (-9052649039/10000000000) (imul_py (-468828187/500000000) (-9343689751/10000000000) pt99.1 hd6.1 (by norm_num)) (imul_px (-36380089/1250000000) (36380089/1250000000) pt99.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (267828267/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2130402901/5000000000) := sin_encl2 _ (5707/2048) (iadd (267828267/1000000000) (2130402901/5000000000) (imul_nn (3463451489/10000000000) (3475636983/10000000000) pt99.2 hd6.1 (by norm_num)) (imul_nx (-785168819/10000000000) (785168819/10000000000) pt99.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2416901113/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9052649039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (267828267/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2130402901/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3946784287/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-590827829/2000000000) := imul_px (-3946784287/10000000000) (-590827829/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (109250061/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (217433407/1250000000) := imul_nn (109250061/1250000000) (217433407/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (8433004843/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2512177093/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-6284111697/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2581895333/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7r : (1033412556948160001151/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (64855725835431487167/1472000000000000000) := imul_nn (1033412556948160001151/23552000000000000000) (64855725835431487167/1472000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1619675/262144) (1667365/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1605/256) (23845/262144) (by norm_num) hx7
  have hc7r : (9945282227/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10011487393/10000000000) := cos_encl2 _ (1605/256) (isub (9945282227/10000000000) (10011487393/10000000000) (imul_nn (9957701771/10000000000) (9999067849/10000000000) pt102.1 hd7.1 (by norm_num)) (imul_nx (-1552443/1250000000) (1552443/1250000000) pt102.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-130758263/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (154711659/2000000000) := sin_encl2 _ (1605/256) (iadd (-130758263/1250000000) (154711659/2000000000) (imul_py (-13653633/1000000000) (-135971479/10000000000) pt102.2 hd7.1 (by norm_num)) (imul_px (-454764887/5000000000) (454764887/5000000000) pt102.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9945282227/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (10011487393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-130758263/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (154711659/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2947342503/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3783987987/10000000000) := imul_nn (2947342503/10000000000) (3783987987/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-197687987/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (4568401/156250000) := imul_px (-197687987/5000000000) (4568401/156250000) hp7 hs7 (by norm_num)
  have hS7 : (5690173673/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4086218363/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6679487671/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2289517669/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (1104326940097872275169/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (277224908012249481459/5888000000000000000) := imul_nn (1104326940097872275169/23552000000000000000) (277224908012249481459/5888000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (3047769/1048576) (3251879/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (769/256) (102055/1048576) (by norm_num) hx8
  have hc8r : (-2509736321/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4862431921/5000000000) := cos_encl2 _ (769/256) (isub (-2509736321/2500000000) (-4862431921/5000000000) (imul_py (-4952680961/5000000000) (-2464611801/2500000000) pt105.1 hd8.1 (by norm_num)) (imul_px (-66791681/5000000000) (66791681/5000000000) pt105.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (200977859/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2336579293/10000000000) := sin_encl2 _ (769/256) (iadd (200977859/5000000000) (2336579293/10000000000) (imul_nn (68300859/500000000) (1372517831/10000000000) pt105.2 hd8.1 (by norm_num)) (imul_nx (-482030731/5000000000) (482030731/5000000000) pt105.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2509736321/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4862431921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (200977859/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2336579293/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3549304579/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2651258097/10000000000) := imul_px (-3549304579/10000000000) (-2651258097/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (27395971/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (413052933/5000000000) := imul_nn (27395971/2500000000) (413052933/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (7831042767/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2738723071/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-6569903787/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1463411803/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (291719464765217984649/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (292927388976851627187/5888000000000000000) := imul_nn (291719464765217984649/5888000000000000000) (292927388976851627187/5888000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (5832645/1048576) (6047803/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5801/1024) (107579/1048576) (by norm_num) hx9
  have hc9r : (1878021323/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2186026893/2500000000) := cos_encl2 _ (5801/1024) (isub (1878021323/2500000000) (2186026893/2500000000) (imul_nn (8106651317/10000000000) (8149541547/10000000000) pt108.1 hd9.1 (by norm_num)) (imul_nx (-23782641/400000000) (23782641/400000000) pt108.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1326271843/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4928649567/10000000000) := sin_encl2 _ (5801/1024) (iadd (-1326271843/2000000000) (-4928649567/10000000000) (imul_py (-1448813579/2500000000) (-2882377233/5000000000) pt108.2 hd9.1 (by norm_num)) (imul_px (-836104899/10000000000) (836104899/10000000000) pt108.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1878021323/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2186026893/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1326271843/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4928649567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (4756623/25000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1457351957/5000000000) := imul_nn (4756623/25000000) (1457351957/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1105227063/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-249664129/2000000000) := imul_px (-1105227063/5000000000) (-249664129/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (9733691967/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (16608319269/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-8780357913/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-84741639/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (122283156275075793459/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6673342105278394551/128000000000000000) := imul_nn (122283156275075793459/2355200000000000000) (6673342105278394551/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (1735403/1048576) (1961237/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1805/1024) (112917/1048576) (by norm_num) hx10
  have hc10r : (-2964327043/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-209770463/2500000000) := cos_encl2 _ (1805/1024) (isub (-2964327043/10000000000) (-209770463/2500000000) (imul_py (-953616827/5000000000) (-1896175241/10000000000) pt111.1 hd10.1 (by norm_num)) (imul_px (-1057093389/10000000000) (1057093389/10000000000) pt111.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1194267337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10021820689/10000000000) := sin_encl2 _ (1805/1024) (iadd (1194267337/1250000000) (10021820689/10000000000) (imul_nn (9759521141/10000000000) (2454109561/2500000000) pt111.2 hd10.1 (by norm_num)) (imul_nx (-41076489/2000000000) (41076489/2000000000) pt111.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-2964327043/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-209770463/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1194267337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (10021820689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-468701477/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-198977519/10000000000) := imul_px (-468701477/5000000000) (-198977519/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2265641683/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (39614743/125000000) := imul_nn (2265641683/10000000000) (39614743/125000000) hp10 hs10 (by norm_num)
  have hS10 : (8796289013/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (65637367/40000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-651471623/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (28590437/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11r : (636723922314630238473/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (319680204083779345371/5888000000000000000) := imul_nn (636723922314630238473/11776000000000000000) (319680204083779345371/5888000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (997193/262144) (1055927/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (2005/512) (29367/262144) (by norm_num) hx11
  have hc11r : (-7931650197/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3159994217/5000000000) := cos_encl2 _ (2005/512) (isub (-7931650197/10000000000) (-3159994217/5000000000) (imul_py (-7148246713/10000000000) (-3551695959/5000000000) pt114.1 hd11.1 (by norm_num)) (imul_nx (-195850871/2500000000) (195850871/2500000000) pt114.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-7793828197/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-614836529/1000000000) := sin_encl2 _ (2005/512) (iadd (-7793828197/10000000000) (-614836529/1000000000) (imul_py (-874129647/1250000000) (-6949156311/10000000000) pt114.2 hd11.1 (by norm_num)) (imul_nx (-800791021/10000000000) (800791021/10000000000) pt114.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-7931650197/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3159994217/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-7793828197/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-614836529/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2391483483/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-706017661/5000000000) := imul_px (-2391483483/10000000000) (-706017661/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (-234992857/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1373690641/10000000000) := imul_px (-234992857/1000000000) (-1373690641/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (640480553/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3749326607/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5540403/6250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-916243649/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp118 rp119 h1 h2
  have hx12r : (1319656889595765760347/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (331280299829905848081/5888000000000000000) := imul_nn (1319656889595765760347/23552000000000000000) (331280299829905848081/5888000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (6046235/1048576) (6289893/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (12047/2048) (121829/1048576) (by norm_num) hx12
  have hc12r : (8691741193/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9660621039/10000000000) := cos_encl2 _ (12047/2048) (isub (8691741193/10000000000) (9660621039/10000000000) (imul_nn (4572554471/5000000000) (920725329/1000000000) pt117.1 hd12.1 (by norm_num)) (imul_nx (-453367749/10000000000) (453367749/10000000000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4971859587/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2806029361/10000000000) := sin_encl2 _ (12047/2048) (iadd (-4971859587/10000000000) (-2806029361/10000000000) (imul_py (-3902113129/10000000000) (-3875775819/10000000000) pt117.2 hd12.1 (by norm_num)) (imul_px (-534873229/5000000000) (534873229/5000000000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (8691741193/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (9660621039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4971859587/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2806029361/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (114947147/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (2788782757/10000000000) := imul_nn (114947147/625000000) (2788782757/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1435253099/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-296874987/5000000000) := imul_px (-1435253099/10000000000) (-296874987/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (4121979941/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3557217837/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-10299897899/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1509993623/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp121 rp122 h1 h2
  have hx13r : (1362165090317242850331/23552000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (34195135348881878031/588800000000000000) := imul_nn (1362165090317242850331/23552000000000000000) (34195135348881878031/588800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 9 (168797/131072) (200227/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (2883/2048) (15715/131072) (by norm_num) hx13
  have hc13r : (10721873/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (43853857/156250000) := cos_encl2 _ (2883/2048) (isub (10721873/250000000) (43853857/156250000) (imul_nn (201490759/1250000000) (101474731/625000000) pt120.1 hd13.1 (by norm_num)) (imul_px (-73940697/625000000) (73940697/625000000) pt120.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (9601732569/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2515494783/2500000000) := sin_encl2 _ (2883/2048) (iadd (9601732569/10000000000) (2515494783/2500000000) (imul_nn (4898197547/5000000000) (9867316607/10000000000) pt120.2 hd13.1 (by norm_num)) (imul_px (-7786501/400000000) (7786501/400000000) pt120.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (10721873/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (43853857/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (9601732569/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2515494783/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (86320849/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (778424197/10000000000) := imul_nn (86320849/10000000000) (778424197/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (1932567461/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (2790692397/10000000000) := imul_nn (1932567461/10000000000) (2790692397/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (8330280731/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (9282256691/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-4183665219/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (640349387/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-9282256691/10000000000) (-1561927637/5000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-47363595109/2500000000) (2899777827/1000000000) hT hI13 (by norm_num)
  have e3 := icmul (1122171037/10000000000) (10119514561/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-19761446609/1000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (35993437557/10000000000) := iadd (-19761446609/1000000000) (35993437557/10000000000) (iadd (-198736637127/10000000000) (6468480749/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (93918857369/5000000000) (210170281127/5000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (-640349387/10000000000) (4183665219/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (25123376993/10000000000) (36279001161/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (73687524179/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (49482191831/1250000000) := isub (73687524179/5000000000) (49482191831/1250000000) (isub (183654049519/10000000000) (420980911641/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-389212099/10000000000) (-16185159/5000000000) hM hr13 (by norm_num)
  have u2 := imul_nn (21788524731/5000000000) (15796821429/2500000000) hT hi13 (by norm_num)
  have hY := iadd (43187837363/10000000000) (31577457699/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (973215161/5000000000) (8812600091/5000000000) hT hr13 (by norm_num)
  have v2 := imul_py (-1395346199/10000000000) (-724712797/10000000000) hM hi13 (by norm_num)
  have hYI := isub (2671143119/10000000000) (19020546381/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-5129796165943/10000000000) (-1271588087501/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (7075672979/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-3194525969/80000000) (-10976456329/2500000000) hw hr13 (by norm_num)
  have g2 := imul_nn (0) (15796821429/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (-3194525969/80000000) (-28109003887/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (2203150023/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_py (-715784157923/5000000000) (-982971904679/10000000000) hw hi13 (by norm_num)
  have hZI := isub (982971904679/10000000000) (358993653973/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-231751640111/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (7109666477/5000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (225259183/15625000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (6308233259/156250000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_zero
  have hdI : (225259183/15625000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (1/2) (5/8) (133317/5888) (4653165/16777216) (0) (225259183/15625000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (264435/11776) ≤ t) (h4 : t ≤ (133317/5888)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (264435/11776) ≤ t ∧ t ≤ (133317/5888) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (18329237469112286709/1177600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (46204151335414353189/2944000000000000000) := imul_nn (18329237469112286709/1177600000000000000) (46204151335414353189/2944000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1572097/524288) (1640191/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3137/1024) (34047/524288) (by norm_num) hx2
  have hc2r : (-10020181517/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4948903439/5000000000) := cos_encl2 _ (3137/1024) (isub (-10020181517/10000000000) (-4948903439/5000000000) (imul_py (-4984752447/5000000000) (-9948483501/10000000000) pt123.1 hd2.1 (by norm_num)) (imul_px (-50676623/10000000000) (50676623/10000000000) pt123.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (26261317/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (28555627/200000000) := sin_encl2 _ (3137/1024) (iadd (26261317/2000000000) (28555627/200000000) (imul_nn (389360619/5000000000) (780366697/10000000000) pt123.2 hd2.1 (by norm_num)) (imul_nx (-647414653/10000000000) (647414653/10000000000) pt123.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10020181517/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4948903439/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (26261317/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (28555627/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-406080329/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5885269813/10000000000) := imul_px (-406080329/625000000) (-5885269813/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4879709/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (115725233/1250000000) := imul_nn (4879709/625000000) (115725233/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (218919671/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4114730187/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4879709/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (115725233/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (29051154055370521443/1177600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (146463694488484939683/5888000000000000000) := imul_nn (29051154055370521443/1177600000000000000) (146463694488484939683/5888000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (6102963/1048576) (6318157/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (6065/1024) (107597/1048576) (by norm_num) hx3
  have hc3r : (2236682133/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9719589893/10000000000) := cos_encl2 _ (6065/1024) (isub (2236682133/2500000000) (9719589893/10000000000) (imul_nn (1861705281/2000000000) (467889601/500000000) pt124.1 hd3.1 (by norm_num)) (imul_nx (-361797873/10000000000) (361797873/10000000000) pt124.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2243046017/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2547076759/10000000000) := sin_encl2 _ (6065/1024) (iadd (-2243046017/5000000000) (-2547076759/10000000000) (imul_py (-3525865643/10000000000) (-70146063/200000000) pt124.2 hd3.1 (by norm_num)) (imul_px (-960226391/10000000000) (960226391/10000000000) pt124.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2236682133/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (9719589893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2243046017/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2547076759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (784970213/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (24457793/50000000) := imul_nn (784970213/2000000000) (24457793/50000000) hp3 hc3 (by norm_num)
  have hi3 : (-1128853291/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-279345039/2500000000) := imul_px (-1128853291/5000000000) (-279345039/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (7427565801/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9006288787/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1089815619/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-47894573/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (36658474938249165873/1177600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (9240830267076951363/294400000000000000) := imul_nn (36658474938249165873/1177600000000000000) (9240830267076951363/294400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (6288285/1048576) (6559843/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12547/2048) (135779/1048576) (by norm_num) hx4
  have hc4r : (4796264599/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10079550601/10000000000) := cos_encl2 _ (12547/2048) (isub (4796264599/5000000000) (10079550601/10000000000) (imul_nn (1958927033/2000000000) (4938722317/5000000000) pt125.1 hd4.1 (by norm_num)) (imul_nx (-202105967/10000000000) (202105967/10000000000) pt125.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2839816963/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53738389/2000000000) := sin_encl2 _ (12547/2048) (iadd (-2839816963/10000000000) (-53738389/2000000000) (imul_py (-1560797077/10000000000) (-1547711831/10000000000) pt125.2 hd4.1 (by norm_num)) (imul_px (-639509943/5000000000) (639509943/5000000000) pt125.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4796264599/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10079550601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2839816963/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-53738389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1695734867/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4237930549/10000000000) := imul_nn (1695734867/5000000000) (4237930549/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1193996393/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-47498453/5000000000) := imul_px (-1193996393/10000000000) (-47498453/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2163807107/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1655527417/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3373627631/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-143287599/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (85118342874852903129/2355200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (21456543417209556183/588800000000000000) := imul_nn (85118342874852903129/2355200000000000000) (21456543417209556183/588800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (77409/16384) (82335/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (39/8) (2463/16384) (by norm_num) hx5
  have hc5r : (117195629/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (775604407/2500000000) := cos_encl2 _ (39/8) (isub (117195629/10000000000) (775604407/2500000000) (imul_nn (100041247/625000000) (323790661/2000000000) pt126.1 hd5.1 (by norm_num)) (imul_nx (-1483464323/10000000000) (1483464323/10000000000) pt126.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2022291189/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4756599239/5000000000) := sin_encl2 _ (39/8) (iadd (-2022291189/2000000000) (-4756599239/5000000000) (imul_py (-4934039679/5000000000) (-1951315013/2000000000) pt126.2 hd5.1 (by norm_num)) (imul_px (-243376587/10000000000) (243376587/10000000000) pt126.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (117195629/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (775604407/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2022291189/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4756599239/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (35049647/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (226920741/2000000000) := imul_nn (35049647/10000000000) (226920741/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1848960513/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-569021661/2000000000) := imul_px (-1848960513/5000000000) (-569021661/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (5427042591/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14378823041/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7071548657/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3131683503/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (94760783049014748327/2355200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (47774399431839052113/1177600000000000000) := imul_nn (94760783049014748327/2355200000000000000) (47774399431839052113/1177600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (332345/131072) (376263/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (173/64) (21959/131072) (by norm_num) hx6
  have hc6r : (-9765302251/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8215701017/10000000000) := cos_encl2 _ (173/64) (isub (-9765302251/10000000000) (-8215701017/10000000000) (imul_py (-2263508219/2500000000) (-1115871299/1250000000) pt127.1 hd6.1 (by norm_num)) (imul_px (-1138031/16000000) (1138031/16000000) pt127.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (2669087659/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2881191467/5000000000) := sin_encl2 _ (173/64) (iadd (2669087659/10000000000) (2881191467/5000000000) (imul_nn (4185944867/10000000000) (2122762863/5000000000) pt127.2 hd6.1 (by norm_num)) (imul_nx (-189607151/1250000000) (189607151/1250000000) pt127.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-9765302251/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8215701017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (2669087659/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2881191467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3186701249/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-428608637/2000000000) := imul_px (-3186701249/10000000000) (-428608637/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (69622423/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (94021631/500000000) := imul_nn (69622423/1000000000) (94021631/500000000) hp6 hs6 (by norm_num)
  have hS6 : (7667383933/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (764736241/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-6375324427/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1251250883/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (102913350053038942173/2355200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (64855725835431487167/1472000000000000000) := imul_nn (102913350053038942173/2355200000000000000) (64855725835431487167/1472000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1572059/262144) (1667365/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (6327/1024) (47653/262144) (by norm_num) hx7
  have hc7r : (9591582907/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5067522607/5000000000) := cos_encl2 _ (6327/1024) (isub (9591582907/10000000000) (5067522607/5000000000) (imul_nn (9781152969/10000000000) (621592197/625000000) pt128.1 hd7.1 (by norm_num)) (imul_nx (-94785031/5000000000) (94785031/5000000000) pt128.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-570150051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (782292067/10000000000) := sin_encl2 _ (6327/1024) (iadd (-570150051/2000000000) (782292067/10000000000) (imul_py (-104284419/1000000000) (-512806999/5000000000) pt128.2 hd7.1 (by norm_num)) (imul_px (-361581213/2000000000) (361581213/2000000000) pt128.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9591582907/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (5067522607/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-570150051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (782292067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (557194073/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (600716579/2000000000) := imul_nn (557194073/2500000000) (600716579/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (-844837347/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (231837059/10000000000) := imul_px (-844837347/10000000000) (231837059/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (395846409/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15239362751/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3610080887/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-15928341/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp46 rp47 h1 h2
  have hx8r : (109975424814772037187/2355200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (277224908012249481459/5888000000000000000) := imul_nn (109975424814772037187/2355200000000000000) (277224908012249481459/5888000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (2844185/1048576) (3251687/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5953/2048) (203751/1048576) (by norm_num) hx8
  have hc8r : (-15902577/15625000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9089712061/10000000000) := cos_encl2 _ (5953/2048) (isub (-15902577/15625000) (-9089712061/10000000000) (imul_py (-4862741197/5000000000) (-9541878947/10000000000) pt129.1 hd8.1 (by norm_num)) (imul_px (-226083443/5000000000) (226083443/5000000000) pt129.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (196651983/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4216792447/10000000000) := sin_encl2 _ (5953/2048) (iadd (196651983/5000000000) (4216792447/10000000000) (imul_nn (142692677/625000000) (2327013581/10000000000) pt129.2 hd8.1 (by norm_num)) (imul_nx (-944889433/5000000000) (944889433/5000000000) pt129.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-15902577/15625000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9089712061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (196651983/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4216792447/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2774702557/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1910875381/10000000000) := imul_px (-2774702557/10000000000) (-1910875381/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (41340961/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (114961171/1000000000) := imul_nn (41340961/5000000000) (114961171/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (1780364417/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1332848737/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1784369963/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (65098943/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp49 rp50 h1 h2
  have hx9r : (29051154055382791227/588800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (292927388976851627187/5888000000000000000) := imul_nn (29051154055382791227/588800000000000000) (292927388976851627187/5888000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (5617529/1048576) (6047879/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (89/16) (215175/1048576) (by norm_num) hx9
  have hc9r : (3000590063/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1773539263/2000000000) := cos_encl2 _ (89/16) (isub (3000590063/5000000000) (1773539263/2000000000) (imul_nn (294213589/400000000) (1878384179/2500000000) pt130.1 hd9.1 (by norm_num)) (imul_nx (-1354159599/10000000000) (1354159599/10000000000) pt130.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-814082671/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2459113281/5000000000) := sin_encl2 _ (89/16) (iadd (-814082671/1000000000) (-2459113281/5000000000) (imul_py (-131979947/200000000) (-3230027961/5000000000) pt130.2 hd9.1 (by norm_num)) (imul_px (-19272867/125000000) (19272867/125000000) pt130.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3000590063/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1773539263/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-814082671/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2459113281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1154926679/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1122999441/5000000000) := imul_nn (1154926679/10000000000) (1122999441/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2061898269/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-118314043/1250000000) := imul_px (-2061898269/10000000000) (-118314043/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (8276384347/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3893621563/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9199378121/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-408157229/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10r : (12177681781312660857/235520000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6673342105278394551/128000000000000000) := imul_nn (12177681781312660857/235520000000000000) (6673342105278394551/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (1509485/1048576) (1960851/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (3389/2048) (225683/1048576) (by norm_num) hx10
  have hc10r : (-2983595239/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (132522311/1000000000) := cos_encl2 _ (3389/2048) (isub (-2983595239/10000000000) (132522311/1000000000) (imul_py (-838901197/10000000000) (-204867733/2500000000) pt131.1 hd10.1 (by norm_num)) (imul_px (-1072347021/5000000000) (1072347021/5000000000) pt131.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (597087239/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10145305207/10000000000) := sin_encl2 _ (3389/2048) (iadd (597087239/625000000) (10145305207/10000000000) (imul_nn (9733950919/10000000000) (311398441/312500000) pt131.2 hd10.1 (by norm_num)) (imul_nx (-36111019/2000000000) (36111019/2000000000) pt131.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-2983595239/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (132522311/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (597087239/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (10145305207/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-353761153/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (314260091/10000000000) := imul_px (-353761153/5000000000) (314260091/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1698859127/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1202916139/5000000000) := imul_nn (1698859127/10000000000) (1202916139/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (7568862041/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (15888746343/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3750259497/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (79475891/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-5958279879/10000000000) (-189221551/1000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-169827902637/10000000000) (8997526631/2500000000) hT hI10 (by norm_num)
  have e3 := icmul (-353761153/500000000) (314260091/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-22857675697/1250000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (9310122981/2500000000) := iadd (-22857675697/1250000000) (9310122981/2500000000) (iadd (-43946545629/2500000000) (17048945507/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5311311231/312500000) (359755434139/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (-596069183/10000000000) (2812694623/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (1698859127/1000000000) (1202916139/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (143090941989/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (85840728013/2500000000) := isub (143090941989/10000000000) (85840728013/2500000000) (isub (167149264769/10000000000) (180175751661/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-23569507/2000000000) (53064173/2000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (19074295739/5000000000) (54473223813/10000000000) hT hi10 (by norm_num)
  have hY := iadd (38030743943/10000000000) (27369272339/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-16019828681/10000000000) (711552523/1000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-180437421/2000000000) (-424714781/10000000000) hM hi10 (by norm_num)
  have hYI := isub (-155951139/100000000) (1603542467/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-5129483665943/10000000000) (-5044020385237/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (56138544497/10000000000) (7075672979/625000000) hT h2s (by norm_num)
  have g1 := imul_nx (-32239840073/2000000000) (45365301399/1250000000) hw hr10 (by norm_num)
  have g2 := imul_nn (9537147869/10000000000) (27236611907/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-9478878281/625000000) (390159023099/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-8009914341/10000000000) (711552523/2000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-12340677373/100000000) (-856908006823/10000000000) hw hi10 (by norm_num)
  have hZI := isub (424449046241/5000000000) (247525099983/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-211494528353/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (10738222573/5000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (146156236591/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (72294802967/2000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_zero
  have hdI : (146156236591/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (5/8) (3/4) (133317/5888) (3978507/16777216) (0) (146156236591/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (65559/2944) ≤ t) (h4 : t ≤ (264435/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (65559/2944) ≤ t ∧ t ≤ (264435/11776) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp133 rp134 h1 h2
  have hx2r : (22721018005134199413/1472000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (18329237469160413879/1177600000000000000) := imul_nn (22721018005134199413/1472000000000000000) (18329237469160413879/1177600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (3007993/1048576) (3144199/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (751/256) (68103/1048576) (by norm_num) hx2
  have hc2r : (-4959290181/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9629705061/10000000000) := cos_encl2 _ (751/256) (isub (-4959290181/5000000000) (-9629705061/10000000000) (imul_py (-4892230523/5000000000) (-9763824377/10000000000) pt132.1 hd2.1 (by norm_num)) (imul_px (-33529829/2500000000) (33529829/2500000000) pt132.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (35629653/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (675126369/2500000000) := sin_encl2 _ (751/256) (iadd (35629653/250000000) (675126369/2500000000) (imul_nn (2060668099/10000000000) (2065023497/10000000000) pt132.2 hd2.1 (by norm_num)) (imul_nx (-635481979/10000000000) (635481979/10000000000) pt132.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4959290181/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9629705061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (35629653/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (675126369/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2948812377/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2407425691/5000000000) := imul_px (-2948812377/5000000000) (-2407425691/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (71259289/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (321146119/2000000000) := imul_nn (71259289/1000000000) (321146119/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (2051187623/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2592574309/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (71259289/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (321146119/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp136 rp137 h1 h2
  have hx3r : (36011961516365761251/1472000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (58102308110837350113/2355200000000000000) := imul_nn (36011961516365761251/1472000000000000000) (58102308110837350113/2355200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (735981/131072) (762899/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5855/1024) (13459/131072) (by norm_num) hx3
  have hc3r : (1962255329/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8993823713/10000000000) := cos_encl2 _ (5855/1024) (isub (1962255329/2500000000) (8993823713/10000000000) (imul_nn (2099791239/2500000000) (8443680073/10000000000) pt135.1 hd3.1 (by norm_num)) (imul_nx (-13753591/250000000) (13753591/250000000) pt135.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-6224667333/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4462359807/10000000000) := sin_encl2 _ (5855/1024) (iadd (-6224667333/10000000000) (-4462359807/10000000000) (imul_py (-5357636311/10000000000) (-5329390829/10000000000) pt135.2 hd3.1 (by norm_num)) (imul_px (-433515511/5000000000) (433515511/5000000000) pt135.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1962255329/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8993823713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-6224667333/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4462359807/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2616339347/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (986378497/2500000000) := imul_nn (2616339347/10000000000) (986378497/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-273070863/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-185931581/1250000000) := imul_px (-273070863/1000000000) (-185931581/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (6718714593/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4565331303/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-100905787/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (118277947/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp139 rp140 h1 h2
  have hx4r : (45442036010298883761/1472000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3665847493829734593/117760000000000000) := imul_nn (45442036010298883761/1472000000000000000) (3665847493829734593/117760000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (6016943/1048576) (6288465/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12017/2048) (135761/1048576) (by norm_num) hx4
  have hc4r : (8549803877/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9671728463/10000000000) := cos_encl2 _ (12017/2048) (isub (8549803877/10000000000) (9671728463/10000000000) (imul_nn (226810617/250000000) (457455383/500000000) pt138.1 hd4.1 (by norm_num)) (imul_nx (-522620803/10000000000) (522620803/10000000000) pt138.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-261055639/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-176136123/625000000) := sin_encl2 _ (12017/2048) (iadd (-261055639/500000000) (-176136123/625000000) (imul_py (-31535637/78125000) (-1000682303/2500000000) pt138.2 hd4.1 (by norm_num)) (imul_px (-296137811/2500000000) (296137811/2500000000) pt138.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8549803877/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9671728463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-261055639/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-176136123/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (42748999/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1709736887/5000000000) := imul_nn (42748999/200000000) (1709736887/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1845942873/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-176136039/2500000000) := imul_px (-1845942873/10000000000) (-176136039/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (8856164543/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (627506819/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3864058613/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-586266209/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp142 rp143 h1 h2
  have hx5r : (105513140101205995353/2944000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (8511834287494931613/235520000000000000) := imul_nn (105513140101205995353/2944000000000000000) (8511834287494931613/235520000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (4638645/1048576) (4954187/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1171/256) (157771/1048576) (by norm_num) hx5
  have hc5r : (-2867592117/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (128562183/10000000000) := cos_encl2 _ (1171/256) (isub (-2867592117/10000000000) (128562183/10000000000) (imul_py (-27546203/200000000) (-170214973/1250000000) pt141.1 hd5.1 (by norm_num)) (imul_nx (-1490281967/10000000000) (1490281967/10000000000) pt141.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-40447719/40000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4792674069/5000000000) := sin_encl2 _ (1171/256) (iadd (-40447719/40000000) (-4792674069/5000000000) (imul_py (-4952348351/5000000000) (-4896290593/5000000000) pt141.2 hd5.1 (by norm_num)) (imul_nx (-25904131/1250000000) (25904131/1250000000) pt141.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2867592117/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (128562183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-40447719/40000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4792674069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-171522087/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (38449077/10000000000) := imul_px (-171522087/2000000000) (38449077/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-47252713/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-191706837/1000000000) := imul_px (-47252713/156250000) (-191706837/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (1999638527/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (12588585457/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1377646449/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2503334579/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp145 rp146 h1 h2
  have hx6r : (117465959043060825639/2944000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (18952156609822242843/471040000000000000) := imul_nn (117465959043060825639/2944000000000000000) (18952156609822242843/471040000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (2307627/1048576) (2658773/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2425/1024) (175573/1048576) (by norm_num) hx6
  have hc6r : (-416245827/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5885175839/10000000000) := cos_encl2 _ (2425/1024) (isub (-416245827/500000000) (-5885175839/10000000000) (imul_py (-7155196917/10000000000) (-3527447731/5000000000) pt144.1 hd6.1 (by norm_num)) (imul_px (-1169719623/10000000000) (1169719623/10000000000) pt144.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (5689934717/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4091993979/5000000000) := sin_encl2 _ (2425/1024) (iadd (5689934717/10000000000) (4091993979/5000000000) (imul_nn (6887997031/10000000000) (1746481411/2500000000) pt144.2 hd6.1 (by norm_num)) (imul_nx (-599031157/5000000000) (599031157/5000000000) pt144.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-416245827/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5885175839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (5689934717/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4091993979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1085767119/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-122607713/1250000000) := imul_px (-1085767119/5000000000) (-122607713/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (237080387/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (26684667/125000000) := imul_nn (237080387/2500000000) (26684667/125000000) hp6 hs6 (by norm_num)
  have hS6 : (582701987/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (11607723753/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5939910697/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-368561219/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp148 rp149 h1 h2
  have hx7r : (127571923461856032861/2944000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (25728337513283865237/588800000000000000) := imul_nn (127571923461856032861/2944000000000000000) (25728337513283865237/588800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2953701/524288) (3144219/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (5955/1024) (95259/524288) (by norm_num) hx7
  have hc7r : (7959274171/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (304532683/312500000) := cos_encl2 _ (5955/1024) (isub (7959274171/10000000000) (304532683/312500000) (imul_nn (4389247559/5000000000) (8925824909/10000000000) pt147.1 hd7.1 (by norm_num)) (imul_nx (-819220947/10000000000) (819220947/10000000000) pt147.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3065296681/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1406333101/5000000000) := sin_encl2 _ (5955/1024) (iadd (-3065296681/5000000000) (-1406333101/5000000000) (imul_py (-4508841281/10000000000) (-4434418283/10000000000) pt147.2 hd7.1 (by norm_num)) (imul_px (-1621752081/10000000000) (1621752081/10000000000) pt147.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (7959274171/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (304532683/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3065296681/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1406333101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (22740763/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (452887813/2000000000) := imul_nn (22740763/200000000) (452887813/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (-712277567/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-200904549/5000000000) := imul_px (-712277567/5000000000) (-200904549/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (348202901/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6936081409/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7364465831/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-770370317/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp151 rp152 h1 h2
  have hx8r : (136326108030927070659/2944000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (109975424814868608849/2355200000000000000) := imul_nn (136326108030927070659/2944000000000000000) (109975424814868608849/2355200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (2436567/1048576) (2844201/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5157/2048) (203817/1048576) (by norm_num) hx8
  have hc8r : (-1850640799/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-273197047/400000000) := cos_encl2 _ (5157/2048) (isub (-1850640799/2000000000) (-273197047/400000000) (imul_py (-1014780659/1250000000) (-3982442449/5000000000) pt150.1 hd8.1 (by norm_num)) (imul_px (-1134958723/10000000000) (1134958723/10000000000) pt150.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4150726731/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (296679961/400000000) := sin_encl2 _ (5157/2048) (iadd (4150726731/10000000000) (296679961/400000000) (imul_nn (2864355483/5000000000) (583901479/1000000000) pt150.2 hd8.1 (by norm_num)) (imul_nx (-315596847/2000000000) (315596847/2000000000) pt150.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1850640799/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-273197047/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4150726731/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (296679961/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1945248063/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-853739957/10000000000) := imul_px (-1945248063/10000000000) (-853739957/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (259420173/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (389808303/2500000000) := imul_nn (259420173/5000000000) (389808303/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (5018809957/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (13018422861/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1369125097/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (157772579/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp154 rp155 h1 h2
  have hx9r : (36011961516380970939/736000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (116204616221627789457/2355200000000000000) := imul_nn (36011961516380970939/736000000000000000) (116204616221627789457/2355200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2593649/524288) (2808975/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1319/256) (107663/524288) (by norm_num) hx9
  have hc9r : (2311231857/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6116940449/10000000000) := cos_encl2 _ (1319/256) (isub (2311231857/10000000000) (6116940449/10000000000) (imul_nn (2084593441/5000000000) (266186589/625000000) pt153.1 hd9.1 (by norm_num)) (imul_nx (-74318201/400000000) (74318201/400000000) pt153.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4961147833/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7982356543/10000000000) := sin_encl2 _ (1319/256) (iadd (-4961147833/5000000000) (-7982356543/10000000000) (imul_py (-4523854639/5000000000) (-8856942931/10000000000) pt153.2 hd9.1 (by norm_num)) (imul_px (-218646597/2500000000) (218646597/2500000000) pt153.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2311231857/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6116940449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4961147833/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7982356543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (16050203/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (147150821/1250000000) := imul_nn (16050203/625000000) (147150821/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1909548037/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-354771/4000000) := imul_px (-1909548037/10000000000) (-354771/4000000) hp9 hs9 (by norm_num)
  have hS9 : (1055122641/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (14195629429/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4377586761/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-19612921/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1677719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp157 rp158 h1 h2
  have hx10r : (15095517611153529849/294400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2647322126374419261/51200000000000000) := imul_nn (15095517611153529849/294400000000000000) (2647322126374419261/51200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (1059111/1048576) (1510105/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (2509/2048) (225497/1048576) (by norm_num) hx10
  have hc10r : (1286905679/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1082364331/2000000000) := cos_encl2 _ (2509/2048) (isub (1286905679/10000000000) (1082364331/2000000000) (imul_nn (331018637/1000000000) (847135241/2500000000) pt156.1 hd10.1 (by norm_num)) (imul_px (-2023280691/10000000000) (2023280691/10000000000) pt156.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1057765911/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10137097447/10000000000) := sin_encl2 _ (2509/2048) (iadd (1057765911/1250000000) (10137097447/10000000000) (imul_nn (4595417693/5000000000) (9408389349/10000000000) pt156.2 hd10.1 (by norm_num)) (imul_px (-364354049/5000000000) (364354049/5000000000) pt156.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1286905679/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1082364331/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1057765911/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (10137097447/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2010787/156250000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (48118691/500000000) := imul_nn (2010787/156250000) (48118691/500000000) hp10 hc10 (by norm_num)
  have hi10 : (846211417/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (180266051/1000000000) := imul_nn (846211417/10000000000) (180266051/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (5404303573/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (15158003249/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1581792421/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (340919181/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1525199/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp160 rp161 h1 h2
  have hx11r : (78601808094663487803/1472000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (126817487292534622281/2355200000000000000) := imul_nn (78601808094663487803/1472000000000000000) (126817487292534622281/2355200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1642321/524288) (1877167/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3437/1024) (117423/524288) (by norm_num) hx11
  have hc11r : (-5123791381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9047534979/10000000000) := cos_encl2 _ (3437/1024) (isub (-5123791381/5000000000) (-9047534979/10000000000) (imul_py (-1954015637/2000000000) (-2381259889/2500000000) pt159.1 hd11.1 (by norm_num)) (imul_nx (-477504577/10000000000) (477504577/10000000000) pt159.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-33751609/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (21921789/2000000000) := sin_encl2 _ (3437/1024) (iadd (-33751609/78125000) (21921789/2000000000) (imul_py (-2132034773/10000000000) (-1039281117/5000000000) pt159.2 hd11.1 (by norm_num)) (imul_nx (-2188171179/10000000000) (2188171179/10000000000) pt159.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5123791381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9047534979/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-33751609/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (21921789/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-424147927/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-25703183/312500000) := imul_px (-424147927/2500000000) (-25703183/312500000) hp11 hc11 (by norm_num)
  have hi11 : (-715254101/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (9073439/5000000000) := imul_px (-715254101/10000000000) (9073439/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (741542373/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (14335501393/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4312108103/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1722742783/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-3583875349/10000000000) (0) hM hS11 (by norm_num)
  have e2 := imul_px (-96830189047/5000000000) (38684908953/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-4665627197/2500000000) (-282735013/312500000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-215906762231/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (29637388537/10000000000) := iadd (-215906762231/10000000000) (29637388537/10000000000) (iadd (-197244253443/10000000000) (38684908953/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (82565856711/10000000000) (321909673137/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (-841183/19531250) (539013513/2500000000) hM hI11 (by norm_num)
  have f3 := icmul (-7867795111/10000000000) (99807829/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (80210187001/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (41276019243/1250000000) := isub (80210187001/10000000000) (41276019243/1250000000) (isub (80409802659/10000000000) (322340358833/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (424147927/10000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-16061329671/10000000000) (25468483/625000000) hT hi11 (by norm_num)
  have hY := iadd (-16061329671/10000000000) (166328731/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-19048837819/5000000000) (-18316032329/10000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (-56709/125000000) (89406763/5000000000) hM hi11 (by norm_num)
  have hYI := isub (-9569122291/2500000000) (-18311495609/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2522478942619/5000000000) (-4958942009217/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (55671705163/5000000000) (22455417799/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (407873900637/10000000000) (855923371531/10000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-16061329671/10000000000) (25468483/625000000) hwi hi11 (by norm_num)
  have hZ := iadd (195906285483/5000000000) (856330867259/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-19048837819/5000000000) (-2289504041/2500000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (-4577511763/5000000000) (360842681679/10000000000) hw hi11 (by norm_num)
  have hZI := isub (-398940357317/10000000000) (-1496319/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-213354307007/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (11038852107/2500000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8634365937/1000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (69869275171/2000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_zero
  have hdI : (8634365937/1000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (3/4) (1) (264435/11776) (2777639/16777216) (0) (8634365937/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

end RB2_H2_c14
end EM

#print axioms EM.RB2_H2_c14.tile0
#print axioms EM.RB2_H2_c14.tile1
#print axioms EM.RB2_H2_c14.tile2
#print axioms EM.RB2_H2_c14.tile3
#print axioms EM.RB2_H2_c14.tile4
#print axioms EM.RB2_H2_c14.tile5
#print axioms EM.RB2_H2_c14.tile6
#print axioms EM.RB2_H2_c14.tile7
