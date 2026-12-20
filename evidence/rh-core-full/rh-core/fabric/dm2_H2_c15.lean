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
namespace RB2_H2_c15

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

theorem pt0 : ((-4984752447/5000000000) ≤ Real.cos (3137/1024) ∧ Real.cos (3137/1024) ≤ (-9969504893/10000000000)) ∧ ((97545837/1250000000) ≤ Real.sin (3137/1024) ∧ Real.sin (3137/1024) ≤ (780366697/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((9357792019/10000000000) ≤ Real.cos (6065/1024) ∧ Real.cos (6065/1024) ≤ (467889601/500000000)) ∧ ((-3525865643/10000000000) ≤ Real.sin (6065/1024) ∧ Real.sin (6065/1024) ≤ (-1762932821/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 4 4 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 3 4 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9877444633/10000000000) ≤ Real.cos (12547/2048) ∧ Real.cos (12547/2048) ≤ (4938722317/5000000000)) ∧ ((-1560797077/10000000000) ≤ Real.sin (12547/2048) ∧ Real.sin (12547/2048) ≤ (-390199269/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 4 4 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 3 4 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((202369163/1250000000) ≤ Real.cos (39/8) ∧ Real.cos (39/8) ≤ (323790661/2000000000)) ∧ ((-4934039679/5000000000) ≤ Real.sin (39/8) ∧ Real.sin (39/8) ≤ (-9868079357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 4 4 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 3 4 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2263508219/2500000000) ≤ Real.cos (173/64) ∧ Real.cos (173/64) ≤ (-72432263/80000000)) ∧ ((169821029/400000000) ≤ Real.sin (173/64) ∧ Real.sin (173/64) ≤ (2122762863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 4 4 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 3 4 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((9945475151/10000000000) ≤ Real.cos (6327/1024) ∧ Real.cos (6327/1024) ≤ (621592197/625000000)) ∧ ((-104284419/1000000000) ≤ Real.sin (6327/1024) ∧ Real.sin (6327/1024) ≤ (-1042844189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 4 4 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 3 4 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4862741197/5000000000) ≤ Real.cos (5953/2048) ∧ Real.cos (5953/2048) ≤ (-9725482393/10000000000)) ∧ ((116350679/500000000) ≤ Real.sin (5953/2048) ∧ Real.sin (5953/2048) ≤ (2327013581/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 8 (by norm_num) (1) 4 4 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 3 4 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1502707343/2000000000) ≤ Real.cos (89/16) ∧ Real.cos (89/16) ≤ (1878384179/2500000000)) ∧ ((-131979947/200000000) ≤ Real.sin (89/16) ∧ Real.sin (89/16) ≤ (-6598997349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 9 (by norm_num) (1) 4 4 (1864133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 3 4 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4999138507/5000000000) ≤ Real.cos (809/256) ∧ Real.cos (809/256) ≤ (-9998277013/10000000000)) ∧ ((-185625303/10000000000) ≤ Real.sin (809/256) ∧ Real.sin (809/256) ≤ (-92812651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 5 8 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 4 8 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((9787493753/10000000000) ≤ Real.cos (12445/2048) ∧ Real.cos (12445/2048) ≤ (4893746877/5000000000)) ∧ ((-256325173/1250000000) ≤ Real.sin (12445/2048) ∧ Real.sin (12445/2048) ≤ (-2050601383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 5 8 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 4 8 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((4996463107/5000000000) ≤ Real.cos (12945/2048) ∧ Real.cos (12945/2048) ≤ (1998585243/2000000000)) ∧ ((376066041/10000000000) ≤ Real.sin (12945/2048) ∧ Real.sin (12945/2048) ≤ (188033021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 5 8 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 4 8 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((3785201473/10000000000) ≤ Real.cos (5223/1024) ∧ Real.cos (5223/1024) ≤ (1892600737/5000000000)) ∧ ((-9255930521/10000000000) ≤ Real.sin (5223/1024) ∧ Real.sin (5223/1024) ≤ (-231398263/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 5 8 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 4 8 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9823838437/10000000000) ≤ Real.cos (6049/2048) ∧ Real.cos (6049/2048) ≤ (-2455959609/2500000000)) ∧ ((934371229/5000000000) ≤ Real.sin (6049/2048) ∧ Real.sin (6049/2048) ≤ (1868742459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 5 8 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 4 8 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((197185277/200000000) ≤ Real.cos (43/256) ∧ Real.cos (43/256) ≤ (9859263851/10000000000)) ∧ ((1671800323/10000000000) ≤ Real.sin (43/256) ∧ Real.sin (43/256) ≤ (417950081/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 5 8 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 4 8 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4992116857/5000000000) ≤ Real.cos (6549/2048) ∧ Real.cos (6549/2048) ≤ (-9984233713/10000000000)) ∧ ((-112263469/2000000000) ≤ Real.sin (6549/2048) ∧ Real.sin (6549/2048) ≤ (-17541167/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 5 8 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 4 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((915893527/1000000000) ≤ Real.cos (6011/1024) ∧ Real.cos (6011/1024) ≤ (9158935271/10000000000)) ∧ ((-4014212839/10000000000) ≤ Real.sin (6011/1024) ∧ Real.sin (6011/1024) ≤ (-2007106419/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 5 8 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 4 8 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-1978099569/5000000000) ≤ Real.cos (2025/1024) ∧ Real.cos (2025/1024) ≤ (-3956199137/10000000000)) ∧ ((574008957/625000000) ≤ Real.sin (2025/1024) ∧ Real.sin (2025/1024) ≤ (9184143313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 5 8 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 4 8 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-2707634299/5000000000) ≤ Real.cos (8479/2048) ∧ Real.cos (8479/2048) ≤ (-5415268597/10000000000)) ∧ ((-8406834483/10000000000) ≤ Real.sin (8479/2048) ∧ Real.sin (8479/2048) ≤ (-4203417241/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 5 8 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 4 8 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((985765649/1000000000) ≤ Real.cos (6261/1024) ∧ Real.cos (6261/1024) ≤ (9857656491/10000000000)) ∧ ((-1681252071/10000000000) ≤ Real.sin (6261/1024) ∧ Real.sin (6261/1024) ≤ (-168125207/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 5 8 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 4 8 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-2491288707/2500000000) ≤ Real.cos (6605/2048) ∧ Real.cos (6605/2048) ≤ (-9965154827/10000000000)) ∧ ((-417039943/5000000000) ≤ Real.sin (6605/2048) ∧ Real.sin (6605/2048) ≤ (-166815977/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((9945983167/10000000000) ≤ Real.cos (12655/2048) ∧ Real.cos (12655/2048) ≤ (155405987/156250000)) ∧ ((-1037987877/10000000000) ≤ Real.sin (12655/2048) ∧ Real.sin (12655/2048) ≤ (-259496969/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((4930445883/5000000000) ≤ Real.cos (171/1024) ∧ Real.cos (171/1024) ≤ (9860891767/10000000000)) ∧ ((83108567/500000000) ≤ Real.sin (171/1024) ∧ Real.sin (171/1024) ≤ (1662171341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((5125048177/10000000000) ≤ Real.cos (10753/2048) ∧ Real.cos (10753/2048) ≤ (2562524089/5000000000)) ∧ ((-4293421747/5000000000) ≤ Real.sin (10753/2048) ∧ Real.sin (10753/2048) ≤ (-8586843493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-9997899049/10000000000) ≤ Real.cos (799/256) ∧ Real.cos (799/256) ≤ (-1249737381/1250000000)) ∧ ((204974679/10000000000) ≤ Real.sin (799/256) ∧ Real.sin (799/256) ≤ (5124367/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((9174869/9765625) ≤ Real.cos (179/512) ∧ Real.cos (179/512) ≤ (9395065857/10000000000)) ∧ ((856327097/2500000000) ≤ Real.sin (179/512) ∧ Real.sin (179/512) ≤ (3425308389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-1210986619/1250000000) ≤ Real.cos (6947/2048) ∧ Real.cos (6947/2048) ≤ (-9687892951/10000000000)) ∧ ((-154928539/625000000) ≤ Real.sin (6947/2048) ∧ Real.sin (6947/2048) ≤ (-2478856623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((4892239721/5000000000) ≤ Real.cos (6221/1024) ∧ Real.cos (6221/1024) ≤ (9784479443/10000000000)) ∧ ((-258117041/1250000000) ≤ Real.sin (6221/1024) ∧ Real.sin (6221/1024) ≤ (-2064936327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-2911628177/5000000000) ≤ Real.cos (2245/1024) ∧ Real.cos (2245/1024) ≤ (-5823256353/10000000000)) ∧ ((127024317/156250000) ≤ Real.sin (2245/1024) ∧ Real.sin (2245/1024) ≤ (8129556289/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-3416006293/10000000000) ≤ Real.cos (8937/2048) ∧ Real.cos (8937/2048) ≤ (-854001573/2500000000)) ∧ ((-4699226027/5000000000) ≤ Real.sin (8937/2048) ∧ Real.sin (8937/2048) ≤ (-9398452053/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-9986855489/10000000000) ≤ Real.cos (6539/2048) ∧ Real.cos (6539/2048) ≤ (-156044617/156250000)) ∧ ((-256279853/5000000000) ≤ Real.sin (6539/2048) ∧ Real.sin (6539/2048) ≤ (-102511941/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((9879720359/10000000000) ≤ Real.cos (6275/1024) ∧ Real.cos (6275/1024) ≤ (246993009/250000000)) ∧ ((-309265299/2000000000) ≤ Real.sin (6275/1024) ∧ Real.sin (6275/1024) ≤ (-773163247/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((2486988803/2500000000) ≤ Real.cos (13077/2048) ∧ Real.cos (13077/2048) ≤ (9947955213/10000000000)) ∧ ((509457331/5000000000) ≤ Real.sin (13077/2048) ∧ Real.sin (13077/2048) ≤ (1018914663/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((4465483573/10000000000) ≤ Real.cos (10599/2048) ∧ Real.cos (10599/2048) ≤ (2232741787/5000000000)) ∧ ((-894759501/1000000000) ≤ Real.sin (10599/2048) ∧ Real.sin (10599/2048) ≤ (-8947595009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((-62162337/62500000) ≤ Real.cos (6221/2048) ∧ Real.cos (6221/2048) ≤ (-9945973919/10000000000)) ∧ ((1038076483/10000000000) ≤ Real.sin (6221/2048) ∧ Real.sin (6221/2048) ≤ (259519121/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((9667005779/10000000000) ≤ Real.cos (265/1024) ∧ Real.cos (265/1024) ≤ (483350289/500000000)) ∧ ((1279550629/5000000000) ≤ Real.sin (265/1024) ∧ Real.sin (265/1024) ≤ (2559101259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 6 8 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 5 8 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((-9882680867/10000000000) ≤ Real.cos (1687/512) ∧ Real.cos (1687/512) ≤ (-4941340433/5000000000)) ∧ ((-1527291361/10000000000) ≤ Real.sin (1687/512) ∧ Real.sin (1687/512) ≤ (-9545571/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 6 8 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 5 8 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((9521720431/10000000000) ≤ Real.cos (1529/256) ∧ Real.cos (1529/256) ≤ (595107527/625000000)) ∧ ((-3055624327/10000000000) ≤ Real.sin (1529/256) ∧ Real.sin (1529/256) ≤ (-1527812163/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 6 8 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 5 8 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((-4945370751/5000000000) ≤ Real.cos (6737/2048) ∧ Real.cos (6737/2048) ≤ (-9890741501/10000000000)) ∧ ((-1474188781/10000000000) ≤ Real.sin (6737/2048) ∧ Real.sin (6737/2048) ≤ (-73709439/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((999998953/1000000000) ≤ Real.cos (12865/2048) ∧ Real.cos (12865/2048) ≤ (9999989531/10000000000)) ∧ ((-2894051/2000000000) ≤ Real.sin (12865/2048) ∧ Real.sin (12865/2048) ≤ (-7235127/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((29887439/31250000) ≤ Real.cos (607/2048) ∧ Real.cos (607/2048) ≤ (9563980481/10000000000)) ∧ ((182541491/625000000) ≤ Real.sin (607/2048) ∧ Real.sin (607/2048) ≤ (2920663857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((3176859091/5000000000) ≤ Real.cos (11061/2048) ∧ Real.cos (11061/2048) ≤ (6353718183/10000000000)) ∧ ((-7722063537/10000000000) ≤ Real.sin (11061/2048) ∧ Real.sin (11061/2048) ≤ (-482628971/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-4946088211/5000000000) ≤ Real.cos (6735/2048) ∧ Real.cos (6735/2048) ≤ (-9892176421/10000000000)) ∧ ((-5720817/39062500) ≤ Real.sin (6735/2048) ∧ Real.sin (6735/2048) ≤ (-1464529151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((4309635041/5000000000) ≤ Real.cos (1089/2048) ∧ Real.cos (1089/2048) ≤ (8619270083/10000000000)) ∧ ((253516189/500000000) ≤ Real.sin (1089/2048) ∧ Real.sin (1089/2048) ≤ (5070323781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-9028924877/10000000000) ≤ Real.cos (459/128) ∧ Real.cos (459/128) ≤ (-2257231219/2500000000)) ∧ ((-2149332197/5000000000) ≤ Real.sin (459/128) ∧ Real.sin (459/128) ≤ (-4298664393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((1999991521/2000000000) ≤ Real.cos (6431/1024) ∧ Real.cos (6431/1024) ≤ (4999978803/5000000000)) ∧ ((-454979/156250000) ≤ Real.sin (6431/1024) ∧ Real.sin (6431/1024) ≤ (-5823731/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-475253/640000) ≤ Real.cos (4931/2048) ∧ Real.cos (4931/2048) ≤ (-1856457031/2500000000)) ∧ ((837192823/1250000000) ≤ Real.sin (4931/2048) ∧ Real.sin (4931/2048) ≤ (1339508517/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-77610617/625000000) ≤ Real.cos (2349/512) ∧ Real.cos (2349/512) ≤ (-1241769871/10000000000)) ∧ ((-620162553/625000000) ≤ Real.sin (2349/512) ∧ Real.sin (2349/512) ≤ (-9922600847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-4887111839/5000000000) ≤ Real.cos (3435/1024) ∧ Real.cos (3435/1024) ≤ (-9774223677/10000000000)) ∧ ((-1056474267/5000000000) ≤ Real.sin (3435/1024) ∧ Real.sin (3435/1024) ≤ (-2112948533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((4974481741/5000000000) ≤ Real.cos (207/2048) ∧ Real.cos (207/2048) ≤ (9948963483/10000000000)) ∧ ((1009022109/10000000000) ≤ Real.sin (207/2048) ∧ Real.sin (207/2048) ≤ (100902211/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((9107163293/10000000000) ≤ Real.cos (109/256) ∧ Real.cos (109/256) ≤ (4553581647/5000000000)) ∧ ((258145253/625000000) ≤ Real.sin (109/256) ∧ Real.sin (109/256) ≤ (4130324049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((1859738657/2500000000) ≤ Real.cos (11369/2048) ∧ Real.cos (11369/2048) ≤ (7438954629/10000000000)) ∧ ((-835369997/1250000000) ≤ Real.sin (11369/2048) ∧ Real.sin (11369/2048) ≤ (-267318399/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-4755569133/5000000000) ≤ Real.cos (7077/2048) ∧ Real.cos (7077/2048) ≤ (-1902227653/2000000000)) ∧ ((-77210139/250000000) ≤ Real.sin (7077/2048) ∧ Real.sin (7077/2048) ≤ (-3088405559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((3780775329/5000000000) ≤ Real.cos (1461/2048) ∧ Real.cos (1461/2048) ≤ (7561550659/10000000000)) ∧ ((1635981197/2500000000) ≤ Real.sin (1461/2048) ∧ Real.sin (1461/2048) ≤ (6543924789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-250900903/312500000) ≤ Real.cos (3871/1024) ∧ Real.cos (3871/1024) ≤ (-1605765779/2000000000)) ∧ ((-1490341961/2500000000) ≤ Real.sin (3871/1024) ∧ Real.sin (3871/1024) ≤ (-5961367843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((2448848341/2500000000) ≤ Real.cos (415/2048) ∧ Real.cos (415/2048) ≤ (1959078673/2000000000)) ∧ ((2012527971/10000000000) ≤ Real.sin (415/2048) ∧ Real.sin (415/2048) ≤ (503131993/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-8682987313/10000000000) ≤ Real.cos (5371/2048) ∧ Real.cos (5371/2048) ≤ (-542686707/625000000)) ∧ ((4960416447/10000000000) ≤ Real.sin (5371/2048) ∧ Real.sin (5371/2048) ≤ (77506507/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((197944321/2000000000) ≤ Real.cos (4927/1024) ∧ Real.cos (4927/1024) ≤ (494860803/5000000000)) ∧ ((-9950902027/10000000000) ≤ Real.sin (4927/1024) ∧ Real.sin (4927/1024) ≤ (-4975451013/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-9837229883/10000000000) ≤ Real.cos (1701/512) ∧ Real.cos (1701/512) ≤ (-4918614941/5000000000)) ∧ ((-449229079/2500000000) ≤ Real.sin (1701/512) ∧ Real.sin (1701/512) ≤ (-359383263/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((2496897789/2500000000) ≤ Real.cos (6485/1024) ∧ Real.cos (6485/1024) ≤ (9987591157/10000000000)) ∧ ((124504739/2500000000) ≤ Real.sin (6485/1024) ∧ Real.sin (6485/1024) ≤ (498018957/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((9356006383/10000000000) ≤ Real.cos (739/2048) ∧ Real.cos (739/2048) ≤ (584750399/625000000)) ∧ ((88265029/250000000) ≤ Real.sin (739/2048) ∧ Real.sin (739/2048) ≤ (3530601161/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((864484943/1250000000) ≤ Real.cos (11215/2048) ∧ Real.cos (11215/2048) ≤ (1383175909/2000000000)) ∧ ((-1805730637/2500000000) ≤ Real.sin (11215/2048) ∧ Real.sin (11215/2048) ≤ (-7222922547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-1947114777/2000000000) ≤ Real.cos (3453/1024) ∧ Real.cos (3453/1024) ≤ (-2433893471/2500000000)) ∧ ((-114221289/500000000) ≤ Real.sin (3453/1024) ∧ Real.sin (3453/1024) ≤ (-2284425779/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((8123891613/10000000000) ≤ Real.cos (1275/2048) ∧ Real.cos (1275/2048) ≤ (4061945807/5000000000)) ∧ ((5831156407/10000000000) ≤ Real.sin (1275/2048) ∧ Real.sin (1275/2048) ≤ (728894551/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-342771963/400000000) ≤ Real.cos (7543/2048) ∧ Real.cos (7543/2048) ≤ (-4284649537/5000000000)) ∧ ((-644291197/1250000000) ≤ Real.sin (7543/2048) ∧ Real.sin (7543/2048) ≤ (-206173183/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((9950413147/10000000000) ≤ Real.cos (817/128) ∧ Real.cos (817/128) ≤ (2487603287/2500000000)) ∧ ((19892493/200000000) ≤ Real.sin (817/128) ∧ Real.sin (817/128) ≤ (994624651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-9933105739/10000000000) ≤ Real.cos (6671/2048) ∧ Real.cos (6671/2048) ≤ (-4966552869/5000000000)) ∧ ((-1154733907/10000000000) ≤ Real.sin (6671/2048) ∧ Real.sin (6671/2048) ≤ (-577366953/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((249652701/250000000) ≤ Real.cos (1595/256) ∧ Real.cos (1595/256) ≤ (9986108041/10000000000)) ∧ ((-263460719/5000000000) ≤ Real.sin (1595/256) ∧ Real.sin (1595/256) ≤ (-526921437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((9733317921/10000000000) ≤ Real.cos (6671/1024) ∧ Real.cos (6671/1024) ≤ (4866658961/5000000000)) ∧ ((1147009399/5000000000) ≤ Real.sin (6671/1024) ∧ Real.sin (6671/1024) ≤ (2294018799/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((2877823847/5000000000) ≤ Real.cos (10907/2048) ∧ Real.cos (10907/2048) ≤ (1151129539/2000000000)) ∧ ((-8177561961/10000000000) ≤ Real.sin (10907/2048) ∧ Real.sin (10907/2048) ≤ (-204439049/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-2495040833/2500000000) ≤ Real.cos (6563/2048) ∧ Real.cos (6563/2048) ≤ (-9980163331/10000000000)) ∧ ((-19673603/312500000) ≤ Real.sin (6563/2048) ∧ Real.sin (6563/2048) ≤ (-125911059/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((2261421397/2500000000) ≤ Real.cos (451/1024) ∧ Real.cos (451/1024) ≤ (9045685589/10000000000)) ∧ ((2131640931/5000000000) ≤ Real.sin (451/1024) ∧ Real.sin (451/1024) ≤ (4263281863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-2350426909/2500000000) ≤ Real.cos (3573/1024) ∧ Real.cos (3573/1024) ≤ (-1880341527/2000000000)) ∧ ((-212939743/625000000) ≤ Real.sin (3573/1024) ∧ Real.sin (3573/1024) ≤ (-3407035887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((9944452007/10000000000) ≤ Real.cos (3163/512) ∧ Real.cos (3163/512) ≤ (1243056501/1250000000)) ∧ ((-1052556069/10000000000) ≤ Real.sin (3163/512) ∧ Real.sin (3163/512) ≤ (-263139017/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-6661303631/10000000000) ≤ Real.cos (2355/1024) ∧ Real.cos (2355/1024) ≤ (-666130363/1000000000)) ∧ ((7458353299/10000000000) ≤ Real.sin (2355/1024) ∧ Real.sin (2355/1024) ≤ (74583533/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (1677719/16777216) ≤ (((10:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 10 (by norm_num) (1) 4 4 (1677719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 3 4 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (264435/11776) ≤ t) (h4 : t ≤ (133317/5888)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (264435/11776) ≤ t ∧ t ≤ (133317/5888) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (18329237469112286709/1177600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (46204151335414353189/2944000000000000000) := imul_nn (18329237469112286709/1177600000000000000) (46204151335414353189/2944000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1572097/524288) (1640191/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3137/1024) (34047/524288) (by norm_num) hx2
  have hc2r : (-10020181517/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4948903439/5000000000) := cos_encl2 _ (3137/1024) (isub (-10020181517/10000000000) (-4948903439/5000000000) (imul_py (-4984752447/5000000000) (-9948483501/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-50676623/10000000000) (50676623/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (26261317/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (28555627/200000000) := sin_encl2 _ (3137/1024) (iadd (26261317/2000000000) (28555627/200000000) (imul_nn (389360619/5000000000) (780366697/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-647414653/10000000000) (647414653/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10020181517/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4948903439/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (26261317/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (28555627/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5958037179/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4948902259/10000000000) := imul_px (-5958037179/10000000000) (-4948902259/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (16413319/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (848964099/10000000000) := imul_nn (16413319/2500000000) (848964099/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4041962821/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5051097741/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (16413319/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (848964099/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (29051154055370521443/1177600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (146463694488484939683/5888000000000000000) := imul_nn (29051154055370521443/1177600000000000000) (146463694488484939683/5888000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (6102963/1048576) (6318157/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (6065/1024) (107597/1048576) (by norm_num) hx3
  have hc3r : (2236682133/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9719589893/10000000000) := cos_encl2 _ (6065/1024) (isub (2236682133/2500000000) (9719589893/10000000000) (imul_nn (1861705281/2000000000) (467889601/500000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-361797873/10000000000) (361797873/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2243046017/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2547076759/10000000000) := sin_encl2 _ (6065/1024) (iadd (-2243046017/5000000000) (-2547076759/10000000000) (imul_py (-3525865643/10000000000) (-70146063/200000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-960226391/10000000000) (960226391/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2236682133/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (9719589893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2243046017/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2547076759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2982241599/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4263901439/10000000000) := imul_nn (2982241599/10000000000) (4263901439/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-196801043/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-53064077/625000000) := imul_px (-196801043/1000000000) (-53064077/625000000) hp3 hs3 (by norm_num)
  have hS3 : (351210221/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (465749959/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-951178577/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-61133/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (36658474938249165873/1177600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (9240830267076951363/294400000000000000) := imul_nn (36658474938249165873/1177600000000000000) (9240830267076951363/294400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (6288285/1048576) (6559843/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12547/2048) (135779/1048576) (by norm_num) hx4
  have hc4r : (4796264599/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10079550601/10000000000) := cos_encl2 _ (12547/2048) (isub (4796264599/5000000000) (10079550601/10000000000) (imul_nn (1958927033/2000000000) (4938722317/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-202105967/10000000000) (202105967/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2839816963/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53738389/2000000000) := sin_encl2 _ (12547/2048) (iadd (-2839816963/10000000000) (-53738389/2000000000) (imul_py (-1560797077/10000000000) (-1547711831/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-639509943/5000000000) (639509943/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4796264599/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10079550601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2839816963/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-53738389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (479626231/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (890915183/2500000000) := imul_nn (479626231/2000000000) (890915183/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-502013661/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-33586477/5000000000) := imul_px (-502013661/5000000000) (-33586477/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (376893423/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1609832489/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-726596119/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-67234087/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (85118342874852903129/2355200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (21456543417209556183/588800000000000000) := imul_nn (85118342874852903129/2355200000000000000) (21456543417209556183/588800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (77409/16384) (82335/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (39/8) (2463/16384) (by norm_num) hx5
  have hc5r : (117195629/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (775604407/2500000000) := cos_encl2 _ (39/8) (isub (117195629/10000000000) (775604407/2500000000) (imul_nn (100041247/625000000) (323790661/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1483464323/10000000000) (1483464323/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2022291189/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4756599239/5000000000) := sin_encl2 _ (39/8) (iadd (-2022291189/2000000000) (-4756599239/5000000000) (imul_py (-4934039679/5000000000) (-1951315013/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-243376587/10000000000) (243376587/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (117195629/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (775604407/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2022291189/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4756599239/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2343911/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (927839673/10000000000) := imul_nn (2343911/1000000000) (927839673/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3024031931/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-118914903/625000000) := imul_px (-3024031931/10000000000) (-118914903/625000000) hp5 hs5 (by norm_num)
  have hS5 : (1889154937/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2761299917/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-5930416407/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-393974507/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (94760783049014748327/2355200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (47774399431839052113/1177600000000000000) := imul_nn (94760783049014748327/2355200000000000000) (47774399431839052113/1177600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (332345/131072) (376263/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (173/64) (21959/131072) (by norm_num) hx6
  have hc6r : (-9765302251/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8215701017/10000000000) := cos_encl2 _ (173/64) (isub (-9765302251/10000000000) (-8215701017/10000000000) (imul_py (-2263508219/2500000000) (-1115871299/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-1138031/16000000) (1138031/16000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (2669087659/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2881191467/5000000000) := sin_encl2 _ (173/64) (iadd (2669087659/10000000000) (2881191467/5000000000) (imul_nn (4185944867/10000000000) (2122762863/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-189607151/1250000000) (189607151/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-9765302251/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8215701017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (2669087659/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2881191467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-636813837/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-342320549/2500000000) := imul_px (-636813837/2500000000) (-342320549/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (222423759/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (751551789/5000000000) := imul_nn (222423759/5000000000) (751551789/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (6898519337/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12437217389/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5485568889/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-466768957/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (102913350053038942173/2355200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (64855725835431487167/1472000000000000000) := imul_nn (102913350053038942173/2355200000000000000) (64855725835431487167/1472000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1572059/262144) (1667365/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (6327/1024) (47653/262144) (by norm_num) hx7
  have hc7r : (9591582907/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5067522607/5000000000) := cos_encl2 _ (6327/1024) (isub (9591582907/10000000000) (5067522607/5000000000) (imul_nn (9781152969/10000000000) (621592197/625000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-94785031/5000000000) (94785031/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-570150051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (782292067/10000000000) := sin_encl2 _ (6327/1024) (iadd (-570150051/2000000000) (782292067/10000000000) (imul_py (-104284419/1000000000) (-512806999/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-361581213/2000000000) (361581213/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9591582907/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (5067522607/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-570150051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (782292067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (171278113/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1177531263/5000000000) := imul_nn (171278113/1250000000) (1177531263/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-331211897/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (11361239/625000000) := imul_px (-331211897/5000000000) (11361239/625000000) hp7 hs7 (by norm_num)
  have hS7 : (8268744241/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2958455983/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6147992683/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-284989133/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (109975424814772037187/2355200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (277224908012249481459/5888000000000000000) := imul_nn (109975424814772037187/2355200000000000000) (277224908012249481459/5888000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (2844185/1048576) (3251687/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5953/2048) (203751/1048576) (by norm_num) hx8
  have hc8r : (-15902577/15625000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9089712061/10000000000) := cos_encl2 _ (5953/2048) (isub (-15902577/15625000) (-9089712061/10000000000) (imul_py (-4862741197/5000000000) (-9541878947/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-226083443/5000000000) (226083443/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (196651983/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4216792447/10000000000) := sin_encl2 _ (5953/2048) (iadd (196651983/5000000000) (4216792447/10000000000) (imul_nn (142692677/625000000) (2327013581/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-944889433/5000000000) (944889433/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-15902577/15625000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9089712061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (196651983/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4216792447/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2139588899/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-284053231/2500000000) := imul_px (-2139588899/10000000000) (-284053231/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (12290737/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (443236059/5000000000) := imul_nn (12290737/2500000000) (443236059/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (3064577671/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (13656066991/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1219765947/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (120296597/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (29051154055382791227/588800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (292927388976851627187/5888000000000000000) := imul_nn (29051154055382791227/588800000000000000) (292927388976851627187/5888000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (5617529/1048576) (6047879/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (89/16) (215175/1048576) (by norm_num) hx9
  have hc9r : (3000590063/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1773539263/2000000000) := cos_encl2 _ (89/16) (isub (3000590063/5000000000) (1773539263/2000000000) (imul_nn (294213589/400000000) (1878384179/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-1354159599/10000000000) (1354159599/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-814082671/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2459113281/5000000000) := sin_encl2 _ (89/16) (iadd (-814082671/1000000000) (-2459113281/5000000000) (imul_py (-131979947/200000000) (-3230027961/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-19272867/125000000) (19272867/125000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3000590063/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1773539263/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-814082671/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2459113281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (166699259/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (341318031/2000000000) := imul_nn (166699259/2500000000) (341318031/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-313340787/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-546468999/10000000000) := imul_px (-313340787/2000000000) (-546468999/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3397976189/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7681328573/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-766553367/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27506993/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-3840664287/10000000000) (0) hM hS9 (by norm_num)
  have e2 := imul_px (-86782095133/5000000000) (622817559/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (1500293331/2500000000) (3071862279/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-171403681229/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (16604946513/10000000000) := iadd (-171403681229/10000000000) (16604946513/10000000000) (iadd (-177404854553/10000000000) (622817559/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (152605949989/10000000000) (347843641769/10000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (-13753497/10000000000) (958191709/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (-2820067083/2000000000) (-4918220991/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (77803893781/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (361957730681/10000000000) := isub (77803893781/5000000000) (361957730681/10000000000) (isub (150689566571/10000000000) (173928697633/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-426647539/10000000000) (0) hM hr9 (by norm_num)
  have u2 := imul_px (-35473551037/10000000000) (-6135594843/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-2243762411/625000000) (-6135594843/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1497320603/1000000000) (38640876307/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (0) (24479749/625000000) hM hi9 (by norm_num)
  have hYI := isub (7290765023/5000000000) (38640876307/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-5129171165943/10000000000) (-5042457885237/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (56138544497/5000000000) (226421535327/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-875339301511/10000000000) (-336229597203/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-35473551037/10000000000) (-6135594843/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-227703213137/2500000000) (-171182596023/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1497320603/2000000000) (38640876307/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (34444336413/1250000000) (401794632449/5000000000) hw hi9 (by norm_num)
  have hZI := isub (-796102661883/10000000000) (-236913814997/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-6948061549/400000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (31384997727/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8057251779/625000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (352473319223/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_zero
  have hdI : (8057251779/625000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (3/4) (1) (133317/5888) (3228779/16777216) (0) (8057251779/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (133317/5888) ≤ t) (h4 : t ≤ (535467/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (133317/5888) ≤ t ∧ t ≤ (535467/23552) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (46204151335293034719/2944000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (185578720666684049739/11776000000000000000) := imul_nn (46204151335293034719/2944000000000000000) (185578720666684049739/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (3279545/1048576) (3347783/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (809/256) (34119/1048576) (by norm_num) hx2
  have hc2r : (-10004316967/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998694423/1000000000) := cos_encl2 _ (809/256) (isub (-10004316967/10000000000) (-998694423/1000000000) (imul_py (-4999138507/5000000000) (-9992984183/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_nx (-6039953/10000000000) (6039953/10000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-25547669/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (139801041/10000000000) := sin_encl2 _ (809/256) (iadd (-25547669/500000000) (139801041/10000000000) (imul_py (-185625303/10000000000) (-46381759/2500000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-325328077/10000000000) (325328077/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10004316967/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-998694423/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-25547669/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (139801041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7074122037/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-809466321/1250000000) := imul_px (-7074122037/10000000000) (-809466321/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-180649343/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6178393/625000000) := imul_px (-180649343/5000000000) (6178393/625000000) hp2 hs2 (by norm_num)
  have hS2 : (2925877963/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (440533679/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-180649343/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6178393/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (73231847244121084713/2944000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (588270626376722887533/23552000000000000000) := imul_nn (73231847244121084713/2944000000000000000) (588270626376722887533/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1579509/262144) (1606411/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (12445/2048) (13451/262144) (by norm_num) hx3
  have hc3r : (4834694869/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9892713173/10000000000) := cos_encl2 _ (12445/2048) (isub (4834694869/5000000000) (9892713173/10000000000) (imul_nn (9774609157/10000000000) (4893746877/5000000000) pt27.1 hd3.1 (by norm_num)) (imul_nx (-105219419/10000000000) (105219419/10000000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2552812301/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1545690983/10000000000) := sin_encl2 _ (12445/2048) (iadd (-2552812301/10000000000) (-1545690983/10000000000) (imul_py (-256325173/1250000000) (-20479019/100000000) pt27.2 hd3.1 (by norm_num)) (imul_px (-502210917/10000000000) (502210917/10000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4834694869/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (9892713173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2552812301/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1545690983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2433145793/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (142789057/250000000) := imul_nn (2433145793/5000000000) (142789057/250000000) hp3 hc3 (by norm_num)
  have hi3 : (-14738673/100000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-388948177/5000000000) := imul_px (-14738673/100000000) (-388948177/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (7792169549/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (288619741/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-917582993/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-339521033/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (92408302670648061843/2944000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (37115744133313035213/1177600000000000000) := imul_nn (92408302670648061843/2944000000000000000) (37115744133313035213/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (3279917/524288) (3347923/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12945/2048) (34003/524288) (by norm_num) hx4
  have hc4r : (4973759941/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2003463239/2000000000) := cos_encl2 _ (12945/2048) (isub (4973759941/5000000000) (2003463239/2000000000) (imul_nn (4985954931/5000000000) (1998585243/2000000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-1219499/500000000) (1219499/500000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-54564371/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (64010189/625000000) := sin_encl2 _ (12945/2048) (iadd (-54564371/2000000000) (64010189/625000000) (imul_nn (375275127/10000000000) (188033021/5000000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-324048491/5000000000) (324048491/5000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4973759941/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2003463239/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-54564371/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (64010189/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4182415483/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1252164823/2500000000) := imul_nn (4182415483/10000000000) (1252164823/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-136410961/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (102416327/2000000000) := imul_px (-136410961/10000000000) (102416327/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1496823129/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3561122751/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1971576947/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-166960431/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (214565434171852524939/5888000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (86180089065782679033/2355200000000000000) := imul_nn (214565434171852524939/5888000000000000000) (86180089065782679033/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (2634657/524288) (2713695/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5223/1024) (39519/524288) (by norm_num) hx5
  have hc5r : (3076768691/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (224144061/500000000) := cos_encl2 _ (5223/1024) (isub (3076768691/10000000000) (224144061/500000000) (imul_nn (3774448437/10000000000) (1892600737/5000000000) pt33.1 hd5.1 (by norm_num)) (imul_nx (-348839873/5000000000) (348839873/5000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9541245801/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8944320907/10000000000) := sin_encl2 _ (5223/1024) (iadd (-9541245801/10000000000) (-8944320907/10000000000) (imul_py (-9255930521/10000000000) (-9229636187/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_px (-3566441/125000000) (3566441/125000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (3076768691/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (224144061/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9541245801/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8944320907/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1125222561/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2004806207/10000000000) := imul_nn (1125222561/10000000000) (2004806207/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-266686031/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-130843137/400000000) := imul_px (-266686031/625000000) (-130843137/400000000) hp5 hs5 (by norm_num)
  have hS5 : (13099807593/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16249297211/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6238553443/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-429754857/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (238871997158952090357/5888000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (191885613541923098463/4710400000000000000) := imul_nn (238871997158952090357/5888000000000000000) (191885613541923098463/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (3009145/1048576) (3185031/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6049/2048) (87943/1048576) (by norm_num) hx6
  have hc6r : (-4990283981/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4816279221/5000000000) := cos_encl2 _ (6049/2048) (isub (-4990283981/5000000000) (-4816279221/5000000000) (imul_py (-9823838437/10000000000) (-9789287967/10000000000) pt36.1 hd6.1 (by norm_num)) (imul_px (-6269181/400000000) (6269181/400000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1038254771/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2692657773/10000000000) := sin_encl2 _ (6049/2048) (iadd (1038254771/10000000000) (2692657773/10000000000) (imul_nn (372434017/2000000000) (1868742459/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_nx (-411957657/5000000000) (411957657/5000000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-4990283981/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4816279221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1038254771/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2692657773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-4074551147/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-12278829/39062500) := imul_px (-4074551147/10000000000) (-12278829/39062500) hp6 hc6 (by norm_num)
  have hi6 : (84703081/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (549636647/5000000000) := imul_nn (84703081/2500000000) (549636647/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4512628223/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13105916987/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5899741119/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1169382781/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (259422903341482645143/5888000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (260492667446169596817/5888000000000000000) := imul_nn (259422903341482645143/5888000000000000000) (260492667446169596817/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 7 (80681/1048576) (271575/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (43/256) (95447/1048576) (by norm_num) hx7
  have hc7r : (2416560651/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2002288013/2000000000) := cos_encl2 _ (43/256) (isub (2416560651/2500000000) (2002288013/2000000000) (imul_nn (4909209409/5000000000) (9859263851/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-76088107/5000000000) (76088107/5000000000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (47964463/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (642310823/2500000000) := sin_encl2 _ (43/256) (iadd (47964463/625000000) (642310823/2500000000) (imul_nn (208109297/1250000000) (417950081/2500000000) pt39.2 hd7.1 (by norm_num)) (imul_px (-112180371/1250000000) (112180371/1250000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2416560651/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2002288013/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (47964463/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (642310823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (71616187/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1891985049/5000000000) := imul_nn (71616187/250000000) (1891985049/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (113716391/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (485541527/5000000000) := imul_nn (113716391/5000000000) (485541527/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (5944951963/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3377977417/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5672308337/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-341920627/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp43 rp44 h1 h2
  have hx8r : (277224908012006044617/5888000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1113472323999153844509/23552000000000000000) := imul_nn (277224908012006044617/5888000000000000000) (1113472323999153844509/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (3251223/1048576) (3454953/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6549/2048) (101865/1048576) (by norm_num) hx8
  have hc8r : (-10038763469/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4941295797/5000000000) := cos_encl2 _ (6549/2048) (isub (-10038763469/10000000000) (-4941295797/5000000000) (imul_py (-4992116857/5000000000) (-9937121349/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_nx (-10905951/2000000000) (10905951/2000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-191405757/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (205630021/5000000000) := sin_encl2 _ (6549/2048) (iadd (-191405757/1250000000) (205630021/5000000000) (imul_py (-112263469/2000000000) (-558668669/10000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-969928711/10000000000) (969928711/10000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10038763469/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4941295797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-191405757/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (205630021/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3549240297/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2694258903/10000000000) := imul_px (-3549240297/10000000000) (-2694258903/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-270688727/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (72701221/5000000000) := imul_px (-270688727/5000000000) (72701221/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (8340663629/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7097814091/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-6213685791/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-611140033/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp46 rp47 h1 h2
  have hx9r : (73231847244152014257/1472000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1176541252752970815837/23552000000000000000) := imul_nn (73231847244152014257/1472000000000000000) (1176541252752970815837/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1511909/262144) (1565723/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (6011/1024) (26907/262144) (by norm_num) hx9
  have hc9r : (2174665427/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196370293/1250000000) := cos_encl2 _ (6011/1024) (isub (2174665427/2500000000) (1196370293/1250000000) (imul_nn (9110688781/10000000000) (9158935271/10000000000) pt45.1 hd9.1 (by norm_num)) (imul_nx (-412027073/10000000000) (412027073/10000000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4954304817/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1526487603/5000000000) := sin_encl2 _ (6011/1024) (iadd (-4954304817/10000000000) (-1526487603/5000000000) (imul_py (-4014212839/10000000000) (-249566699/625000000) pt45.2 hd9.1 (by norm_num)) (imul_px (-470045989/5000000000) (470045989/5000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2174665427/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1196370293/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4954304817/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1526487603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2203183417/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (3190322303/10000000000) := imul_nn (2203183417/10000000000) (3190322303/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1651435727/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-38662639/500000000) := imul_px (-1651435727/10000000000) (-38662639/500000000) hp9 hs9 (by norm_num)
  have hS9 : (5271923523/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3477190097/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3932560759/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-997766423/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (30697373684256244587/588800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26803441999798271001/512000000000000000) := imul_nn (30697373684256244587/588800000000000000) (26803441999798271001/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (980417/524288) (1093183/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (2025/1024) (56383/524288) (by norm_num) hx10
  have hc10r : (-4943880627/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92051261/312500000) := cos_encl2 _ (2025/1024) (isub (-4943880627/10000000000) (-92051261/312500000) (imul_py (-1978099569/5000000000) (-3933321841/10000000000) pt48.1 hd10.1 (by norm_num)) (imul_px (-987681489/10000000000) (987681489/10000000000) pt48.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (8705576953/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9609601031/10000000000) := sin_encl2 _ (2025/1024) (iadd (8705576953/10000000000) (9609601031/10000000000) (imul_nn (9131034671/10000000000) (9184143313/10000000000) pt48.2 hd10.1 (by norm_num)) (imul_nx (-212728859/5000000000) (212728859/5000000000) pt48.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-4943880627/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-92051261/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (8705576953/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (9609601031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1563393053/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-6985209/100000000) := imul_px (-1563393053/10000000000) (-6985209/100000000) hp10 hc10 (by norm_num)
  have hi10 : (2064416129/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1519412039/5000000000) := imul_nn (2064416129/10000000000) (1519412039/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (8980453993/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3337485917/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-5800705389/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32602851/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp52 rp53 h1 h2
  have hx11r : (159840102041767754289/2944000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1283993788040002960821/23552000000000000000) := imul_nn (159840102041767754289/2944000000000000000) (1283993788040002960821/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2111845/524288) (2229403/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (8479/2048) (58779/524288) (by norm_num) hx11
  have hc11r : (-6357776007/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-554841079/1250000000) := cos_encl2 _ (8479/2048) (isub (-6357776007/10000000000) (-554841079/1250000000) (imul_py (-2707634299/5000000000) (-5381236041/10000000000) pt51.1 hd11.1 (by norm_num)) (imul_nx (-942507409/10000000000) (942507409/10000000000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-4506975661/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3873442213/5000000000) := sin_encl2 _ (8479/2048) (iadd (-4506975661/5000000000) (-3873442213/5000000000) (imul_py (-8406834483/10000000000) (-1670800253/2000000000) pt51.2 hd11.1 (by norm_num)) (imul_nx (-607116839/10000000000) (607116839/10000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-6357776007/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-554841079/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-4506975661/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3873442213/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-59904449/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-49585863/500000000) := imul_px (-59904449/312500000) (-49585863/500000000) hp11 hc11 (by norm_num)
  have hi11 : (-2717809683/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-432709433/2500000000) := imul_px (-2717809683/10000000000) (-432709433/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (56508093/80000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (627828493/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-66550899/78125000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1375093/20000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp55 rp56 h1 h2
  have hx12r : (331280299829661877971/5888000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1330585509042509168031/23552000000000000000) := imul_nn (331280299829661877971/5888000000000000000) (1330585509042509168031/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (1572379/262144) (1633253/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (6261/1024) (30437/262144) (by norm_num) hx12
  have hc12r : (4798001987/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10052863207/10000000000) := cos_encl2 _ (6261/1024) (isub (4798001987/5000000000) (10052863207/10000000000) (imul_nn (979121069/1000000000) (9857656491/10000000000) pt54.1 hd12.1 (by norm_num)) (imul_nx (-48801679/2500000000) (48801679/2500000000) pt54.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2825804267/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-525367349/10000000000) := sin_encl2 _ (6261/1024) (iadd (-2825804267/10000000000) (-525367349/10000000000) (imul_py (-1681252071/10000000000) (-333983909/2000000000) pt54.2 hd12.1 (by norm_num)) (imul_px (-286138049/2500000000) (286138049/2500000000) pt54.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (4798001987/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (10052863207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2825804267/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-525367349/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (507623619/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (580402677/2000000000) := imul_nn (507623619/2500000000) (580402677/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-407869959/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-55583319/5000000000) := imul_px (-407869959/5000000000) (-55583319/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (9094006101/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1859772571/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-933425499/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-399356569/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1859772571/2000000000) (-3410252287/10000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-106109577037/5000000000) (-18084585499/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (1522870857/625000000) (1741208031/500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-197152083217/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (6664661417/5000000000) := iadd (-197152083217/10000000000) (6664661417/5000000000) (iadd (-221518016929/10000000000) (-10747418893/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (41181576473/2000000000) (422828990861/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (149758713/5000000000) (933425499/2000000000) hM hI12 (by norm_num)
  have f3 := icmul (-1223609877/1250000000) (-166749957/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (101287377263/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (432318352451/10000000000) := isub (101287377263/5000000000) (432318352451/10000000000) (isub (20124075487/1000000000) (84505894687/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1451006693/10000000000) (-190358857/2500000000) hM hr12 (by norm_num)
  have u2 := imul_px (-18546272363/10000000000) (-503410417/2000000000) hT hi12 (by norm_num)
  have hY := iadd (-1249829941/625000000) (-3278487513/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5746845959/1250000000) (65978787417/10000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (41687489/10000000000) (407869959/10000000000) hM hi12 (by norm_num)
  have hYI := isub (45566897713/10000000000) (8242137491/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1293041083263/2500000000) (-2564273082971/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (56838803499/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-750484506197/5000000000) (-208269693197/2000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-4636568091/10000000000) (0) hwi hi12 (by norm_num)
  have hZ := iadd (-301121116097/2000000000) (-208269693197/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (3298939371/2000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (57012323509/10000000000) (421914090893/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-421914090893/10000000000) (-20258813327/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-20596843377/1000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (16096375793/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (166676245597/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (102313382797/2500000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_zero
  have hdI : (166676245597/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (1/2) (5/8) (535467/23552) (151349/524288) (0) (166676245597/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (535467/23552) ≤ t) (h4 : t ≤ (268833/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (535467/23552) ≤ t ∧ t ≤ (268833/11776) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (185578720666196774769/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (93170417995855343361/5888000000000000000) := imul_nn (185578720666196774769/11776000000000000000) (93170417995855343361/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1673889/524288) (1707871/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6605/2048) (16991/524288) (by norm_num) hx2
  have hc2r : (-999218549/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2483222787/2500000000) := cos_encl2 _ (6605/2048) (isub (-999218549/1000000000) (-2483222787/2500000000) (imul_py (-2491288707/2500000000) (-995992181/1000000000) pt57.1 hd2.1 (by norm_num)) (imul_nx (-13515331/5000000000) (13515331/5000000000) pt57.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1157028239/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-51069353/1000000000) := sin_encl2 _ (6605/2048) (iadd (-1157028239/10000000000) (-51069353/1000000000) (imul_py (-417039943/5000000000) (-833641883/10000000000) pt57.2 hd2.1 (by norm_num)) (imul_nx (-322948353/10000000000) (322948353/10000000000) pt57.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-999218549/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2483222787/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1157028239/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-51069353/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1413108757/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6440681489/10000000000) := imul_px (-1413108757/2000000000) (-6440681489/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-818142707/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-331143703/10000000000) := imul_px (-818142707/10000000000) (-331143703/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (586891243/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3559318511/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-818142707/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-331143703/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (294135313187873901063/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (295343237399753008167/11776000000000000000) := imul_nn (294135313187873901063/11776000000000000000) (295343237399753008167/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3212759/524288) (3266601/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (12655/2048) (26921/524288) (by norm_num) hx3
  have hc3r : (617473319/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2499820373/2500000000) := cos_encl2 _ (12655/2048) (isub (617473319/625000000) (2499820373/2500000000) (imul_nn (2483217857/2500000000) (155405987/156250000) pt58.1 hd3.1 (by norm_num)) (imul_nx (-13324581/2500000000) (13324581/2500000000) pt58.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1548691561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-525915817/10000000000) := sin_encl2 _ (12655/2048) (iadd (-1548691561/10000000000) (-525915817/10000000000) (imul_py (-1037987877/10000000000) (-1036619501/10000000000) pt58.2 hd3.1 (by norm_num)) (imul_px (-127675921/2500000000) (127675921/2500000000) pt58.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (617473319/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2499820373/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1548691561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-525915817/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2486035043/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2886544773/5000000000) := imul_nn (2486035043/5000000000) (2886544773/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-894137751/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-132338223/5000000000) := imul_px (-894137751/10000000000) (-132338223/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (7906526301/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9332408057/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-856140229/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-595820149/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (371157441332642541693/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (18634083599159132487/588800000000000000) := imul_nn (371157441332642541693/11776000000000000000) (18634083599159132487/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 5 (107159/1048576) (243049/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (171/1024) (67945/1048576) (by norm_num) hx4
  have hc4r : (4866242951/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9968596151/10000000000) := cos_encl2 _ (171/1024) (isub (4866242951/5000000000) (9968596151/10000000000) (imul_nn (4920095143/5000000000) (9860891767/10000000000) pt59.1 hd4.1 (by norm_num)) (imul_px (-1682881/156250000) (1682881/156250000) pt59.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (509860847/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (143820719/625000000) := sin_encl2 _ (171/1024) (iadd (509860847/5000000000) (143820719/625000000) (imul_nn (1658681857/10000000000) (1662171341/10000000000) pt59.2 hd4.1 (by norm_num)) (imul_px (-638960163/10000000000) (638960163/10000000000) pt59.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4866242951/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9968596151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (509860847/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (143820719/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4092004863/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (19469919/39062500) := imul_nn (4092004863/10000000000) (19469919/39062500) hp4 hc4 (by norm_num)
  have hi4 : (107185003/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1150566027/10000000000) := imul_nn (107185003/2500000000) (1150566027/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2999632791/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (14316707321/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-641770223/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (277372939/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (861800890656850633989/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (43267002231363566667/1177600000000000000) := imul_nn (861800890656850633989/23552000000000000000) (43267002231363566667/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (339163/65536) (349029/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (10753/2048) (4933/65536) (by norm_num) hx5
  have hc5r : (892836777/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5771393683/10000000000) := cos_encl2 _ (10753/2048) (isub (892836777/2000000000) (5771393683/10000000000) (imul_nn (511052939/1000000000) (2562524089/5000000000) pt60.1 hd5.1 (by norm_num)) (imul_nx (-129269101/2000000000) (129269101/2000000000) pt60.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1121576763/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163534943/200000000) := sin_encl2 _ (10753/2048) (iadd (-1121576763/1250000000) (-163534943/200000000) (imul_py (-4293421747/5000000000) (-6689467/7812500) pt60.2 hd5.1 (by norm_num)) (imul_px (-38577061/1000000000) (38577061/1000000000) pt60.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (892836777/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5771393683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1121576763/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-163534943/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (204077757/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1290523361/5000000000) := imul_nn (204077757/1250000000) (1290523361/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-4012676571/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-373795583/1250000000) := imul_px (-4012676571/10000000000) (-373795583/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (681557661/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16897754043/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-5296217017/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1217809393/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (959428067708638800507/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (96336814678244994237/2355200000000000000) := imul_nn (959428067708638800507/23552000000000000000) (96336814678244994237/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1592479/524288) (1680225/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (799/256) (43873/524288) (by norm_num) hx6
  have hc6r : (-5007525779/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9945741257/10000000000) := cos_encl2 _ (799/256) (isub (-5007525779/5000000000) (-9945741257/10000000000) (imul_py (-9997899049/10000000000) (-4981446883/5000000000) pt61.1 hd6.1 (by norm_num)) (imul_px (-17152509/10000000000) (17152509/10000000000) pt61.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-79047281/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (65100621/625000000) := sin_encl2 _ (799/256) (iadd (-79047281/1250000000) (65100621/625000000) (imul_nn (12766063/625000000) (5124367/250000000) pt61.2 hd6.1 (by norm_num)) (imul_nx (-104579407/1250000000) (104579407/1250000000) pt61.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-5007525779/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9945741257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-79047281/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (65100621/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-4088629021/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-3245580763/10000000000) := imul_px (-4088629021/10000000000) (-3245580763/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2016933/78125000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (13288613/312500000) := imul_px (-2016933/78125000) (13288613/312500000) hp6 hs6 (by norm_num)
  have hS6 : (9542524199/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (85326083/62500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5554384441/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-201038317/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (1041970669783701159993/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (130781215775306622483/2944000000000000000) := imul_nn (1041970669783701159993/23552000000000000000) (130781215775306622483/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 7 (135549/524288) (231043/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (179/512) (47747/524288) (by norm_num) hx7
  have hc7r : (904416213/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9707009293/10000000000) := cos_encl2 _ (179/512) (isub (904416213/1000000000) (9707009293/10000000000) (imul_nn (4678052783/5000000000) (9395065857/10000000000) pt62.1 hd7.1 (by norm_num)) (imul_px (-77985859/2500000000) (77985859/2500000000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1277746861/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4280918683/10000000000) := sin_encl2 _ (179/512) (iadd (1277746861/5000000000) (4280918683/10000000000) (imul_nn (213194001/625000000) (3425308389/10000000000) pt62.2 hd7.1 (by norm_num)) (imul_px (-427805147/5000000000) (427805147/5000000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (904416213/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (9707009293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1277746861/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4280918683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2680290297/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3668906039/10000000000) := imul_nn (2680290297/10000000000) (3668906039/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (757335497/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (809017893/5000000000) := imul_nn (757335497/10000000000) (809017893/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (381962953/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17321079319/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-299815559/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-49043423/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp43 rp44 h1 h2
  have hx8r : (1113472323998176081767/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (559022507974654881591/11776000000000000000) := imul_nn (1113472323998176081767/23552000000000000000) (559022507974654881591/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1727469/524288) (1829395/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6947/2048) (50963/524288) (by norm_num) hx8
  have hc8r : (-1241106031/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470058443/500000000) := cos_encl2 _ (6947/2048) (isub (-1241106031/1250000000) (-470058443/500000000) (imul_py (-1210986619/1250000000) (-2410531039/2500000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-7529853/312500000) (7529853/312500000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-342056059/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-762720861/5000000000) := sin_encl2 _ (6947/2048) (iadd (-342056059/1000000000) (-762720861/5000000000) (imul_py (-154928539/625000000) (-308393211/1250000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-470851983/5000000000) (470851983/5000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1241106031/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-470058443/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-342056059/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-762720861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3510379383/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-320376273/1250000000) := imul_px (-3510379383/10000000000) (-320376273/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-302337821/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-41587623/1000000000) := imul_px (-302337821/2500000000) (-41587623/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (8712435113/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2951613827/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1501600057/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-404111807/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp46 rp47 h1 h2
  have hx9r : (294135313187998129407/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (590686474799267561463/11776000000000000000) := imul_nn (294135313187998129407/5888000000000000000) (590686474799267561463/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (6262601/1048576) (6478007/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (6221/1024) (107703/1048576) (by norm_num) hx9
  have hc9r : (4760384453/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249572057/1250000000) := cos_encl2 _ (6221/1024) (isub (4760384453/5000000000) (1249572057/1250000000) (imul_nn (9732865919/10000000000) (9784479443/10000000000) pt64.1 hd9.1 (by norm_num)) (imul_nx (-212097013/10000000000) (212097013/10000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-383741911/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-131130593/1250000000) := sin_encl2 _ (6221/1024) (iadd (-383741911/1250000000) (-131130593/1250000000) (imul_py (-258117041/1250000000) (-256755463/1250000000) pt64.2 hd9.1 (by norm_num)) (imul_px (-12562487/125000000) (12562487/125000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4760384453/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1249572057/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-383741911/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-131130593/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2411405441/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (3332193741/10000000000) := imul_nn (2411405441/10000000000) (3332193741/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1023312251/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-26570041/1000000000) := imul_px (-1023312251/10000000000) (-26570041/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (5561920277/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4522565719/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-7029712479/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-134240503/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (123295833198974163237/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13456757789241481899/256000000000000000) := imul_nn (123295833198974163237/2355200000000000000) (13456757789241481899/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (2186047/1048576) (2411713/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (2245/1024) (112833/1048576) (by norm_num) hx10
  have hc10r : (-6698044853/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4914754003/10000000000) := cos_encl2 _ (2245/1024) (isub (-6698044853/10000000000) (-4914754003/10000000000) (imul_py (-2911628177/5000000000) (-2894771251/5000000000) pt65.1 hd10.1 (by norm_num)) (imul_px (-874788499/10000000000) (874788499/10000000000) pt65.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7455873131/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (8756173229/10000000000) := sin_encl2 _ (2245/1024) (iadd (7455873131/10000000000) (8756173229/10000000000) (imul_nn (8082490071/10000000000) (8129556289/10000000000) pt65.2 hd10.1 (by norm_num)) (imul_nx (-31330847/500000000) (31330847/500000000) pt65.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-6698044853/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4914754003/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7455873131/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (8756173229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-423621749/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-233094199/2000000000) := imul_px (-423621749/2000000000) (-233094199/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (884032433/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1384473193/5000000000) := imul_nn (884032433/5000000000) (1384473193/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (9005731809/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (16924791881/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-5261647613/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (847511181/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp52 rp53 h1 h2
  have hx11r : (641996894019511795839/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (644633379872444270079/11776000000000000000) := imul_nn (641996894019511795839/11776000000000000000) (644633379872444270079/11776000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (4458257/1048576) (4693231/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (8937/2048) (117487/1048576) (by norm_num) hx11
  have hc11r : (-2234524799/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234152083/1000000000) := cos_encl2 _ (8937/2048) (isub (-2234524799/5000000000) (-234152083/1000000000) (imul_py (-3416006293/10000000000) (-678912827/2000000000) pt66.1 hd11.1 (by norm_num)) (imul_nx (-210608661/2000000000) (210608661/2000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-4890598103/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2239178533/2500000000) := sin_encl2 _ (8937/2048) (iadd (-4890598103/5000000000) (-2239178533/2500000000) (imul_py (-4699226027/5000000000) (-2334864571/2500000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-47843019/1250000000) (47843019/1250000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2234524799/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-234152083/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-4890598103/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2239178533/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1347469699/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-130787823/2500000000) := imul_px (-1347469699/10000000000) (-130787823/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (-2949142813/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-400228477/2000000000) := imul_px (-2949142813/10000000000) (-400228477/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (765826211/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (16401640589/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4105395213/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-306120023/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1640164059/2000000000) (-2871848291/10000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-11715201589/625000000) (-6959798333/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-14822166689/10000000000) (-1438666053/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-26308276551/1250000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-3896577709/2500000000) := iadd (-26308276551/1250000000) (-3896577709/2500000000) (iadd (-195644045719/10000000000) (-307238957/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (43528645521/2500000000) (374431236793/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (224209/19531250) (4105395213/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (-32440570943/10000000000) (-4402513247/2000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (96010876553/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (50844626591/1250000000) := isub (96010876553/5000000000) (50844626591/1250000000) (isub (170009186871/10000000000) (74863288357/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (98090867/5000000000) (13474697/200000000) hM hr11 (by norm_num)
  have u2 := imul_px (-67325654709/10000000000) (-45497015517/10000000000) hT hi11 (by norm_num)
  have hY := iadd (-2685178919/400000000) (-44823280667/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-30761236549/10000000000) (-5947058697/5000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (375214197/5000000000) (1474571407/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-8058951989/2500000000) (-3161136447/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1303676712833/2500000000) (-5170914333051/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (28536111583/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (54103410283/2000000000) (351332973567/5000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-8415706839/5000000000) (0) hwi hi11 (by norm_num)
  have hZ := iadd (253685637737/10000000000) (351332973567/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3845154569/5000000000) (0) hwi hr11 (by norm_num)
  have g4 := imul_nx (1034773584107/10000000000) (1537891523251/10000000000) hw hi11 (by norm_num)
  have hZI := isub (-1545581832389/10000000000) (-1034773584107/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-11633294449/625000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (932066101/400000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (46658768181/2500000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (51879465361/1250000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_zero
  have hdI : (46658768181/2500000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (1/2) (5/8) (268833/11776) (5058523/16777216) (0) (46658768181/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (133317/5888) ≤ t) (h4 : t ≤ (268833/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (133317/5888) ≤ t ∧ t ≤ (268833/11776) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp68 rp69 h1 h2
  have hx2r : (46204151335293034719/2944000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (93170417995855343361/5888000000000000000) := imul_nn (46204151335293034719/2944000000000000000) (93170417995855343361/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (3279917/1048576) (3416019/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6539/2048) (68051/1048576) (by norm_num) hx2
  have hc2r : (-10020119841/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966279873/5000000000) := cos_encl2 _ (6539/2048) (isub (-10020119841/10000000000) (-4966279873/5000000000) (imul_py (-9986855489/10000000000) (-4982912049/5000000000) pt67.1 hd2.1 (by norm_num)) (imul_nx (-1039511/312500000) (1039511/312500000) pt67.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1160691557/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2733031/200000000) := sin_encl2 _ (6539/2048) (iadd (-1160691557/10000000000) (2733031/200000000) (imul_py (-256279853/5000000000) (-511480301/10000000000) pt67.2 hd2.1 (by norm_num)) (imul_nx (-648131851/10000000000) (648131851/10000000000) pt67.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10020119841/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4966279873/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1160691557/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2733031/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-812155659/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5905933987/10000000000) := imul_px (-812155659/1250000000) (-5905933987/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-752615523/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (88607587/10000000000) := imul_px (-752615523/10000000000) (88607587/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (437844341/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4094066013/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-752615523/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (88607587/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3r : (73231847244121084713/2944000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (295343237399753008167/11776000000000000000) := imul_nn (73231847244121084713/2944000000000000000) (295343237399753008167/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3158999/524288) (3266601/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (6275/1024) (53801/524288) (by norm_num) hx3
  have hc3r : (9669022341/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5019200077/5000000000) := cos_encl2 _ (6275/1024) (isub (9669022341/10000000000) (5019200077/5000000000) (imul_nn (1965540427/2000000000) (246993009/250000000) pt70.1 hd3.1 (by norm_num)) (imul_nx (-79339897/5000000000) (79339897/5000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1280078183/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-524354979/10000000000) := sin_encl2 _ (6275/1024) (iadd (-1280078183/5000000000) (-524354979/10000000000) (imul_py (-309265299/2000000000) (-30763697/200000000) pt70.2 hd3.1 (by norm_num)) (imul_px (-1013829871/10000000000) (1013829871/10000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (9669022341/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5019200077/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1280078183/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-524354979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2120857501/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1263001401/2500000000) := imul_nn (2120857501/5000000000) (1263001401/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-1288444783/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-115014957/5000000000) := imul_px (-1288444783/10000000000) (-115014957/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (774446973/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9146071617/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1020530153/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-141422327/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp74 rp75 h1 h2
  have hx4r : (92408302670648061843/2944000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (18634083599159132487/588800000000000000) := imul_nn (92408302670648061843/2944000000000000000) (18634083599159132487/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (6559559/1048576) (6831289/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (13077/2048) (135865/1048576) (by norm_num) hx4
  have hc4r : (9732427169/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5039988483/5000000000) := cos_encl2 _ (13077/2048) (isub (9732427169/10000000000) (5039988483/5000000000) (imul_nn (4932224461/5000000000) (9947955213/10000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-132021753/10000000000) (132021753/10000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-69651137/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (115394039/500000000) := sin_encl2 _ (13077/2048) (iadd (-69651137/2500000000) (115394039/500000000) (imul_nn (1010361569/10000000000) (1018914663/10000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-1288966117/10000000000) (1288966117/10000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9732427169/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5039988483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-69651137/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (115394039/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (688186223/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4238109813/10000000000) := imul_nn (688186223/2000000000) (4238109813/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-117138827/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (121293087/1250000000) := imul_px (-117138827/10000000000) (121293087/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2237080169/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1338418143/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2158199133/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (828922369/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp77 rp78 h1 h2
  have hx5r : (214565434171852524939/5888000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (43267002231363566667/1177600000000000000) := imul_nn (214565434171852524939/5888000000000000000) (43267002231363566667/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (329307/65536) (349029/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (10599/2048) (9861/65536) (by norm_num) hx5
  have hc5r : (3068616589/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1452950157/2500000000) := cos_encl2 _ (10599/2048) (isub (3068616589/10000000000) (1452950157/2500000000) (imul_nn (4414933643/10000000000) (2232741787/5000000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-673158527/5000000000) (673158527/5000000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1923900513/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2043599841/2500000000) := sin_encl2 _ (10599/2048) (iadd (-1923900513/2000000000) (-2043599841/2500000000) (imul_py (-894759501/1000000000) (-8846306919/10000000000) pt76.2 hd5.1 (by norm_num)) (imul_px (-134381511/2000000000) (134381511/2000000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (3068616589/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1452950157/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1923900513/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2043599841/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (229432471/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1062734183/5000000000) := imul_nn (229432471/2500000000) (1062734183/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3518005813/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-611178553/2500000000) := imul_px (-3518005813/10000000000) (-611178553/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (12103130729/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3877412449/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2838102473/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1615791843/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp80 rp81 h1 h2
  have hx6r : (238871997158952090357/5888000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (96336814678244994237/2355200000000000000) := imul_nn (238871997158952090357/5888000000000000000) (96336814678244994237/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1504799/524288) (1680353/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6221/2048) (87777/524288) (by norm_num) hx6
  have hc6r : (-10119770077/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9632785407/10000000000) := cos_encl2 _ (6221/2048) (isub (-10119770077/10000000000) (-9632785407/10000000000) (imul_py (-62162337/62500000) (-2451645391/2500000000) pt79.1 hd6.1 (by norm_num)) (imul_px (-173796157/10000000000) (173796157/10000000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-641640401/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (108129791/400000000) := sin_encl2 _ (6221/2048) (iadd (-641640401/10000000000) (108129791/400000000) (imul_nn (102352789/1000000000) (259519121/2500000000) pt79.2 hd6.1 (by norm_num)) (imul_nx (-1665168291/10000000000) (1665168291/10000000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-10119770077/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9632785407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-641640401/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (108129791/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1651187189/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-125634289/500000000) := imul_px (-1651187189/5000000000) (-125634289/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-104692933/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (176429429/2000000000) := imul_px (-104692933/5000000000) (176429429/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (8800756351/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (812310251/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1471397703/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-366822349/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7r : (259422903341482645143/5888000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (130781215775306622483/2944000000000000000) := imul_nn (259422903341482645143/5888000000000000000) (130781215775306622483/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 7 (40317/524288) (231043/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (265/1024) (95363/524288) (by norm_num) hx7
  have hc7r : (904161727/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2533120489/2500000000) := cos_encl2 _ (265/1024) (isub (904161727/1000000000) (2533120489/2500000000) (imul_nn (4753546723/5000000000) (483350289/500000000) pt82.1 hd7.1 (by norm_num)) (imul_px (-29092261/625000000) (29092261/625000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (758432017/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (863487531/2000000000) := sin_encl2 _ (265/1024) (iadd (758432017/10000000000) (863487531/2000000000) (imul_nn (2516768413/10000000000) (2559101259/10000000000) pt82.2 hd7.1 (by norm_num)) (imul_px (-439584099/2500000000) (439584099/2500000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (904161727/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2533120489/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (758432017/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (863487531/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1050490957/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3002823257/10000000000) := imul_nn (1050490957/5000000000) (3002823257/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (176235279/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (255899833/2000000000) := imul_nn (176235279/10000000000) (255899833/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2180347653/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15999787273/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5709355533/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (545854467/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp86 rp87 h1 h2
  have hx8r : (277224908012006044617/5888000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (559022507974654881591/11776000000000000000) := imul_nn (277224908012006044617/5888000000000000000) (559022507974654881591/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (3251353/1048576) (3658599/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1687/512) (203623/1048576) (by norm_num) hx8
  have hc8r : (-636204101/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-375990373/400000000) := cos_encl2 _ (1687/512) (isub (-636204101/625000000) (-375990373/400000000) (imul_py (-9882680867/10000000000) (-4848172037/5000000000) pt85.1 hd8.1 (by norm_num)) (imul_nx (-296584749/10000000000) (296584749/10000000000) pt85.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3446409409/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (105155897/2500000000) := sin_encl2 _ (1687/512) (iadd (-3446409409/10000000000) (105155897/2500000000) (imul_py (-1527291361/10000000000) (-74924723/500000000) pt85.2 hd8.1 (by norm_num)) (imul_nx (-59972439/312500000) (59972439/312500000) pt85.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-636204101/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-375990373/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3446409409/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (105155897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1387571607/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-494013687/2500000000) := imul_px (-1387571607/5000000000) (-494013687/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-18791689/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (114673371/10000000000) := imul_px (-18791689/200000000) (114673371/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8126595051/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (560949301/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-6648939983/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (330263919/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9r : (73231847244152014257/1472000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (590686474799267561463/11776000000000000000) := imul_nn (73231847244152014257/1472000000000000000) (590686474799267561463/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (6047561/1048576) (6478007/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1529/256) (215223/1048576) (by norm_num) hx9
  have hc9r : (8693976837/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2029779083/2000000000) := cos_encl2 _ (1529/256) (isub (8693976837/10000000000) (2029779083/2000000000) (imul_nn (466057591/500000000) (595107527/625000000) pt88.1 hd9.1 (by norm_num)) (imul_nx (-627174983/10000000000) (627174983/10000000000) pt88.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2504991327/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129612667/1250000000) := sin_encl2 _ (1529/256) (iadd (-2504991327/5000000000) (-129612667/1250000000) (imul_py (-3055624327/10000000000) (-2991259663/10000000000) pt88.2 hd9.1 (by norm_num)) (imul_px (-1954358327/10000000000) (1954358327/10000000000) pt88.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (8693976837/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2029779083/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2504991327/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-129612667/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (167315521/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (514099873/2000000000) := imul_nn (167315521/1000000000) (514099873/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-158615257/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-99775793/5000000000) := imul_px (-158615257/1250000000) (-99775793/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (9799750261/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1659423189/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-7917862039/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (115244063/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-6222836959/10000000000) (-489987513/2000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-36151199143/2000000000) (2630893953/2500000000) hT hI9 (by norm_num)
  have e3 := icmul (1505839689/1000000000) (4626898857/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-21490054473/1250000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (7802033133/2500000000) := iadd (-21490054473/1250000000) (7802033133/2500000000) (iadd (-93489416337/5000000000) (8073638247/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (22188744999/1000000000) (378827882277/10000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (-34573219/2000000000) (593839653/2000000000) hM hI9 (by norm_num)
  have f3 := icmul (-1427537313/1250000000) (-897982137/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (220714215999/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (97605261719/2500000000) := isub (220714215999/10000000000) (97605261719/2500000000) (isub (8756730069/400000000) (94750187093/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-481968631/5000000000) (-209144401/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-1810505069/625000000) (-4518277647/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-14966009183/5000000000) (-4936566449/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (9470959287/2500000000) (58681645363/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (6235987/1250000000) (475845771/10000000000) hM hi9 (by norm_num)
  have hYI := isub (37407991377/10000000000) (58631757467/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1303598587833/2500000000) (-2564116832971/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (56605383831/10000000000) (28536111583/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-20943120889/156250000) (-429016543813/5000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-14484040553/10000000000) (-1129569411/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-1354843777449/10000000000) (-859162657037/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (9470959287/10000000000) (14670411341/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (102334716141/10000000000) (661666000109/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-326097520411/5000000000) (-72993893459/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-11374812647/625000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (4777366491/1250000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (92679747147/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (74208236361/2000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_zero
  have hdI : (92679747147/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (5/8) (3/4) (268833/11776) (132791/524288) (0) (92679747147/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (268833/11776) ≤ t) (h4 : t ≤ (539865/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (268833/11776) ≤ t ∧ t ≤ (539865/23552) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (93170417995610705331/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (37420590263347464741/2355200000000000000) := imul_nn (93170417995610705331/5888000000000000000) (37420590263347464741/2355200000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1707591/524288) (1741753/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6737/2048) (17081/524288) (by norm_num) hx2
  have hc2r : (-9938769721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2459366043/2500000000) := cos_encl2 _ (6737/2048) (isub (-9938769721/10000000000) (-2459366043/2500000000) (imul_py (-4945370751/5000000000) (-9885492391/10000000000) pt91.1 hd2.1 (by norm_num)) (imul_nx (-48028219/10000000000) (48028219/10000000000) pt91.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1796423423/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287792943/2500000000) := sin_encl2 _ (6737/2048) (iadd (-1796423423/10000000000) (-287792943/2500000000) (imul_py (-1474188781/10000000000) (-736703207/5000000000) pt91.2 hd2.1 (by norm_num)) (imul_nx (-161117321/5000000000) (161117321/5000000000) pt91.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9938769721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2459366043/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1796423423/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-287792943/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1756943281/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3189402383/5000000000) := imul_px (-1756943281/2500000000) (-3189402383/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-317565871/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-746442361/10000000000) := imul_px (-317565871/2500000000) (-746442361/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (743056719/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1810597617/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-317565871/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-746442361/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (147671618699631731637/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (118620464644457829027/4710400000000000000) := imul_nn (147671618699631731637/5888000000000000000) (118620464644457829027/4710400000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (816625/131072) (830095/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (12865/2048) (6735/131072) (by norm_num) hx3
  have hc3r : (249651111/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000733071/10000000000) := cos_encl2 _ (12865/2048) (isub (249651111/250000000) (10000733071/10000000000) (imul_nn (499339399/500000000) (9999989531/10000000000) pt92.1 hd3.1 (by norm_num)) (imul_nx (-37177/500000000) (37177/500000000) pt92.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-528309439/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (499388033/10000000000) := sin_encl2 _ (12865/2048) (iadd (-528309439/10000000000) (499388033/10000000000) (imul_py (-2894051/2000000000) (-14451151/10000000000) pt92.2 hd3.1 (by norm_num)) (imul_px (-32114949/625000000) (32114949/625000000) pt92.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (249651111/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (10000733071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-528309439/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (499388033/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (5025653671/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (90217619/156250000) := imul_nn (5025653671/10000000000) (90217619/156250000) hp3 hc3 (by norm_num)
  have hi3 : (-152509843/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2883219/100000000) := imul_px (-152509843/5000000000) (2883219/100000000) hp3 hs3 (by norm_num)
  have hS3 : (7997880547/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (187902457/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-157528317/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-458120461/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (186340835991346418007/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7484118052664698947/235520000000000000) := imul_nn (186340835991346418007/5888000000000000000) (7484118052664698947/235520000000000000) hT hL4 (by norm_num)
  have hx4 := ared 5 (121441/524288) (189343/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (607/2048) (33951/524288) (by norm_num) hx4
  have hc4r : (9354796069/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9753112139/10000000000) := cos_encl2 _ (607/2048) (isub (9354796069/10000000000) (9753112139/10000000000) (imul_nn (9543927727/10000000000) (9563980481/10000000000) pt93.1 hd4.1 (by norm_num)) (imul_px (-94565829/5000000000) (94565829/5000000000) pt93.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (229521123/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (176999637/500000000) := sin_encl2 _ (607/2048) (iadd (229521123/1000000000) (176999637/500000000) (imul_nn (2914540113/10000000000) (2920663857/10000000000) pt93.2 hd4.1 (by norm_num)) (imul_px (-619328883/10000000000) (619328883/10000000000) pt93.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9354796069/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9753112139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (229521123/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (176999637/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3933205903/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4876557233/10000000000) := imul_nn (3933205903/10000000000) (4876557233/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (965017119/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1769996793/10000000000) := imul_nn (965017119/10000000000) (1769996793/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (238621729/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (14271680083/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-610266051/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (327969083/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (432670022313145584111/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17377583971934317527/471040000000000000) := imul_nn (432670022313145584111/11776000000000000000) (17377583971934317527/471040000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (2792215/524288) (2871017/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (11061/2048) (39401/524288) (by norm_num) hx5
  have hc5r : (5755451887/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1386808481/2000000000) := cos_encl2 _ (11061/2048) (isub (5755451887/10000000000) (1386808481/2000000000) (imul_nn (6335776109/10000000000) (6353718183/10000000000) pt94.1 hd5.1 (by norm_num)) (imul_nx (-290162111/5000000000) (290162111/5000000000) pt94.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-819955463/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7222766341/10000000000) := sin_encl2 _ (11061/2048) (iadd (-819955463/1000000000) (-7222766341/10000000000) (imul_py (-7722063537/10000000000) (-3850128717/5000000000) pt94.2 hd5.1 (by norm_num)) (imul_px (-477491093/10000000000) (477491093/10000000000) pt94.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (5755451887/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1386808481/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-819955463/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7222766341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1052429507/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3100999239/10000000000) := imul_nn (1052429507/5000000000) (3100999239/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-366695373/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2641478921/10000000000) := imul_px (-366695373/1000000000) (-2641478921/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1754493183/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8686339661/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4277219781/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1329602589/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (481684073390734619793/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (38692329034211375697/942080000000000000) := imul_nn (481684073390734619793/11776000000000000000) (38692329034211375697/942080000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (3360437/1048576) (3536203/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6735/2048) (87883/1048576) (by norm_num) hx6
  have hc6r : (-2503730297/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4867344149/5000000000) := cos_encl2 _ (6735/2048) (isub (-2503730297/2500000000) (-4867344149/5000000000) (imul_py (-4946088211/5000000000) (-1232179133/1250000000) pt95.1 hd6.1 (by norm_num)) (imul_nx (-61372383/5000000000) (61372383/5000000000) pt95.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-573402467/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630304707/10000000000) := sin_encl2 _ (6735/2048) (iadd (-573402467/2500000000) (-630304707/10000000000) (imul_py (-5720817/39062500) (-1459385423/10000000000) pt95.2 hd6.1 (by norm_num)) (imul_nx (-207270179/2500000000) (207270179/2500000000) pt95.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2503730297/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4867344149/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-573402467/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-630304707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-4088575797/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1588354063/5000000000) := imul_px (-4088575797/10000000000) (-1588354063/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-117045327/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-12855407/625000000) := imul_px (-117045327/1250000000) (-12855407/625000000) hp6 hs6 (by norm_num)
  have hS6 : (9947369667/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3548992799/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5213582397/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1535289101/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (523124863100735869707/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (52526439131011378623/1177600000000000000) := imul_nn (523124863100735869707/11776000000000000000) (52526439131011378623/1177600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 7 (462071/1048576) (653065/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1089/2048) (95497/1048576) (by norm_num) hx7
  have hc7r : (8121754903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1816207973/2000000000) := cos_encl2 _ (1089/2048) (isub (8121754903/10000000000) (1816207973/2000000000) (imul_nn (1716704937/2000000000) (8619270083/10000000000) pt96.1 hd7.1 (by norm_num)) (imul_px (-230884891/5000000000) (230884891/5000000000) pt96.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (852862659/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2927653439/5000000000) := sin_encl2 _ (1089/2048) (iadd (852862659/2000000000) (2927653439/5000000000) (imul_nn (631162049/1250000000) (5070323781/10000000000) pt96.2 hd7.1 (by norm_num)) (imul_px (-784983097/10000000000) (784983097/10000000000) pt96.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (8121754903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1816207973/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (852862659/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2927653439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (96277181/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (53629871/156250000) := imul_nn (96277181/400000000) (53629871/156250000) hp7 hc7 (by norm_num)
  have hi7 : (1263754163/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (442619763/2000000000) := imul_nn (1263754163/10000000000) (442619763/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1544287399/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (881414147/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1974914117/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (338904857/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp43 rp44 h1 h2
  have hx8r : (559022507974163992533/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (224523541579893136371/4710400000000000000) := imul_nn (559022507974163992533/11776000000000000000) (224523541579893136371/4710400000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1829067/524288) (1931061/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (459/128) (50997/524288) (by norm_num) hx8
  have hc8r : (-1889410383/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8568085291/10000000000) := cos_encl2 _ (459/128) (isub (-1889410383/2000000000) (-8568085291/10000000000) (imul_py (-9028924877/10000000000) (-8986212329/10000000000) pt97.1 hd8.1 (by norm_num)) (imul_nx (-209063519/5000000000) (209063519/5000000000) pt97.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2588449707/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3400093961/10000000000) := sin_encl2 _ (459/128) (iadd (-2588449707/5000000000) (-3400093961/10000000000) (imul_py (-2149332197/5000000000) (-4278328981/10000000000) pt97.2 hd8.1 (by norm_num)) (imul_nx (-43911751/500000000) (43911751/500000000) pt97.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1889410383/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8568085291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2588449707/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3400093961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3340038587/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2335889311/10000000000) := imul_px (-3340038587/10000000000) (-2335889311/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1830311081/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-57934787/625000000) := imul_px (-1830311081/10000000000) (-57934787/625000000) hp8 hs8 (by norm_num)
  have hS8 : (1802852121/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15292393629/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1156027863/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-124573439/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp46 rp47 h1 h2
  have hx9r : (147671618699694100893/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (237240929288819886003/4710400000000000000) := imul_nn (147671618699694100893/2944000000000000000) (237240929288819886003/4710400000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (6477565/1048576) (6693123/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (6431/1024) (107779/1048576) (by norm_num) hx9
  have hc9r : (9944139961/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002950599/10000000000) := cos_encl2 _ (6431/1024) (isub (9944139961/10000000000) (10002950599/10000000000) (imul_nn (4973566477/5000000000) (4999978803/5000000000) pt98.1 hd9.1 (by norm_num)) (imul_nx (-2992993/10000000000) (2992993/10000000000) pt98.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-52848747/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (124861431/1250000000) := sin_encl2 _ (6431/1024) (iadd (-52848747/500000000) (124861431/1250000000) (imul_py (-454979/156250000) (-7241209/2500000000) pt98.2 hd9.1 (by norm_num)) (imul_px (-256964071/2500000000) (256964071/2500000000) pt98.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9944139961/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (10002950599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-52848747/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (124861431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2518636199/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (3334318457/10000000000) := imul_nn (2518636199/10000000000) (3334318457/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-352325149/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (13318559/400000000) := imul_px (-352325149/10000000000) (13318559/400000000) hp9 hs9 (by norm_num)
  have hS9 : (2883224201/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9313356043/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-383279029/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (83817097/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (61901085830461674063/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (5404717831433531319/102400000000000000) := imul_nn (61901085830461674063/1177600000000000000) (5404717831433531319/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (2411695/1048576) (2637649/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (4931/2048) (112977/1048576) (by norm_num) hx10
  have hc10r : (-8147443219/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1332222251/2000000000) := cos_encl2 _ (4931/2048) (isub (-8147443219/10000000000) (-1332222251/2000000000) (imul_py (-475253/640000) (-7382726349/10000000000) pt99.1 hd10.1 (by norm_num)) (imul_px (-360807547/5000000000) (360807547/5000000000) pt99.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2929292523/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (374881277/500000000) := sin_encl2 _ (4931/2048) (iadd (2929292523/5000000000) (374881277/500000000) (imul_nn (6658668001/10000000000) (1339508517/2000000000) pt99.2 hd10.1 (by norm_num)) (imul_nx (-160016591/2000000000) (160016591/2000000000) pt99.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8147443219/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1332222251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2929292523/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (374881277/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-515289793/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1579597261/10000000000) := imul_px (-515289793/2000000000) (-1579597261/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (347322111/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2370958477/10000000000) := imul_nn (347322111/2500000000) (2370958477/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (8956447839/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (681884593/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-237158801/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1227387787/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp52 rp53 h1 h2
  have hx11r : (322316689935976287261/5888000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (258907946289954823899/4710400000000000000) := imul_nn (322316689935976287261/5888000000000000000) (258907946289954823899/4710400000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2346607/524288) (2464145/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2349/512) (58769/524288) (by norm_num) hx11
  have hc11r : (-235402369/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7607171/625000000) := cos_encl2 _ (2349/512) (isub (-235402369/1000000000) (-7607171/625000000) (imul_py (-77610617/625000000) (-616984277/5000000000) pt100.1 hd11.1 (by norm_num)) (imul_nx (-556126909/5000000000) (556126909/5000000000) pt100.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-2515448631/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9721069253/10000000000) := sin_encl2 _ (2349/512) (iadd (-2515448631/2500000000) (-9721069253/10000000000) (imul_py (-620162553/625000000) (-9860262929/10000000000) pt100.2 hd11.1 (by norm_num)) (imul_nx (-34798419/2500000000) (34798419/2500000000) pt100.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-235402369/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7607171/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-2515448631/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9721069253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-141953027/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-27193959/10000000000) := imul_px (-141953027/2000000000) (-27193959/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-3033746423/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-2171917449/10000000000) := imul_px (-3033746423/10000000000) (-2171917449/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (515417669/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (8509960433/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-7776922443/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (452573/16000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-8509960433/10000000000) (-1546253007/5000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-22283076993/1250000000) (3241873337/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-1561483297/2000000000) (-299133549/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-97290996431/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (3092107111/10000000000) := iadd (-97290996431/5000000000) (3092107111/10000000000) (iadd (-186774576377/10000000000) (169562033/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (188262606263/10000000000) (390135002477/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (-141429063/10000000000) (1944230611/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (-33371210653/10000000000) (-23891091939/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (10413261849/500000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (423647642193/10000000000) := isub (10413261849/500000000) (423647642193/10000000000) (isub (184374145041/10000000000) (19513821577/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (5098867/5000000000) (44360321/1250000000) hM hr11 (by norm_num)
  have u2 := imul_px (-13908063117/2000000000) (-24791231469/5000000000) hT hi11 (by norm_num)
  have hY := iadd (-69530117851/10000000000) (-4922758037/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-16269418929/10000000000) (-310403939/5000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (814469043/10000000000) (379218303/2500000000) hM hi11 (by norm_num)
  have hYI := isub (-17786292141/10000000000) (-1435276921/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-328588982549/625000000) (-5213456851331/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (57305642833/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (7088726593/5000000000) (186576802847/5000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-17385078897/10000000000) (0) hwi hi11 (by norm_num)
  have hZ := iadd (-3207625711/10000000000) (186576802847/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4067354733/10000000000) (0) hwi hr11 (by norm_num)
  have g4 := imul_nx (1132319790501/10000000000) (1594969040713/10000000000) hw hi11 (by norm_num)
  have hZI := isub (-799518197723/5000000000) (-1132319790501/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-21249062859/1250000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (40684087293/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (196868963353/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (423962608033/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_zero
  have hdI : (196868963353/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (1/2) (5/8) (539865/23552) (5058523/16777216) (0) (196868963353/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (539865/23552) ≤ t) (h4 : t ≤ (1473/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (539865/23552) ≤ t ∧ t ≤ (1473/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (37420590263249209311/2355200000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (510502898483054241/32000000000000000) := imul_nn (37420590263249209311/2355200000000000000) (510502898483054241/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (3483501/1048576) (3551379/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3435/1024) (33939/1048576) (by norm_num) hx2
  have hc2r : (-9842612961/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9700714623/10000000000) := cos_encl2 _ (3435/1024) (isub (-9842612961/10000000000) (-9700714623/10000000000) (imul_py (-4887111839/5000000000) (-4884551953/5000000000) pt101.1 hd2.1 (by norm_num)) (imul_nx (-68389283/10000000000) (68389283/10000000000) pt101.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1214654207/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1795481883/10000000000) := sin_encl2 _ (3435/1024) (iadd (-1214654207/5000000000) (-1795481883/10000000000) (imul_py (-1056474267/5000000000) (-2111841763/10000000000) pt101.2 hd2.1 (by norm_num)) (imul_nx (-7908997/250000000) (7908997/250000000) pt101.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9842612961/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9700714623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1214654207/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1795481883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6959780011/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1572533419/2500000000) := imul_px (-6959780011/10000000000) (-1572533419/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1717780859/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1164225677/10000000000) := imul_px (-1717780859/10000000000) (-1164225677/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3040219989/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (927466581/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1717780859/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1164225677/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (59310232322130605097/2355200000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1618255901209435527/64000000000000000) := imul_nn (59310232322130605097/2355200000000000000) (1618255901209435527/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 4 (52047/1048576) (159921/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (207/2048) (53937/1048576) (by norm_num) hx3
  have hc3r : (9883899077/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000865897/10000000000) := cos_encl2 _ (207/2048) (isub (9883899077/10000000000) (10000865897/10000000000) (imul_nn (9935801491/10000000000) (9948963483/10000000000) pt102.1 hd3.1 (by norm_num)) (imul_px (-25951207/5000000000) (25951207/5000000000) pt102.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (495929139/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1520780193/10000000000) := sin_encl2 _ (207/2048) (iadd (495929139/10000000000) (1520780193/10000000000) (imul_nn (503843611/5000000000) (100902211/1000000000) pt102.2 hd3.1 (by norm_num)) (imul_px (-511758083/10000000000) (511758083/10000000000) pt102.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (9883899077/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (10000865897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (495929139/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1520780193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (4974247209/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (5774004303/10000000000) := imul_nn (4974247209/10000000000) (5774004303/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (249585119/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (87802311/1000000000) := imul_nn (249585119/10000000000) (87802311/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (4007233599/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9483870627/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-73409787/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-286202567/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (74841180526548626067/2355200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (102100579696545447/3200000000000000) := imul_nn (74841180526548626067/2355200000000000000) (102100579696545447/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 5 (378589/1048576) (514339/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (109/256) (67875/1048576) (by norm_num) hx4
  have hc4r : (34455957/39062500) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9374521831/10000000000) := cos_encl2 _ (109/256) (isub (34455957/39062500) (9374521831/10000000000) (imul_nn (9088083529/10000000000) (4553581647/5000000000) pt103.1 hd4.1 (by norm_num)) (imul_px (-267358537/10000000000) (267358537/10000000000) pt103.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1766079177/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4719836597/10000000000) := sin_encl2 _ (109/256) (iadd (1766079177/5000000000) (4719836597/10000000000) (imul_nn (2060835451/5000000000) (4130324049/10000000000) pt103.2 hd4.1 (by norm_num)) (imul_px (-147378137/2500000000) (147378137/2500000000) pt103.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (34455957/39062500) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9374521831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1766079177/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4719836597/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3708656753/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2343631017/5000000000) := imul_nn (3708656753/10000000000) (2343631017/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (185636143/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1179959431/5000000000) := imul_nn (185636143/1250000000) (1179959431/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (11723123951/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (14171132661/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4223351/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (414743259/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (173775839719146340491/4710400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (237070204501674027/6400000000000000) := imul_nn (173775839719146340491/4710400000000000000) (237070204501674027/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (2871011/524288) (2949917/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (11369/2048) (39453/524288) (by norm_num) hx5
  have hc5r : (1382999117/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7941851549/10000000000) := cos_encl2 _ (11369/2048) (isub (1382999117/2000000000) (7941851549/10000000000) (imul_nn (1483578501/2000000000) (7438954629/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-12572423/250000000) (12572423/250000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3621372983/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6104252331/10000000000) := sin_encl2 _ (11369/2048) (iadd (-3621372983/5000000000) (-6104252331/10000000000) (imul_py (-835369997/1250000000) (-6664038321/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_px (-55978599/1000000000) (55978599/1000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1382999117/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (7941851549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3621372983/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6104252331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2528922329/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (887926341/2500000000) := imul_nn (2528922329/10000000000) (887926341/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1619527861/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2232420807/10000000000) := imul_px (-1619527861/5000000000) (-2232420807/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (356301157/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (708913521/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1611081159/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1239879/78125000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (193461645170859935733/4710400000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (527852339634847197/12800000000000000) := imul_nn (193461645170859935733/4710400000000000000) (527852339634847197/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (441945/131072) (463911/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (7077/2048) (10983/131072) (by norm_num) hx6
  have hc6r : (-9769927011/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9218958889/10000000000) := cos_encl2 _ (7077/2048) (isub (-9769927011/10000000000) (-9218958889/10000000000) (imul_py (-4755569133/5000000000) (-4738873817/5000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-51757749/2000000000) (51757749/2000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1942689229/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456118047/2000000000) := sin_encl2 _ (7077/2048) (iadd (-1942689229/5000000000) (-456118047/2000000000) (imul_py (-77210139/250000000) (-3077563133/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_nx (-398486449/5000000000) (398486449/5000000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-9769927011/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9218958889/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1942689229/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-456118047/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3988557311/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-3008410821/10000000000) := imul_px (-3988557311/10000000000) (-3008410821/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-317239927/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-372111017/5000000000) := imul_px (-317239927/2000000000) (-372111017/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (10263488969/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3678606801/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4808361953/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-451463273/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (210105756523848463767/4710400000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (716581412389947123/16000000000000000) := imul_nn (210105756523848463767/4710400000000000000) (716581412389947123/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 7 (326291/524288) (421741/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1461/2048) (47725/524288) (by norm_num) hx7
  have hc7r : (6934540857/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4078616221/5000000000) := cos_encl2 _ (1461/2048) (isub (6934540857/10000000000) (4078616221/5000000000) (imul_nn (94127783/125000000) (7561550659/10000000000) pt106.1 hd7.1 (by norm_num)) (imul_px (-595681783/10000000000) (595681783/10000000000) pt106.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1165699683/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7232239237/10000000000) := sin_encl2 _ (1461/2048) (iadd (1165699683/2000000000) (7232239237/10000000000) (imul_nn (6516812863/10000000000) (6543924789/10000000000) pt106.2 hd7.1 (by norm_num)) (imul_px (-43019653/625000000) (43019653/625000000) pt106.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (6934540857/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4078616221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1165699683/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7232239237/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (411018341/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3083145227/10000000000) := imul_nn (411018341/2000000000) (3083145227/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (431827391/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (109341221/400000000) := imul_nn (431827391/2500000000) (109341221/400000000) hp7 hs7 (by norm_num)
  have hS7 : (6159290337/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17797572431/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3081052389/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1830603979/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp43 rp44 h1 h2
  have hx8r : (224523541579695977673/4710400000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3063017390895710871/64000000000000000) := imul_nn (224523541579695977673/4710400000000000000) (3063017390895710871/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1931051/524288) (2032853/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3871/1024) (50901/524288) (by norm_num) hx8
  have hc8r : (-8607593973/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7412225223/10000000000) := cos_encl2 _ (3871/1024) (isub (-8607593973/10000000000) (-7412225223/10000000000) (imul_py (-250900903/312500000) (-79909903/100000000) pt107.1 hd8.1 (by norm_num)) (imul_nx (-578765077/10000000000) (578765077/10000000000) pt107.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6740854347/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-128844659/250000000) := sin_encl2 _ (3871/1024) (iadd (-6740854347/10000000000) (-128844659/250000000) (imul_py (-1490341961/2500000000) (-5933272863/10000000000) pt107.2 hd8.1 (by norm_num)) (imul_nx (-779486503/10000000000) (779486503/10000000000) pt107.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8607593973/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7412225223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6740854347/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-128844659/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-608649053/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2020770929/10000000000) := imul_px (-608649053/2000000000) (-2020770929/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1191626437/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-43908127/312500000) := imul_px (-1191626437/5000000000) (-43908127/312500000) hp8 hs8 (by norm_num)
  have hS8 : (9275335409/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7888400751/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5464305263/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (85108783/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp46 rp47 h1 h2
  have hx9r : (59310232322155654833/1177600000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (3236511802417564503/64000000000000000) := imul_nn (59310232322155654833/1177600000000000000) (3236511802417564503/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 8 (104709/1048576) (320251/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (415/2048) (107771/1048576) (by norm_num) hx9
  have hc9r : (9536812527/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (125027973/125000000) := cos_encl2 _ (415/2048) (isub (9536812527/10000000000) (125027973/125000000) (imul_nn (4871828501/5000000000) (1959078673/2000000000) pt108.1 hd9.1 (by norm_num)) (imul_px (-8273779/400000000) (8273779/400000000) pt108.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (995143197/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (301928317/1000000000) := sin_encl2 _ (415/2048) (iadd (995143197/10000000000) (301928317/1000000000) (imul_nn (400379679/2000000000) (503131993/2500000000) pt108.2 hd9.1 (by norm_num)) (imul_px (-503377599/5000000000) (503377599/5000000000) pt108.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9536812527/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (125027973/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (995143197/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (301928317/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (150966809/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (333408087/1000000000) := imul_nn (150966809/625000000) (333408087/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (25204831/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (251607051/2500000000) := imul_nn (25204831/1000000000) (251607051/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (11690804353/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4777720593/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5212256953/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1431972119/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (24861702024574506603/471040000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1695853920990771837/32000000000000000) := imul_nn (24861702024574506603/471040000000000000) (1695853920990771837/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (1318563/524288) (1431389/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (5371/2048) (56413/524288) (by norm_num) hx10
  have hc10r : (-1843344889/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8098986101/10000000000) := cos_encl2 _ (5371/2048) (isub (-1843344889/2000000000) (-8098986101/10000000000) (imul_py (-8682987313/10000000000) (-8632723233/10000000000) pt109.1 hd10.1 (by norm_num)) (imul_px (-133434283/2500000000) (133434283/2500000000) pt109.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3997418591/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1473674861/2500000000) := sin_encl2 _ (5371/2048) (iadd (3997418591/10000000000) (1473674861/2500000000) (imul_nn (4931701587/10000000000) (77506507/156250000) pt109.2 hd10.1 (by norm_num)) (imul_nx (-233570749/2500000000) (233570749/2500000000) pt109.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1843344889/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8098986101/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3997418591/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1473674861/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-45540399/156250000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-960285437/5000000000) := imul_px (-45540399/156250000) (-960285437/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (189587329/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1864068503/10000000000) := imul_nn (189587329/2000000000) (1864068503/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (8776218817/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8595155749/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1066080077/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1648020311/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp52 rp53 h1 h2
  have hx11r : (129453973144878670641/2355200000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3532099736833314399/64000000000000000) := imul_nn (129453973144878670641/2355200000000000000) (3532099736833314399/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (4927741/1048576) (5162755/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4927/1024) (117507/1048576) (by norm_num) hx11
  have hc11r : (-131624953/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2104853599/10000000000) := cos_encl2 _ (4927/1024) (isub (-131624953/10000000000) (2104853599/10000000000) (imul_nn (6146919/62500000) (494860803/5000000000) pt110.1 hd11.1 (by norm_num)) (imul_nx (-1115131993/10000000000) (1115131993/10000000000) pt110.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-2515453401/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9777507703/10000000000) := sin_encl2 _ (4927/1024) (iadd (-2515453401/2500000000) (-9777507703/10000000000) (imul_py (-9950902027/10000000000) (-123605241/125000000) pt110.2 hd11.1 (by norm_num)) (imul_px (-110911577/10000000000) (110911577/10000000000) pt110.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-131624953/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2104853599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-2515453401/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9777507703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-39686433/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (79329687/1250000000) := imul_px (-39686433/10000000000) (79329687/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (-189609511/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-2184527137/10000000000) := imul_px (-189609511/625000000) (-2184527137/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (273016637/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (8912474497/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1824518121/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (222302697/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-8912474497/10000000000) (-819049911/2500000000) hM hS11 (by norm_num)
  have e2 := imul_px (-33593939903/2000000000) (12791088777/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-436550763/10000000000) (872626557/1250000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-7092748991/400000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (14643495183/5000000000) := iadd (-7092748991/400000000) (14643495183/5000000000) (iadd (-44220543503/2500000000) (2230597791/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (100130520879/5000000000) (410252341691/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (-555756743/10000000000) (1824518121/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (-2085704621/625000000) (-24029798507/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (220641804023/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (44417937237/1000000000) := isub (220641804023/10000000000) (44417937237/1000000000) (isub (49153001379/2500000000) (205404049217/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-79329687/2500000000) (19843217/10000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-34911851213/5000000000) (-12518573187/2500000000) hT hi11 (by norm_num)
  have hY := iadd (-35070510587/5000000000) (-50054449531/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-45670403/500000000) (14606578619/10000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (204799419/2500000000) (189609511/1250000000) hM hi11 (by norm_num)
  have hYI := isub (-607571037/2500000000) (13787380943/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-5300314941407/10000000000) (-5256173720783/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1473/256) hT h2s (by norm_num)
  have g1 := imul_nx (-336377860243/10000000000) (21035059381/10000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-17455925607/10000000000) (0) hwi hi11 (by norm_num)
  have hZ := iadd (-7076675717/200000000) (21035059381/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-45670403/2000000000) (730328931/2000000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (1148225412983/10000000000) (803992099349/5000000000) hw hi11 (by norm_num)
  have hZI := isub (-1608212550713/10000000000) (-143071721041/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-77486029497/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (8064607183/1250000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (12597792821/625000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (54590437631/1250000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_zero
  have hdI : (12597792821/625000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (1/2) (5/8) (1473/64) (5058523/16777216) (0) (12597792821/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (268833/11776) ≤ t) (h4 : t ≤ (1473/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (268833/11776) ≤ t ∧ t ≤ (1473/64) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp68 rp69 h1 h2
  have hx2r : (93170417995610705331/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (510502898483054241/32000000000000000) := imul_nn (93170417995610705331/5888000000000000000) (510502898483054241/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (426955/131072) (443957/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (1701/512) (8501/131072) (by norm_num) hx2
  have hc2r : (-9953773353/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2424999073/2500000000) := cos_encl2 _ (1701/512) (isub (-9953773353/10000000000) (-2424999073/2500000000) (imul_py (-9837229883/10000000000) (-4908269881/5000000000) pt111.1 hd2.1 (by norm_num)) (imul_nx (-11654347/1000000000) (11654347/1000000000) pt111.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1217467143/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-577559493/5000000000) := sin_encl2 _ (1701/512) (iadd (-1217467143/5000000000) (-577559493/5000000000) (imul_py (-449229079/2500000000) (-448284239/2500000000) pt111.2 hd2.1 (by norm_num)) (imul_nx (-63801797/1000000000) (63801797/1000000000) pt111.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9953773353/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2424999073/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1217467143/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-577559493/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-806778111/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2883825481/5000000000) := imul_px (-806778111/1250000000) (-2883825481/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1578859887/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-343418849/5000000000) := imul_px (-1578859887/10000000000) (-343418849/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (443221889/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2116174519/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1578859887/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-343418849/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3r : (147671618699631731637/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1618255901209435527/64000000000000000) := imul_nn (147671618699631731637/5888000000000000000) (1618255901209435527/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (6532963/1048576) (6748317/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (6485/1024) (107677/1048576) (by norm_num) hx3
  have hc3r : (247094767/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10038732121/10000000000) := cos_encl2 _ (6485/1024) (isub (247094767/250000000) (10038732121/10000000000) (imul_nn (2483732911/2500000000) (9987591157/10000000000) pt112.1 hd3.1 (by norm_num)) (imul_px (-12785241/2500000000) (12785241/2500000000) pt112.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-530220491/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (761816301/5000000000) := sin_encl2 _ (6485/1024) (iadd (-530220491/10000000000) (761816301/5000000000) (imul_nn (247696577/5000000000) (498018957/10000000000) pt112.2 hd3.1 (by norm_num)) (imul_px (-205122729/2000000000) (205122729/2000000000) pt112.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (247094767/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (10038732121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-530220491/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (761816301/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2167965991/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (39470099/78125000) := imul_nn (2167965991/5000000000) (39470099/78125000) hp3 hc3 (by norm_num)
  have hi3 : (-2084711/78125000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (383397769/5000000000) := imul_px (-2084711/78125000) (383397769/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3940853547/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (928452171/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-369140579/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (999473/125000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp74 rp75 h1 h2
  have hx4r : (186340835991346418007/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (102100579696545447/3200000000000000) := imul_nn (186340835991346418007/5888000000000000000) (102100579696545447/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 5 (242397/1048576) (514339/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (739/2048) (135971/1048576) (by norm_num) hx4
  have hc4r : (2204881553/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2453456669/2500000000) := cos_encl2 _ (739/2048) (isub (2204881553/2500000000) (2453456669/2500000000) (imul_nn (1159668313/1250000000) (584750399/625000000) pt113.1 hd4.1 (by norm_num)) (imul_px (-114455073/2500000000) (114455073/2500000000) pt113.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2287705379/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2371906847/5000000000) := sin_encl2 _ (739/2048) (iadd (2287705379/10000000000) (2371906847/5000000000) (imul_nn (437614739/1250000000) (3530601161/10000000000) pt113.2 hd4.1 (by norm_num)) (imul_px (-1213212533/10000000000) (1213212533/10000000000) pt113.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2204881553/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2453456669/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2287705379/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2371906847/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (779543007/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4126207359/10000000000) := imul_nn (779543007/2500000000) (4126207359/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (404412819/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (997264351/5000000000) := imul_nn (404412819/5000000000) (997264351/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (5499939561/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (13410729069/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1036877257/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1037243271/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp77 rp78 h1 h2
  have hx5r : (432670022313145584111/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (237070204501674027/6400000000000000) := imul_nn (432670022313145584111/11776000000000000000) (237070204501674027/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (5584453/1048576) (5899707/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (11215/2048) (157627/1048576) (by norm_num) hx5
  have hc5r : (5751954027/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1000208011/1250000000) := cos_encl2 _ (11215/2048) (isub (5751954027/10000000000) (1000208011/1250000000) (imul_nn (683773857/1000000000) (1383175909/2000000000) pt114.1 hd5.1 (by norm_num)) (imul_nx (-1085784543/10000000000) (1085784543/10000000000) pt114.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4131275453/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1220336801/2000000000) := sin_encl2 _ (11215/2048) (iadd (-4131275453/5000000000) (-1220336801/2000000000) (imul_py (-1805730637/2500000000) (-7141312363/10000000000) pt114.2 hd5.1 (by norm_num)) (imul_px (-519814179/5000000000) (519814179/5000000000) pt114.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (5751954027/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1000208011/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4131275453/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1220336801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (860117247/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (731584107/2500000000) := imul_nn (860117247/5000000000) (731584107/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-3021746907/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1824828093/10000000000) := imul_px (-3021746907/10000000000) (-1824828093/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (795007101/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16337065497/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1014656041/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (249658449/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp80 rp81 h1 h2
  have hx6r : (481684073390734619793/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (527852339634847197/12800000000000000) := imul_nn (481684073390734619793/11776000000000000000) (527852339634847197/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (3360437/1048576) (3711307/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3453/1024) (175435/1048576) (by norm_num) hx6
  have hc6r : (-505888813/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-576069551/625000000) := cos_encl2 _ (3453/1024) (isub (-505888813/500000000) (-576069551/625000000) (imul_py (-1947114777/2000000000) (-9599315191/10000000000) pt115.1 hd6.1 (by norm_num)) (imul_nx (-3057619/80000000) (3057619/80000000) pt115.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489157969/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-623615077/10000000000) := sin_encl2 _ (3453/1024) (iadd (-489157969/1250000000) (-623615077/10000000000) (imul_py (-114221289/500000000) (-2252453049/10000000000) pt115.2 hd6.1 (by norm_num)) (imul_nx (-407209493/2500000000) (407209493/2500000000) pt115.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-505888813/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-576069551/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489157969/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-623615077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3301723737/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2404258719/10000000000) := imul_px (-3301723737/10000000000) (-2404258719/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1277011419/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-16266829/1000000000) := imul_px (-1277011419/10000000000) (-16266829/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (9418389879/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6966403389/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5335635583/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (86990159/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7r : (523124863100735869707/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (716581412389947123/16000000000000000) := imul_nn (523124863100735869707/11776000000000000000) (716581412389947123/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 7 (462071/1048576) (843529/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1275/2048) (190729/1048576) (by norm_num) hx7
  have hc7r : (6928852797/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (459227009/500000000) := cos_encl2 _ (1275/2048) (isub (6928852797/10000000000) (459227009/500000000) (imul_nn (7989501363/10000000000) (4061945807/5000000000) pt116.1 hd7.1 (by norm_num)) (imul_px (-530324283/5000000000) (530324283/5000000000) pt116.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (33257907/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7308838259/10000000000) := sin_encl2 _ (1275/2048) (iadd (33257907/78125000) (7308838259/10000000000) (imul_nn (5734693947/10000000000) (728894551/1250000000) pt116.2 hd7.1 (by norm_num)) (imul_px (-1477681851/10000000000) (1477681851/10000000000) pt116.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (6928852797/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (459227009/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (33257907/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7308838259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1610043201/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (272189489/1000000000) := imul_nn (1610043201/10000000000) (272189489/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (9891931/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1083009553/5000000000) := imul_nn (9891931/100000000) (1083009553/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (275710827/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4163675417/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4346442483/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (450601853/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp86 rp87 h1 h2
  have hx8r : (559022507974163992533/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3063017390895710871/64000000000000000) := imul_nn (559022507974163992533/11776000000000000000) (3063017390895710871/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1829163/524288) (2032853/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7543/2048) (101845/524288) (by norm_num) hx8
  have hc8r : (-299079619/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462898179/625000000) := cos_encl2 _ (7543/2048) (isub (-299079619/312500000) (-462898179/625000000) (imul_py (-342771963/400000000) (-8407619597/10000000000) pt117.1 hd8.1 (by norm_num)) (imul_nx (-1001248733/10000000000) (1001248733/10000000000) pt117.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3409474763/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1696230689/5000000000) := sin_encl2 _ (7543/2048) (iadd (-3409474763/5000000000) (-1696230689/5000000000) (imul_py (-644291197/1250000000) (-316067583/625000000) pt117.2 hd8.1 (by norm_num)) (imul_nx (-33292399/200000000) (33292399/200000000) pt117.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-299079619/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-462898179/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3409474763/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1696230689/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-260919027/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1556996707/10000000000) := imul_px (-260919027/1000000000) (-1556996707/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-464757533/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-178294177/2500000000) := imul_px (-464757533/2500000000) (-178294177/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (841924281/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15097704961/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1241094523/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1539832557/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9r : (147671618699694100893/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (3236511802417564503/64000000000000000) := imul_nn (147671618699694100893/2944000000000000000) (3236511802417564503/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3238745/524288) (3454119/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (817/128) (107687/524288) (by norm_num) hx9
  have hc9r : (9536227629/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5077352861/5000000000) := cos_encl2 _ (817/128) (isub (9536227629/10000000000) (5077352861/5000000000) (imul_nn (9740520203/10000000000) (2487603287/2500000000) pt118.1 hd9.1 (by norm_num)) (imul_px (-102146287/5000000000) (102146287/5000000000) pt118.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-214027481/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (15192031/50000000) := sin_encl2 _ (817/128) (iadd (-214027481/2000000000) (15192031/50000000) (imul_nn (60852759/625000000) (994624651/10000000000) pt118.2 hd9.1 (by norm_num)) (imul_px (-2043781549/10000000000) (2043781549/10000000000) pt118.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9536227629/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5077352861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-214027481/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (15192031/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (917623157/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2571970993/10000000000) := imul_nn (917623157/5000000000) (2571970993/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-135521523/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (769563671/10000000000) := imul_px (-135521523/5000000000) (769563671/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2563622281/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8834837977/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6476515661/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (577349057/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-6626128483/10000000000) (-2563622281/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-149061055761/10000000000) (53152197561/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (8258608413/5000000000) (23147738937/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-69584983709/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (73736314217/10000000000) := iadd (-69584983709/5000000000) (73736314217/10000000000) (iadd (-38921796061/2500000000) (632357191/125000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (117049298347/5000000000) (406678635629/10000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (-433011793/5000000000) (2428693373/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-1219693707/5000000000) (6926073039/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (112371915141/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (409984046629/10000000000) := isub (112371915141/5000000000) (409984046629/10000000000) (isub (231669903321/10000000000) (81508931843/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-964489123/10000000000) (-229405789/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-3119112553/5000000000) (8855994433/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-7202714229/10000000000) (2156647161/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (20948317439/5000000000) (29597759943/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (-288586377/10000000000) (101641143/10000000000) hM hi9 (by norm_num)
  have hYI := isub (8358998747/2000000000) (59484106263/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-5300002441407/10000000000) (-5213144351331/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11414444633/2000000000) (1473/128) hT h2s (by norm_num)
  have g1 := imul_py (-1363145254213/10000000000) (-956740395513/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-3119112553/10000000000) (8855994433/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-683132183383/5000000000) (-23697110027/250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10474158719/10000000000) (29597759943/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (-50983616689/1250000000) (143652880553/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-66589360917/5000000000) (87493338691/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-160447152051/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (13712192783/2000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (48442160209/2500000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (196568583647/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_zero
  have hdI : (48442160209/2500000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (5/8) (3/4) (1473/64) (132791/524288) (0) (48442160209/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (133317/5888) ≤ t) (h4 : t ≤ (1473/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (133317/5888) ≤ t ∧ t ≤ (1473/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (46204151335293034719/2944000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (510502898483054241/32000000000000000) := imul_nn (46204151335293034719/2944000000000000000) (510502898483054241/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (409967/131072) (443921/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6671/2048) (16977/131072) (by norm_num) hx2
  have hc2r : (-10082671761/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-970021821/1000000000) := cos_encl2 _ (6671/2048) (isub (-10082671761/10000000000) (-970021821/1000000000) (imul_py (-9933105739/10000000000) (-1231223029/1250000000) pt119.1 hd2.1 (by norm_num)) (imul_nx (-74783011/5000000000) (74783011/5000000000) pt119.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2441311789/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (35382547/2500000000) := sin_encl2 _ (6671/2048) (iadd (-2441311789/10000000000) (35382547/2500000000) (imul_py (-1154733907/10000000000) (-572523847/5000000000) pt119.2 hd2.1 (by norm_num)) (imul_nx (-643288941/5000000000) (643288941/5000000000) pt119.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10082671761/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-970021821/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2441311789/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (35382547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-599519411/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1212526987/2500000000) := imul_px (-599519411/1000000000) (-1212526987/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-290322613/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (10519297/1250000000) := imul_px (-290322613/2000000000) (10519297/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (400480589/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1287473013/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-290322613/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (10519297/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (73231847244121084713/2944000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1618255901209435527/64000000000000000) := imul_nn (73231847244121084713/2944000000000000000) (1618255901209435527/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (6317923/1048576) (6748317/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1595/256) (215197/1048576) (by norm_num) hx3
  have hc3r : (9667669283/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2523561749/2500000000) := cos_encl2 _ (1595/256) (isub (9667669283/10000000000) (2523561749/2500000000) (imul_nn (4887904119/5000000000) (9986108041/10000000000) pt120.1 hd3.1 (by norm_num)) (imul_nx (-21627791/2000000000) (21627791/2000000000) pt120.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-128817447/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (383400657/2500000000) := sin_encl2 _ (1595/256) (iadd (-128817447/500000000) (383400657/2500000000) (imul_py (-263460719/5000000000) (-257912437/5000000000) pt120.2 hd3.1 (by norm_num)) (imul_px (-1024713751/5000000000) (1024713751/5000000000) pt120.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (9667669283/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2523561749/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-128817447/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (383400657/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (3222555083/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (177130413/400000000) := imul_nn (3222555083/10000000000) (177130413/400000000) hp3 hc3 (by norm_num)
  have hi3 : (-1130222373/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (672778433/10000000000) := imul_px (-1130222373/10000000000) (672778433/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (7227360973/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9578152377/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1290917719/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (756932809/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (92408302670648061843/2944000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (102100579696545447/3200000000000000) := imul_nn (92408302670648061843/2944000000000000000) (102100579696545447/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (6559473/1048576) (7102735/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6671/1024) (271631/1048576) (by norm_num) hx4
  have hc4r : (8812477941/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (645473611/625000000) := cos_encl2 _ (6671/1024) (isub (8812477941/10000000000) (645473611/625000000) (imul_nn (1881347559/2000000000) (4866658961/5000000000) pt121.1 hd4.1 (by norm_num)) (imul_px (-297129927/5000000000) (297129927/5000000000) pt121.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-12173749/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2407705277/5000000000) := sin_encl2 _ (6671/1024) (iadd (-12173749/400000000) (2407705277/5000000000) (imul_nn (221704803/1000000000) (2294018799/10000000000) pt121.2 hd4.1 (by norm_num)) (imul_px (-504278351/2000000000) (504278351/2000000000) pt121.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8812477941/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (645473611/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-12173749/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2407705277/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1101559217/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (57052369/156250000) := imul_nn (1101559217/5000000000) (57052369/156250000) hp4 hc4 (by norm_num)
  have hi4 : (-538009/50000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1702505417/10000000000) := imul_px (-538009/50000000) (1702505417/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9430479407/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (13229503993/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1344718619/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1229719113/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (214565434171852524939/5888000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (237070204501674027/6400000000000000) := imul_nn (214565434171852524939/5888000000000000000) (237070204501674027/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (5269165/1048576) (5899603/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (10907/2048) (315219/1048576) (by norm_num) hx5
  have hc5r : (121490809/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (513372239/625000000) := cos_encl2 _ (10907/2048) (isub (121490809/400000000) (513372239/625000000) (imul_nn (2747789177/5000000000) (1151129539/2000000000) pt122.1 hd5.1 (by norm_num)) (imul_nx (-2458308129/10000000000) (2458308129/10000000000) pt122.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-990780327/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1519454237/2500000000) := sin_encl2 _ (10907/2048) (iadd (-990780327/1000000000) (-1519454237/2500000000) (imul_py (-8177561961/10000000000) (-7808058257/10000000000) pt122.2 hd5.1 (by norm_num)) (imul_px (-1730241309/10000000000) (1730241309/10000000000) pt122.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (121490809/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (513372239/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-990780327/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1519454237/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (303726823/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (491309359/2000000000) := imul_nn (303726823/5000000000) (491309359/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-59262511/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-37986331/312500000) := imul_px (-59262511/200000000) (-37986331/312500000) hp5 hs5 (by norm_num)
  have hS5 : (10037933053/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3921512697/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1413140697/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (621937817/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (238871997158952090357/5888000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (527852339634847197/12800000000000000) := imul_nn (238871997158952090357/5888000000000000000) (527852339634847197/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (376153/131072) (463911/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (6563/2048) (43879/131072) (by norm_num) hx6
  have hc6r : (-10190919687/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9210163091/10000000000) := cos_encl2 _ (6563/2048) (isub (-10190919687/10000000000) (-9210163091/10000000000) (imul_py (-2495040833/2500000000) (-4710459723/5000000000) pt123.1 hd6.1 (by norm_num)) (imul_nx (-42151271/2000000000) (42151271/2000000000) pt123.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1985308299/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2746783481/10000000000) := sin_encl2 _ (6563/2048) (iadd (-1985308299/5000000000) (2746783481/10000000000) (imul_py (-19673603/312500000) (-594277821/10000000000) pt123.2 hd6.1 (by norm_num)) (imul_nx (-1670530651/5000000000) (1670530651/5000000000) pt123.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-10190919687/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9210163091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1985308299/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2746783481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1329138311/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1535025717/10000000000) := imul_px (-1329138311/5000000000) (-1535025717/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-517862843/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (716491793/10000000000) := imul_px (-517862843/5000000000) (716491793/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7379656431/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14151025071/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3344144237/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1960367427/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (259422903341482645143/5888000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (716581412389947123/16000000000000000) := imul_nn (259422903341482645143/5888000000000000000) (716581412389947123/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 7 (20135/262144) (210777/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (451/1024) (95321/262144) (by norm_num) hx7
  have hc7r : (3448728639/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2648975843/2500000000) := cos_encl2 _ (451/1024) (isub (3448728639/5000000000) (2648975843/2500000000) (imul_nn (8447675061/10000000000) (9045685589/10000000000) pt124.1 hd7.1 (by norm_num)) (imul_px (-1550217783/10000000000) (1550217783/10000000000) pt124.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (692237127/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510496183/2000000000) := sin_encl2 _ (451/1024) (iadd (692237127/10000000000) (1510496183/2000000000) (imul_nn (3981436179/10000000000) (4263281863/10000000000) pt124.2 hd7.1 (by norm_num)) (imul_px (-822299763/2500000000) (822299763/2500000000) pt124.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3448728639/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2648975843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (692237127/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1510496183/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (492675079/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2462151321/10000000000) := imul_nn (492675079/5000000000) (2462151321/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (98890929/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1754956629/10000000000) := imul_nn (98890929/10000000000) (1754956629/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (8365006589/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2076647049/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1317879509/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (464415507/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (277224908012006044617/5888000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3063017390895710871/64000000000000000) := imul_nn (277224908012006044617/5888000000000000000) (3063017390895710871/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (3251353/1048576) (4066151/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3573/1024) (407399/1048576) (by norm_num) hx8
  have hc8r : (-2145085907/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3684190229/5000000000) := cos_encl2 _ (3573/1024) (isub (-2145085907/2000000000) (-3684190229/5000000000) (imul_py (-2350426909/2500000000) (-8692102357/10000000000) pt125.1 hd8.1 (by norm_num)) (imul_nx (-1323721899/10000000000) (1323721899/10000000000) pt125.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-35299217/50000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (125730447/2500000000) := sin_encl2 _ (3573/1024) (iadd (-35299217/50000000) (125730447/2500000000) (imul_py (-212939743/625000000) (-787471431/2500000000) pt125.2 hd8.1 (by norm_num)) (imul_nx (-456600939/1250000000) (456600939/1250000000) pt125.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2145085907/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3684190229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-35299217/50000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (125730447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-563686401/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-460523339/5000000000) := imul_px (-563686401/2500000000) (-460523339/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1484150431/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (105726367/10000000000) := imul_px (-1484150431/10000000000) (105726367/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1222052197/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7846064857/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1009193497/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3821050423/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (73231847244152014257/1472000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (3236511802417564503/64000000000000000) := imul_nn (73231847244152014257/1472000000000000000) (3236511802417564503/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3023705/524288) (3454119/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (3163/512) (215207/524288) (by norm_num) hx9
  have hc9r : (8674636203/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5188249863/5000000000) := cos_encl2 _ (3163/512) (isub (8674636203/10000000000) (5188249863/5000000000) (imul_nn (9106683921/10000000000) (1243056501/1250000000) pt126.1 hd9.1 (by norm_num)) (imul_nx (-216023859/5000000000) (216023859/5000000000) pt126.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-641812849/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3118063001/10000000000) := sin_encl2 _ (3163/512) (iadd (-641812849/1250000000) (3118063001/10000000000) (imul_py (-1052556069/10000000000) (-481941861/5000000000) pt126.2 hd9.1 (by norm_num)) (imul_px (-4081946723/10000000000) (4081946723/10000000000) pt126.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (8674636203/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5188249863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-641812849/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3118063001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (7710779/80000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1996959711/10000000000) := imul_nn (7710779/80000000) (1996959711/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-49406811/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (75008991/1250000000) := imul_px (-49406811/500000000) (75008991/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (176852709/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (707563577/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2265421049/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (4421122351/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1677719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp128 rp129 h1 h2
  have hx10r : (30697373684256244587/588800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1695853920990771837/32000000000000000) := imul_nn (30697373684256244587/588800000000000000) (1695853920990771837/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (980233/524288) (1431287/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (2355/1024) (225527/524288) (by norm_num) hx10
  have hc10r : (-4934789279/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2836736767/10000000000) := cos_encl2 _ (2355/1024) (isub (-4934789279/5000000000) (-2836736767/10000000000) (imul_py (-6661303631/10000000000) (-3022505847/5000000000) pt127.1 hd10.1 (by norm_num)) (imul_px (-3208274927/10000000000) (3208274927/10000000000) pt127.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (975725651/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2064754089/2000000000) := sin_encl2 _ (2355/1024) (iadd (975725651/2500000000) (2064754089/2000000000) (imul_nn (6768319749/10000000000) (74583533/100000000) pt127.2 hd10.1 (by norm_num)) (imul_nx (-573083429/2000000000) (573083429/2000000000) pt127.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-4934789279/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2836736767/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (975725651/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2064754089/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-877544071/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-283673237/10000000000) := imul_px (-877544071/5000000000) (-283673237/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (78057931/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (183585621/1000000000) := imul_nn (78057931/2000000000) (183585621/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2659510109/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4351354047/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-8671394541/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6256978561/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-4351354047/10000000000) (0) hM hS10 (by norm_num)
  have e2 := imul_px (-199577564983/10000000000) (72004136097/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (-877544071/500000000) (-283673237/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-4429596009/200000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (8823221239/625000000) := iadd (-4429596009/200000000) (8823221239/625000000) (iadd (-20392891903/1000000000) (72004136097/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (120434072419/10000000000) (25037283247/625000000) hT hS10 (by norm_num)
  have f2 := imul_nx (-1564244641/10000000000) (541962159/2500000000) hM hI10 (by norm_num)
  have f3 := icmul (78057931/200000000) (183585621/100000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (99907661683/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (398257880043/10000000000) := isub (99907661683/10000000000) (398257880043/10000000000) (isub (118266223783/10000000000) (402160776593/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (109693009/2500000000) hM hr10 (by norm_num)
  have u2 := imul_nn (883699829/1000000000) (10563344521/2500000000) hT hi10 (by norm_num)
  have hY := iadd (883699829/1000000000) (1067303753/250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-40394450519/10000000000) (-1284594597/2000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-458964053/10000000000) (0) hM hi10 (by norm_num)
  have hYI := isub (-40394450519/10000000000) (-1491002233/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-5299689941407/10000000000) (-2563335582971/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (113210767663/10000000000) (1473/64) hT h2s (by norm_num)
  have g1 := imul_nx (145429940467/10000000000) (186028459449/2000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (883699829/2000000000) (10563344521/2500000000) hwi hi10 (by norm_num)
  have hZ := iadd (37462109903/2500000000) (972395675329/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-40394450519/10000000000) (-802871623/2500000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-972946869001/10000000000) (-40017734413/2000000000) hw hi10 (by norm_num)
  have hZI := isub (79847110773/5000000000) (969735382509/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-120788569257/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (72428168987/5000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (203555569/19531250) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (426536233491/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_zero
  have hdI : (203555569/19531250)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (3/4) (1) (1473/64) (745865/4194304) (0) (203555569/19531250) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

end RB2_H2_c15
end EM

#print axioms EM.RB2_H2_c15.tile0
#print axioms EM.RB2_H2_c15.tile1
#print axioms EM.RB2_H2_c15.tile2
#print axioms EM.RB2_H2_c15.tile3
#print axioms EM.RB2_H2_c15.tile4
#print axioms EM.RB2_H2_c15.tile5
#print axioms EM.RB2_H2_c15.tile6
#print axioms EM.RB2_H2_c15.tile7
