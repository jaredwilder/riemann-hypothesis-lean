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
namespace RB2_H2_c2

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

theorem pt0 : ((-914618677/1250000000) ≤ Real.cos (2449/1024) ∧ Real.cos (2449/1024) ≤ (-1463389883/2000000000)) ∧ ((3408161207/5000000000) ≤ Real.sin (2449/1024) ∧ Real.sin (2449/1024) ≤ (1363264483/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((363728049/2500000000) ≤ Real.cos (4975/1024) ∧ Real.cos (4975/1024) ≤ (1454912197/10000000000)) ∧ ((-9893595429/10000000000) ≤ Real.sin (4975/1024) ∧ Real.sin (4975/1024) ≤ (-2473398857/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((356210119/5000000000) ≤ Real.cos (9797/2048) ∧ Real.cos (9797/2048) ≤ (712420239/10000000000)) ∧ ((-9974590589/10000000000) ≤ Real.sin (9797/2048) ∧ Real.sin (9797/2048) ≤ (-2493647647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((5675368809/10000000000) ≤ Real.cos (1981/2048) ∧ Real.cos (1981/2048) ≤ (567536881/1000000000)) ∧ ((4116739877/5000000000) ≤ Real.sin (1981/2048) ∧ Real.sin (1981/2048) ≤ (1646695951/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2031694451/5000000000) ≤ Real.cos (4397/1024) ∧ Real.cos (4397/1024) ≤ (-4063388901/10000000000)) ∧ ((-182744489/200000000) ≤ Real.sin (4397/1024) ∧ Real.sin (4397/1024) ≤ (-9137224449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((6277866947/10000000000) ≤ Real.cos (1827/2048) ∧ Real.cos (1827/2048) ≤ (1569466737/2500000000)) ∧ ((486490889/625000000) ≤ Real.sin (1827/2048) ∧ Real.sin (1827/2048) ≤ (311354169/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-9575290641/10000000000) ≤ Real.cos (7033/2048) ∧ Real.cos (7033/2048) ≤ (-119691133/125000000)) ∧ ((-720841919/2500000000) ≤ Real.sin (7033/2048) ∧ Real.sin (7033/2048) ≤ (-115334707/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8388300443/10000000000) ≤ Real.cos (11689/2048) ∧ Real.cos (11689/2048) ≤ (2097075111/2500000000)) ∧ ((-2721966921/5000000000) ≤ Real.sin (11689/2048) ∧ Real.sin (11689/2048) ≤ (-5443933841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((55770107/625000000) ≤ Real.cos (1517/1024) ∧ Real.cos (1517/1024) ≤ (892321713/10000000000)) ∧ ((9960108531/10000000000) ≤ Real.sin (1517/1024) ∧ Real.sin (1517/1024) ≤ (2490027133/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 19 32 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 18 32 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-976484391/1000000000) ≤ Real.cos (6879/2048) ∧ Real.cos (6879/2048) ≤ (-9764843909/10000000000)) ∧ ((-17247049/80000000) ≤ Real.sin (6879/2048) ∧ Real.sin (6879/2048) ≤ (-538970281/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 19 32 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 18 32 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((3653760951/10000000000) ≤ Real.cos (10417/2048) ∧ Real.cos (10417/2048) ≤ (456720119/1250000000)) ∧ ((-9308599837/10000000000) ≤ Real.sin (10417/2048) ∧ Real.sin (10417/2048) ≤ (-2327149959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 19 32 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 18 32 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((4600728829/5000000000) ≤ Real.cos (103/256) ∧ Real.cos (103/256) ≤ (9201457659/10000000000)) ∧ ((1957880037/5000000000) ≤ Real.sin (103/256) ∧ Real.sin (103/256) ≤ (156630403/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 19 32 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 18 32 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-3148674093/10000000000) ≤ Real.cos (3873/2048) ∧ Real.cos (3873/2048) ≤ (-787168523/2500000000)) ∧ ((9491356671/10000000000) ≤ Real.sin (3873/2048) ∧ Real.sin (3873/2048) ≤ (9268903/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 19 32 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 18 32 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9898516803/10000000000) ≤ Real.cos (3363/1024) ∧ Real.cos (3363/1024) ≤ (-4949258401/5000000000)) ∧ ((-177630459/1250000000) ≤ Real.sin (3363/1024) ∧ Real.sin (3363/1024) ≤ (-1421043671/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 19 32 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 18 32 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1857274381/2500000000) ≤ Real.cos (1233/512) ∧ Real.cos (1233/512) ≤ (-7429097523/10000000000)) ∧ ((6693915893/10000000000) ≤ Real.sin (1233/512) ∧ Real.sin (1233/512) ≤ (3346957947/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((427607971/2500000000) ≤ Real.cos (10003/2048) ∧ Real.cos (10003/2048) ≤ (342086377/2000000000)) ∧ ((-9852635321/10000000000) ≤ Real.sin (10003/2048) ∧ Real.sin (10003/2048) ≤ (-246315883/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((516720729/5000000000) ≤ Real.cos (9863/2048) ∧ Real.cos (9863/2048) ≤ (1033441459/10000000000)) ∧ ((-9946456593/10000000000) ≤ Real.sin (9863/2048) ∧ Real.sin (9863/2048) ≤ (-621653537/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((5324725507/10000000000) ≤ Real.cos (2067/2048) ∧ Real.cos (2067/2048) ≤ (1331181377/2500000000)) ∧ ((846447271/1000000000) ≤ Real.sin (2067/2048) ∧ Real.sin (2067/2048) ≤ (8464472711/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-3644419897/10000000000) ≤ Real.cos (8887/2048) ∧ Real.cos (8887/2048) ≤ (-455552487/1250000000)) ∧ ((-931226093/1000000000) ≤ Real.sin (8887/2048) ∧ Real.sin (8887/2048) ≤ (-9312260929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((1178092927/2000000000) ≤ Real.cos (1927/2048) ∧ Real.cos (1927/2048) ≤ (1472616159/2500000000)) ∧ ((808099167/1000000000) ≤ Real.sin (1927/2048) ∧ Real.sin (1927/2048) ≤ (8080991671/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-9414944607/10000000000) ≤ Real.cos (3569/1024) ∧ Real.cos (3569/1024) ≤ (-4707472303/5000000000)) ∧ ((-421285571/1250000000) ≤ Real.sin (3569/1024) ∧ Real.sin (3569/1024) ≤ (-3370284567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((8668462017/10000000000) ≤ Real.cos (11799/2048) ∧ Real.cos (11799/2048) ≤ (4334231009/5000000000)) ∧ ((-4985756337/10000000000) ≤ Real.sin (11799/2048) ∧ Real.sin (11799/2048) ≤ (-311609771/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((336805807/10000000000) ≤ Real.cos (787/512) ∧ Real.cos (787/512) ≤ (21050363/625000000)) ∧ ((4997163241/5000000000) ≤ Real.sin (787/512) ∧ Real.sin (787/512) ≤ (9994326483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-9623166287/10000000000) ≤ Real.cos (3499/1024) ∧ Real.cos (3499/1024) ≤ (-4811583143/5000000000)) ∧ ((-42489287/156250000) ≤ Real.sin (3499/1024) ∧ Real.sin (3499/1024) ≤ (-2719314367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((2100734129/5000000000) ≤ Real.cos (10539/2048) ∧ Real.cos (10539/2048) ≤ (4201468259/10000000000)) ∧ ((-4537280697/5000000000) ≤ Real.sin (10539/2048) ∧ Real.sin (10539/2048) ≤ (-9074561393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((8943289709/10000000000) ≤ Real.cos (475/1024) ∧ Real.cos (475/1024) ≤ (894328971/1000000000)) ∧ ((559262477/1250000000) ≤ Real.sin (475/1024) ∧ Real.sin (475/1024) ≤ (4474099817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-3744406971/10000000000) ≤ Real.cos (4003/2048) ∧ Real.cos (4003/2048) ≤ (-374440697/1000000000)) ∧ ((9272508637/10000000000) ≤ Real.sin (4003/2048) ∧ Real.sin (4003/2048) ≤ (4636254319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 20 32 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 19 32 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 20 32 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 19 32 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 20 32 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 19 32 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 20 32 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 19 32 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((-753598939/1000000000) ≤ Real.cos (4965/2048) ∧ Real.cos (4965/2048) ≤ (-7535989389/10000000000)) ∧ ((6573344957/10000000000) ≤ Real.sin (4965/2048) ∧ Real.sin (4965/2048) ≤ (3286672479/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((98000913/500000000) ≤ Real.cos (10055/2048) ∧ Real.cos (10055/2048) ≤ (1960018261/10000000000)) ∧ ((-4903017653/5000000000) ≤ Real.sin (10055/2048) ∧ Real.sin (10055/2048) ≤ (-1961207061/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((84586843/625000000) ≤ Real.cos (9929/2048) ∧ Real.cos (9929/2048) ≤ (1353389489/10000000000)) ∧ ((-4953996793/5000000000) ≤ Real.sin (9929/2048) ∧ Real.sin (9929/2048) ≤ (-1981598717/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((-969030909/1000000000) ≤ Real.cos (6945/2048) ∧ Real.cos (6945/2048) ≤ (-9690309089/10000000000)) ∧ ((-2469394611/10000000000) ≤ Real.sin (6945/2048) ∧ Real.sin (6945/2048) ≤ (-246939461/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((4968932217/10000000000) ≤ Real.cos (269/256) ∧ Real.cos (269/256) ≤ (2484466109/5000000000)) ∧ ((4339058441/5000000000) ≤ Real.sin (269/256) ∧ Real.sin (269/256) ≤ (8678116883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((-321793709/1000000000) ≤ Real.cos (2245/512) ∧ Real.cos (2245/512) ≤ (-3217937089/10000000000)) ∧ ((-9468098061/10000000000) ≤ Real.sin (2245/512) ∧ Real.sin (2245/512) ≤ (-473404903/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((2746550987/5000000000) ≤ Real.cos (1013/1024) ∧ Real.cos (1013/1024) ≤ (219724079/400000000)) ∧ ((1044523147/1250000000) ≤ Real.sin (1013/1024) ∧ Real.sin (1013/1024) ≤ (8356185177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((-46149281/50000000) ≤ Real.cos (7243/2048) ∧ Real.cos (7243/2048) ≤ (-9229856199/10000000000)) ∧ ((-3848344389/10000000000) ≤ Real.sin (7243/2048) ∧ Real.sin (7243/2048) ≤ (-962086097/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((2231456227/2500000000) ≤ Real.cos (5955/1024) ∧ Real.cos (5955/1024) ≤ (8925824909/10000000000)) ∧ ((-4508841281/10000000000) ≤ Real.sin (5955/1024) ∧ Real.sin (5955/1024) ≤ (-14090129/31250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((-14039689/625000000) ≤ Real.cos (3263/2048) ∧ Real.cos (3263/2048) ≤ (-224635023/10000000000)) ∧ ((2499369159/2500000000) ≤ Real.sin (3263/2048) ∧ Real.sin (3263/2048) ≤ (9997476637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((-9449007631/10000000000) ≤ Real.cos (7117/2048) ∧ Real.cos (7117/2048) ≤ (-944900763/1000000000)) ∧ ((-3273569121/10000000000) ≤ Real.sin (7117/2048) ∧ Real.sin (7117/2048) ≤ (-20459807/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((4738570927/10000000000) ≤ Real.cos (5331/1024) ∧ Real.cos (5331/1024) ≤ (296160683/625000000)) ∧ ((-8806017577/10000000000) ≤ Real.sin (5331/1024) ∧ Real.sin (5331/1024) ≤ (-1100752197/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 17 32 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 16 32 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((4324415441/5000000000) ≤ Real.cos (1077/2048) ∧ Real.cos (1077/2048) ≤ (8648830883/10000000000)) ∧ ((627466687/1250000000) ≤ Real.sin (1077/2048) ∧ Real.sin (1077/2048) ≤ (5019733497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp122 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 17 32 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 16 32 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((-4320654663/10000000000) ≤ Real.cos (1033/512) ∧ Real.cos (1033/512) ≤ (-2160327331/5000000000)) ∧ ((9018422439/10000000000) ≤ Real.sin (1033/512) ∧ Real.sin (1033/512) ≤ (225460561/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 17 32 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 16 32 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((-9632404589/10000000000) ≤ Real.cos (6991/2048) ∧ Real.cos (6991/2048) ≤ (-2408101147/2500000000)) ∧ ((-1343203433/5000000000) ≤ Real.sin (6991/2048) ∧ Real.sin (6991/2048) ≤ (-537281373/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 17 32 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 16 32 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((15275113/1250000000) ≤ Real.cos (2419/512) ∧ Real.cos (2419/512) ≤ (24440181/2000000000)) ∧ ((-249981333/250000000) ≤ Real.sin (2419/512) ∧ Real.sin (2419/512) ≤ (-9999253319/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 17 32 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 16 32 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((2371314839/2500000000) ≤ Real.cos (763/128) ∧ Real.cos (763/128) ≤ (9485259357/10000000000)) ∧ ((-49484291/156250000) ≤ Real.sin (763/128) ∧ Real.sin (763/128) ≤ (-3166994623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 17 32 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 16 32 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((-764092467/1000000000) ≤ Real.cos (2499/1024) ∧ Real.cos (2499/1024) ≤ (-7640924669/10000000000)) ∧ ((6451067369/10000000000) ≤ Real.sin (2499/1024) ∧ Real.sin (2499/1024) ≤ (645106737/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((2213103111/10000000000) ≤ Real.cos (2527/512) ∧ Real.cos (2527/512) ≤ (276637889/1250000000)) ∧ ((-609502149/625000000) ≤ Real.sin (2527/512) ∧ Real.sin (2527/512) ≤ (-9752034383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((1676745959/10000000000) ≤ Real.cos (2499/512) ∧ Real.cos (2499/512) ≤ (41918649/250000000)) ∧ ((-9858423961/10000000000) ≤ Real.sin (2499/512) ∧ Real.sin (2499/512) ≤ (-246460599/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-1198829911/1250000000) ≤ Real.cos (3511/1024) ∧ Real.cos (3511/1024) ≤ (-9590639287/10000000000)) ∧ ((-2831896549/10000000000) ≤ Real.sin (3511/1024) ∧ Real.sin (3511/1024) ≤ (-707974137/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((4600245869/10000000000) ≤ Real.cos (1119/1024) ∧ Real.cos (1119/1024) ≤ (460024587/1000000000)) ∧ ((8879061771/10000000000) ≤ Real.sin (1119/1024) ∧ Real.sin (1119/1024) ≤ (2219765443/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((1015740049/2000000000) ≤ Real.cos (1063/1024) ∧ Real.cos (1063/1024) ≤ (2539350123/5000000000)) ∧ ((2153584277/2500000000) ≤ Real.sin (1063/1024) ∧ Real.sin (1063/1024) ≤ (8614337109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-9020511833/10000000000) ≤ Real.cos (1837/512) ∧ Real.cos (1837/512) ≤ (-1127563979/1250000000)) ∧ ((-4316290803/10000000000) ≤ Real.sin (1837/512) ∧ Real.sin (1837/512) ≤ (-2158145401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((9155010773/10000000000) ≤ Real.cos (3005/512) ∧ Real.cos (3005/512) ≤ (4577505387/5000000000)) ∧ ((-4023155197/10000000000) ≤ Real.sin (3005/512) ∧ Real.sin (3005/512) ≤ (-1005788799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-785367747/10000000000) ≤ Real.cos (1689/1024) ∧ Real.cos (1689/1024) ≤ (-392683873/5000000000)) ∧ ((2492278043/2500000000) ≤ Real.sin (1689/1024) ∧ Real.sin (1689/1024) ≤ (9969112173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-4621477891/5000000000) ≤ Real.cos (1809/512) ∧ Real.cos (1809/512) ≤ (-9242955781/10000000000)) ∧ ((-3816774611/10000000000) ≤ Real.sin (1809/512) ∧ Real.sin (1809/512) ≤ (-381677461/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((328661659/625000000) ≤ Real.cos (10785/2048) ∧ Real.cos (10785/2048) ≤ (1051717309/2000000000)) ∧ ((-8505719697/10000000000) ≤ Real.sin (10785/2048) ∧ Real.sin (10785/2048) ≤ (-531607481/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((4161915543/5000000000) ≤ Real.cos (1203/2048) ∧ Real.cos (1203/2048) ≤ (8323831087/10000000000)) ∧ ((5542006499/10000000000) ≤ Real.sin (1203/2048) ∧ Real.sin (1203/2048) ≤ (11084013/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-976805427/2000000000) ≤ Real.cos (2131/1024) ∧ Real.cos (2131/1024) ≤ (-2442013567/5000000000)) ∧ ((8726183527/10000000000) ≤ Real.sin (2131/1024) ∧ Real.sin (2131/1024) ≤ (1090772941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-117992207/125000000) ≤ Real.cos (7123/2048) ∧ Real.cos (7123/2048) ≤ (-9439376559/10000000000)) ∧ ((-3301237673/10000000000) ≤ Real.sin (7123/2048) ∧ Real.sin (7123/2048) ≤ (-412654709/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((780588739/10000000000) ≤ Real.cos (9811/2048) ∧ Real.cos (9811/2048) ≤ (39029437/500000000)) ∧ ((-9969487511/10000000000) ≤ Real.sin (9811/2048) ∧ Real.sin (9811/2048) ≤ (-996948751/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 18 32 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 17 32 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 18 32 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 17 32 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 18 32 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 17 32 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 18 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 17 32 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (1015959/47104) ≤ t) (h4 : t ≤ (2034117/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1015959/47104) ≤ t ∧ t ≤ (2034117/94208) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (352104558206777652213/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (704971231740430986789/47104000000000000000) := imul_nn (352104558206777652213/23552000000000000000) (704971231740430986789/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2499071/1048576) (2516481/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2449/1024) (8705/1048576) (by norm_num) hx2
  have hc2r : (-3686768359/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-290404399/400000000) := cos_encl2 _ (2449/1024) (isub (-3686768359/5000000000) (-290404399/400000000) (imul_py (-914618677/1250000000) (-7316697277/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28293651/5000000000) (28293651/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (844418019/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (687706579/1000000000) := sin_encl2 _ (2449/1024) (iadd (844418019/1250000000) (687706579/1000000000) (imul_nn (6816087527/10000000000) (1363264483/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-485947/80000000) (485947/80000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3686768359/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-290404399/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (844418019/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (687706579/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4992827417/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2405340357/5000000000) := imul_px (-4992827417/10000000000) (-2405340357/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4476213713/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4656653101/10000000000) := imul_nn (4476213713/10000000000) (4656653101/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5007172583/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2594659643/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4476213713/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4656653101/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (558072521091008746851/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2234705932790518238883/94208000000000000000) := imul_nn (558072521091008746851/23552000000000000000) (2234705932790518238883/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5080739/1048576) (5108061/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4975/1024) (13661/1048576) (by norm_num) hx3
  have hc3r : (165736691/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49493981/312500000) := cos_encl2 _ (4975/1024) (isub (165736691/1250000000) (49493981/312500000) (imul_nn (1454788723/10000000000) (1454912197/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-25779039/2000000000) (25779039/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2478137559/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2468450247/2500000000) := sin_encl2 _ (4975/1024) (iadd (-2478137559/2500000000) (-2468450247/2500000000) (imul_py (-9893595429/10000000000) (-1978551159/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-18954807/10000000000) (18954807/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (165736691/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (49493981/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2478137559/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2468450247/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (172646509/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (213433117/2500000000) := imul_nn (172646509/2500000000) (213433117/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-534324187/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2571363743/5000000000) := imul_px (-534324187/1000000000) (-2571363743/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (5697758619/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3021525877/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-867028157/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-97214877/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (704209116414027725361/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140994246347995882563/4710400000000000000) := imul_nn (704209116414027725361/23552000000000000000) (140994246347995882563/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2499511/524288) (2516553/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (9797/2048) (8521/524288) (by norm_num) hx4
  have hc4r : (34388371/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (17490649/200000000) := cos_encl2 _ (9797/2048) (isub (34388371/625000000) (17490649/200000000) (imul_nn (712326147/10000000000) (712420239/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-162112211/10000000000) (162112211/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2496542303/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9961694599/10000000000) := sin_encl2 _ (9797/2048) (iadd (-2496542303/2500000000) (-9961694599/10000000000) (imul_py (-9974590589/10000000000) (-4986636611/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-11578623/10000000000) (11578623/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (34388371/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (17490649/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2496542303/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9961694599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (120789261/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (40097503/1000000000) := imul_nn (120789261/5000000000) (40097503/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (-143083759/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4373810453/10000000000) := imul_px (-143083759/312500000) (-4373810453/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (5939337141/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (201375837/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1089141689/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2429942419/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1635122932077687912153/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (327378501812852455383/9420800000000000000) := imul_nn (1635122932077687912153/47104000000000000000) (327378501812852455383/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (864317/262144) (874179/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6791/2048) (4931/262144) (by norm_num) hx5
  have hc5r : (-1976212613/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9814070273/10000000000) := cos_encl2 _ (6791/2048) (isub (-1976212613/2000000000) (-9814070273/10000000000) (imul_py (-9848437829/10000000000) (-9846695509/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-8156309/2500000000) (8156309/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1919688977/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1548878537/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1919688977/10000000000) (-1548878537/10000000000) (imul_py (-86721859/500000000) (-867065167/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-185251797/10000000000) (185251797/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1976212613/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9814070273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1919688977/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1548878537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1998035423/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3774292379/10000000000) := imul_px (-1998035423/5000000000) (-3774292379/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-155271009/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-595667271/10000000000) := imul_px (-155271009/2000000000) (-595667271/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (388653259/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (533946881/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-622206349/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5455552109/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1820354158596516624039/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (728929679253914783313/18841600000000000000) := imul_nn (1820354158596516624039/47104000000000000000) (728929679253914783313/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (496139/524288) (518133/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1981/2048) (10997/524288) (by norm_num) hx6
  have hc6r : (2750711093/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2924033489/5000000000) := cos_encl2 _ (1981/2048) (isub (2750711093/5000000000) (2924033489/5000000000) (imul_nn (2837060177/5000000000) (567536881/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-21587271/1250000000) (21587271/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (811262707/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8352521257/10000000000) := sin_encl2 _ (1981/2048) (iadd (811262707/1000000000) (8352521257/10000000000) (imul_nn (2057917143/2500000000) (1646695951/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59520751/5000000000) (59520751/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2750711093/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2924033489/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (811262707/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8352521257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (474665347/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2134530909/10000000000) := imul_nn (474665347/2500000000) (2134530909/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2799845431/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3048650923/10000000000) := imul_nn (2799845431/10000000000) (3048650923/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3841927683/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2402132657/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3422218059/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1203450593/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1976964929123137834461/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (989552228666939627967/23552000000000000000) := imul_nn (1976964929123137834461/47104000000000000000) (989552228666939627967/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2239285/524288) (2263243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4397/1024) (11979/524288) (by norm_num) hx7
  have hc7r : (-1068039347/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-770711959/2000000000) := cos_encl2 _ (4397/1024) (isub (-1068039347/2500000000) (-770711959/2000000000) (imul_py (-2031694451/5000000000) (-4062328281/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-104384243/5000000000) (104384243/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1846013057/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9041998629/10000000000) := sin_encl2 _ (4397/1024) (iadd (-1846013057/2000000000) (-9041998629/10000000000) (imul_py (-182744489/200000000) (-1141854933/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18568167/2000000000) (18568167/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1068039347/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-770711959/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1846013057/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9041998629/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1429814891/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-606813123/5000000000) := imul_px (-1429814891/10000000000) (-606813123/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-386142281/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-711913623/2500000000) := imul_px (-386142281/1250000000) (-711913623/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (301514099/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (897659767/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6511356307/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2627277839/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2112627349242554581059/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4229827390438975363059/94208000000000000000) := imul_nn (2112627349242554581059/47104000000000000000) (4229827390438975363059/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (909801/1048576) (961047/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1827/2048) (25623/1048576) (by norm_num) hx8
  have hc8r : (3042893197/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6468073187/10000000000) := cos_encl2 _ (1827/2048) (isub (3042893197/5000000000) (6468073187/10000000000) (imul_nn (6275992633/10000000000) (1569466737/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-190206239/10000000000) (190206239/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3814062173/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7937260163/10000000000) := sin_encl2 _ (1827/2048) (iadd (3814062173/5000000000) (7937260163/10000000000) (imul_nn (1945382571/2500000000) (311354169/400000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-76702969/5000000000) (76702969/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3042893197/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6468073187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3814062173/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7937260163/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1770544201/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (125506743/625000000) := imul_nn (1770544201/10000000000) (125506743/625000000) hp8 hc8 (by norm_num)
  have hi8 : (443851639/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1232119233/5000000000) := imul_nn (443851639/2000000000) (1232119233/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (4182656993/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1399686739/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-67064033/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-697579303/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (558072521091244449339/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4469411865579232215987/94208000000000000000) := imul_nn (558072521091244449339/11776000000000000000) (4469411865579232215987/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (893483/262144) (906965/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (7033/2048) (6741/262144) (by norm_num) hx9
  have hc9r : (-9649436079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2374494837/2500000000) := cos_encl2 _ (7033/2048) (isub (-9649436079/10000000000) (-2374494837/2500000000) (imul_py (-9575290641/10000000000) (-4786062393/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-37072719/5000000000) (37072719/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3129595071/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2636186959/10000000000) := sin_encl2 _ (7033/2048) (iadd (-3129595071/10000000000) (-2636186959/10000000000) (imul_py (-720841919/2500000000) (-1441207177/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-49245479/2000000000) (49245479/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9649436079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2374494837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3129595071/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2636186959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-700939799/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2576614579/10000000000) := imul_px (-700939799/2500000000) (-2576614579/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-454670661/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-715145559/10000000000) := imul_px (-454670661/5000000000) (-715145559/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1378897797/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3022132377/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2600719717/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3505462771/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (233933204849218704249/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (101820162643643136951/2048000000000000000) := imul_nn (233933204849218704249/4710400000000000000) (101820162643643136951/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (186137/32768) (187911/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (11689/2048) (887/32768) (by norm_num) hx10
  have hc10r : (4118932447/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8535662789/10000000000) := cos_encl2 _ (11689/2048) (isub (4118932447/5000000000) (8535662789/10000000000) (imul_nn (8385227239/10000000000) (2097075111/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-29472469/2000000000) (29472469/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5670997517/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5214875683/10000000000) := sin_encl2 _ (11689/2048) (iadd (-5670997517/10000000000) (-5214875683/10000000000) (imul_py (-2721966921/5000000000) (-2720969679/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-9082547/400000000) (9082547/400000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4118932447/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8535662789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5670997517/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5214875683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (419850241/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (146088987/625000000) := imul_nn (419850241/2000000000) (146088987/625000000) hp10 hc10 (by norm_num)
  have hi10 : (-1552957849/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-664452149/5000000000) := imul_px (-1552957849/10000000000) (-664452149/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1739074501/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5359556169/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6754397283/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-4834367069/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1218081641728004124603/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4877599538620618455771/94208000000000000000) := imul_nn (1218081641728004124603/23552000000000000000) (4877599538620618455771/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (190491/131072) (197861/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1517/1024) (3685/131072) (by norm_num) hx11
  have hc11r : (611947391/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1172343381/10000000000) := cos_encl2 _ (1517/1024) (isub (611947391/10000000000) (1172343381/10000000000) (imul_nn (891969059/10000000000) (892321713/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-70005417/2500000000) (70005417/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9931085203/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (199703911/200000000) := sin_encl2 _ (1517/1024) (iadd (9931085203/10000000000) (199703911/200000000) (imul_nn (9956172221/10000000000) (2490027133/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-12543509/5000000000) (12543509/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (611947391/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1172343381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9931085203/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (199703911/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (14736249/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (304278831/10000000000) := imul_nn (14736249/1000000000) (304278831/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (14946847/62500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1295816429/5000000000) := imul_nn (14946847/62500000) (1295816429/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (906377873/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1132767/2000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4362901763/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2242734211/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (2524563275011014738417/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5054590859748633662481/94208000000000000000) := imul_nn (2524563275011014738417/47104000000000000000) (5054590859748633662481/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3491469/1048576) (3552627/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6879/2048) (30579/1048576) (by norm_num) hx12
  have hc12r : (-9827714593/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9697820989/10000000000) := cos_encl2 _ (6879/2048) (isub (-9827714593/10000000000) (-9697820989/10000000000) (imul_py (-976484391/1000000000) (-1220086459/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-62870683/10000000000) (62870683/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2440647477/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870198041/10000000000) := sin_encl2 _ (6879/2048) (iadd (-2440647477/10000000000) (-1870198041/10000000000) (imul_py (-17247049/80000000) (-2154964393/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-17797897/625000000) (17797897/625000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9827714593/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9697820989/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2440647477/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1870198041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-303615109/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2217737151/10000000000) := imul_px (-303615109/1250000000) (-2217737151/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-24128253/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-85536899/2000000000) := imul_px (-24128253/400000000) (-85536899/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (59829531/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3446097849/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-620763511/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1335209353/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (2605883384256312699441/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (521740709215340572431/9420800000000000000) := imul_nn (2605883384256312699441/47104000000000000000) (521740709215340572431/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5302045/1048576) (5364963/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (10417/2048) (31459/1048576) (by norm_num) hx13
  have hc13r : (3372843313/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933034217/10000000000) := cos_encl2 _ (10417/2048) (isub (3372843313/10000000000) (3933034217/10000000000) (imul_nn (1826058289/5000000000) (456720119/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-55854653/2000000000) (55854653/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9418218659/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1838958337/2000000000) := sin_encl2 _ (10417/2048) (iadd (-9418218659/10000000000) (-1838958337/2000000000) (imul_py (-9308599837/10000000000) (-9304410507/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-54809411/5000000000) (54809411/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (3372843313/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3933034217/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9418218659/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1838958337/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (367757921/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (929254989/10000000000) := imul_nn (367757921/5000000000) (929254989/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-556308831/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-125319247/625000000) := imul_px (-556308831/2500000000) (-125319247/625000000) hp13 hs13 (by norm_num)
  have hS13 : (966053231/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2187676419/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1797835853/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-2337763329/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (33514675569220436661/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (671018922268352282223/11776000000000000000) := imul_nn (33514675569220436661/588800000000000000) (671018922268352282223/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (48685/131072) (56787/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (103/256) (4051/131072) (by norm_num) hx14
  have hc14r : (2269009951/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1165310099/1250000000) := cos_encl2 _ (103/256) (isub (2269009951/2500000000) (1165310099/1250000000) (imul_nn (9197062937/10000000000) (9201457659/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-121023133/10000000000) (121023133/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (3629503379/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2100073279/5000000000) := sin_encl2 _ (103/256) (iadd (3629503379/10000000000) (2100073279/5000000000) (imul_nn (1956944931/5000000000) (156630403/400000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-284386483/10000000000) (284386483/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2269009951/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1165310099/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (3629503379/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2100073279/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (473502753/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2112685219/10000000000) := imul_nn (473502753/2500000000) (2112685219/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (757413973/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (475924153/5000000000) := imul_nn (757413973/10000000000) (475924153/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (1913058737/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6488038057/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-6433929439/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-232729897/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (2751267974260646183889/47104000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21517542777020478903/368000000000000000) := imul_nn (2751267974260646183889/47104000000000000000) (21517542777020478903/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (121851/65536) (126021/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (3873/2048) (2085/65536) (by norm_num) hx15
  have hc15r : (-1725318787/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1422558559/5000000000) := cos_encl2 _ (3873/2048) (isub (-1725318787/5000000000) (-1422558559/5000000000) (imul_py (-3148674093/10000000000) (-3147080599/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-301963481/10000000000) (301963481/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4693189761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9591530401/10000000000) := sin_encl2 _ (3873/2048) (iadd (4693189761/5000000000) (9591530401/10000000000) (imul_nn (9486553251/10000000000) (9268903/9765625) pt39.2 hd15.1 (by norm_num)) (imul_nx (-100173729/10000000000) (100173729/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-1725318787/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1422558559/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4693189761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9591530401/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-23507063/312500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-569896059/10000000000) := imul_px (-23507063/312500000) (-569896059/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (940077417/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2090917561/10000000000) := imul_nn (940077417/5000000000) (2090917561/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1536945729/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2959070999/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-910754921/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1632760791/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (1408418232828525839739/23552000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1409942463479509285773/23552000000000000000) := imul_nn (1408418232828525839739/23552000000000000000) (1409942463479509285773/23552000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (1704823/524288) (1738889/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (3363/1024) (17033/524288) (by norm_num) hx16
  have hc16r : (-1988936697/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9847126367/10000000000) := cos_encl2 _ (3363/1024) (isub (-1988936697/2000000000) (-9847126367/10000000000) (imul_py (-9898516803/10000000000) (-9893293049/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-23083341/5000000000) (23083341/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-108914087/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-549356011/5000000000) := sin_encl2 _ (3363/1024) (iadd (-108914087/625000000) (-549356011/5000000000) (imul_py (-177630459/1250000000) (-710146871/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-8039543/250000000) (8039543/250000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-1988936697/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9847126367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-108914087/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-549356011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-418122767/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1898291633/10000000000) := imul_px (-418122767/2000000000) (-1898291633/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-366342153/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-211805531/10000000000) := imul_px (-366342153/10000000000) (-211805531/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (983277623/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (803970073/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-2460058379/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-922283161/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-351736907/2000000000) (-199728267/5000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-53117002481/5000000000) (-19892193401/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (-418122767/125000000) (-1898291633/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-141442510857/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-8819563683/1250000000) := iadd (-141442510857/10000000000) (-8819563683/1250000000) (iadd (-107992689497/10000000000) (-5022980417/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10603873881/5000000000) (4339783227/500000000) hT hS16 (by norm_num)
  have f2 := imul_nx (187338767/2500000000) (1076275541/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (-366342153/625000000) (-211805531/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (2805510647/1250000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (1148847299/125000000) := isub (2805510647/1250000000) (1148847299/125000000) (isub (476379917/250000000) (2688947171/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (30847239/400000000) (914643553/10000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-7909973689/10000000000) (-4568311299/10000000000) hT hi16 (by norm_num)
  have hY := iadd (-3569396357/5000000000) (-1826833873/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9028008539/2000000000) (-40943157039/10000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (21511499/2500000000) (40068673/2500000000) hM hi16 (by norm_num)
  have hYI := isub (-45300317387/10000000000) (-8205840607/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1166160206901/2500000000) (-930850778173/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (26960528829/10000000000) (40484559433/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (27609785059/312500000) (19503925299/200000000) hw hr16 (by norm_num)
  have g2 := imul_px (-1483120067/10000000000) (-8922483/156250000) hwi hi16 (by norm_num)
  have hZ := iadd (882030001821/10000000000) (487312613019/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4231879003/5000000000) (-5117894629/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (24644917919/2500000000) (21360682047/1250000000) hw hi16 (by norm_num)
  have hZI := isub (-89674607191/5000000000) (-20739513261/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-5400870829/400000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-30955470027/5000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (42024576201/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (114017851123/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30955470027/5000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (30955470027/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (42024576201/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (9/16) (19/32) (2034117/94208) (1763489/8388608) (30955470027/5000000000) (42024576201/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (2034117/94208) ≤ t) (h4 : t ≤ (509079/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2034117/94208) ≤ t ∧ t ≤ (509079/23552) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (704971231738579940319/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (176433336766364405943/11776000000000000000) := imul_nn (704971231738579940319/47104000000000000000) (176433336766364405943/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (629119/262144) (633473/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1233/512) (2177/262144) (by norm_num) hx2
  have hc2r : (-7484687791/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7373251077/10000000000) := cos_encl2 _ (1233/512) (isub (-7484687791/10000000000) (-7373251077/10000000000) (imul_py (-1857274381/2500000000) (-58037823/78125000) pt45.1 hd2.1 (by norm_num)) (imul_px (-55590267/10000000000) (55590267/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6631989411/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1688902887/2500000000) := sin_encl2 _ (1233/512) (iadd (6631989411/10000000000) (1688902887/2500000000) (imul_nn (1338737013/2000000000) (3346957947/5000000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-30847827/5000000000) (30847827/5000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7484687791/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7373251077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6631989411/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1688902887/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-506809091/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4885650063/10000000000) := imul_px (-506809091/1000000000) (-4885650063/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2197238311/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2287206523/5000000000) := imul_nn (2197238311/5000000000) (2287206523/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (493190909/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5114349937/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2197238311/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2287206523/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1117352966393407055913/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (559280445303325341921/23552000000000000000) := imul_nn (1117352966393407055913/47104000000000000000) (559280445303325341921/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2554027/524288) (2567509/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10003/2048) (6741/524288) (by norm_num) hx3
  have hc3r : (316722173/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (73484461/400000000) := cos_encl2 _ (10003/2048) (isub (316722173/2000000000) (73484461/400000000) (imul_nn (342058101/2000000000) (342086377/2000000000) pt46.1 hd3.1 (by norm_num)) (imul_nx (-3166991/250000000) (3166991/250000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2468656773/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9829829161/10000000000) := sin_encl2 _ (10003/2048) (iadd (-2468656773/2500000000) (-9829829161/10000000000) (imul_py (-9852635321/10000000000) (-2462955233/2500000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-21991771/10000000000) (21991771/10000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (316722173/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (73484461/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2468656773/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9829829161/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (824817021/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (990273037/10000000000) := imul_nn (824817021/10000000000) (990273037/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1330699963/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2559912473/5000000000) := imul_px (-1330699963/2500000000) (-2559912473/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (5756726111/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3052311487/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-92832323/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-5454119/100000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1409942463478105745043/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35286667353250278081/1177600000000000000) := imul_nn (1409942463478105745043/47104000000000000000) (35286667353250278081/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5032819/1048576) (5066893/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9863/2048) (17037/1048576) (by norm_num) hx4
  have hc4r : (174339503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1195048993/10000000000) := cos_encl2 _ (9863/2048) (isub (174339503/2000000000) (1195048993/10000000000) (imul_nn (1033305049/10000000000) (1033441459/10000000000) pt47.1 hd4.1 (by norm_num)) (imul_nx (-80803767/5000000000) (80803767/5000000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9963247691/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964176307/5000000000) := sin_encl2 _ (9863/2048) (iadd (-9963247691/10000000000) (-4964176307/5000000000) (imul_py (-9946456593/10000000000) (-310785741/312500000) pt47.2 hd4.1 (by norm_num)) (imul_px (-8395549/5000000000) (8395549/5000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (174339503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1195048993/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9963247691/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4964176307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (382730033/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (547932561/10000000000) := imul_nn (382730033/10000000000) (547932561/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4568170721/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-174366849/400000000) := imul_px (-4568170721/10000000000) (-174366849/400000000) hp4 hs4 (by norm_num)
  have hS4 : (383716009/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1330511107/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5496493951/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-7847333/16000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (3273785018124816358539/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (81933104302449227421/2355200000000000000) := imul_nn (3273785018124816358539/94208000000000000000) (81933104302449227421/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (874165/262144) (884043/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (4939/262144) (by norm_num) hx5
  have hc5r : (-4907956103/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9734917509/10000000000) := cos_encl2 _ (1717/512) (isub (-4907956103/5000000000) (-9734917509/10000000000) (imul_py (-9776282443/10000000000) (-1221818409/1250000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-39629763/10000000000) (39629763/10000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2287595271/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-76753447/400000000) := sin_encl2 _ (1717/512) (iadd (-2287595271/10000000000) (-76753447/400000000) (imul_py (-525850597/2500000000) (-1051514529/5000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-184192883/10000000000) (184192883/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4907956103/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9734917509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2287595271/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-76753447/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-158788909/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3743851831/10000000000) := imul_px (-158788909/400000000) (-3743851831/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-11564283/125000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-29517819/400000000) := imul_px (-11564283/125000000) (-29517819/400000000) hp5 hs5 (by norm_num)
  have hS5 : (2169733419/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (363587963/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6421636591/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-28212643/50000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (3644648396265863687157/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (182429423767120418331/4710400000000000000) := imul_nn (3644648396265863687157/94208000000000000000) (182429423767120418331/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1036133/1048576) (1080475/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2067/2048) (22171/1048576) (by norm_num) hx6
  have hc6r : (257228159/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1100739517/2000000000) := cos_encl2 _ (2067/2048) (isub (257228159/500000000) (1100739517/2000000000) (imul_nn (5323535257/10000000000) (1331181377/2500000000) pt49.1 hd6.1 (by norm_num)) (imul_px (-178972077/10000000000) (178972077/10000000000) pt49.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8349995089/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4288529123/5000000000) := sin_encl2 _ (2067/2048) (iadd (8349995089/10000000000) (4288529123/5000000000) (imul_nn (528911289/625000000) (8464472711/10000000000) pt49.2 hd6.1 (by norm_num)) (imul_px (-22517107/2000000000) (22517107/2000000000) pt49.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (257228159/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1100739517/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8349995089/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4288529123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (887750761/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1004418439/5000000000) := imul_nn (887750761/5000000000) (1004418439/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1440883169/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (782651601/2500000000) := imul_nn (1440883169/5000000000) (782651601/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (3945234941/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2458770291/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3539870253/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-627980549/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (3958208914664046248343/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (247655498192845819029/5888000000000000000) := imul_nn (3958208914664046248343/94208000000000000000) (247655498192845819029/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4526197/1048576) (4574091/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (8887/2048) (23947/1048576) (by norm_num) hx7
  have hc7r : (-77141799/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-686159891/2000000000) := cos_encl2 _ (8887/2048) (isub (-77141799/200000000) (-686159891/2000000000) (imul_py (-3644419897/10000000000) (-910867377/2500000000) pt50.1 hd7.1 (by norm_num)) (imul_nx (-212670053/10000000000) (212670053/10000000000) pt50.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2348872719/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4613301271/5000000000) := sin_encl2 _ (8887/2048) (iadd (-2348872719/2500000000) (-4613301271/5000000000) (imul_py (-931226093/1000000000) (-1163729061/1250000000) pt50.2 hd7.1 (by norm_num)) (imul_nx (-41614973/5000000000) (41614973/5000000000) pt50.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-77141799/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-686159891/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2348872719/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4613301271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-645449611/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1080483627/10000000000) := imul_px (-645449611/5000000000) (-1080483627/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3144503243/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2905792983/10000000000) := imul_px (-3144503243/10000000000) (-2905792983/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2654335719/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (767411391/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-835546687/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5417715179/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (4229827390435261065417/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1058600020597282820433/23552000000000000000) := imul_nn (4229827390435261065417/94208000000000000000) (1058600020597282820433/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (961031/1048576) (1012217/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1927/2048) (25593/1048576) (by norm_num) hx8
  have hc8r : (5691474209/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3043850263/5000000000) := cos_encl2 _ (1927/2048) (isub (5691474209/10000000000) (3043850263/5000000000) (imul_nn (5888710099/10000000000) (1472616159/2500000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-19723589/1000000000) (19723589/1000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3967406907/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (205619063/250000000) := sin_encl2 _ (1927/2048) (iadd (3967406907/5000000000) (205619063/250000000) (imul_nn (8078584663/10000000000) (8080991671/10000000000) pt51.2 hd8.1 (by norm_num)) (imul_px (-143770849/10000000000) (143770849/10000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (5691474209/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (3043850263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3967406907/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (205619063/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (103489159/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (378003127/2000000000) := imul_nn (103489159/625000000) (378003127/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (1154241841/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (159593611/625000000) := imul_nn (1154241841/5000000000) (159593611/625000000) hp8 hs8 (by norm_num)
  have hS8 : (4310162263/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (572707259/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2187944907/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2864217403/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1117352966393878971057/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1118560890606199130769/23552000000000000000) := imul_nn (1117352966393878971057/23552000000000000000) (1118560890606199130769/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1813855/524288) (1840801/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (3569/1024) (13473/524288) (by norm_num) hx9
  have hc9r : (-9501553197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2331306833/2500000000) := cos_encl2 _ (3569/1024) (isub (-9501553197/10000000000) (-2331306833/2500000000) (imul_py (-9414944607/10000000000) (-4705917961/5000000000) pt52.1 hd9.1 (by norm_num)) (imul_nx (-8660859/1000000000) (8660859/1000000000) pt52.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3612227067/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563614623/5000000000) := sin_encl2 _ (3569/1024) (iadd (-3612227067/10000000000) (-1563614623/5000000000) (imul_py (-421285571/1250000000) (-673834349/2000000000) pt52.2 hd9.1 (by norm_num)) (imul_nx (-241942499/10000000000) (241942499/10000000000) pt52.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9501553197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2331306833/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3612227067/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1563614623/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1380395027/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1264875181/5000000000) := imul_px (-1380395027/5000000000) (-1264875181/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-262393957/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-212088913/2500000000) := imul_px (-262393957/2500000000) (-212088913/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1549372209/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (799330557/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2712732821/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-742514611/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (468372748160386593387/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25482559055581957437/512000000000000000) := imul_nn (468372748160386593387/9420800000000000000) (25482559055581957437/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3006333/524288) (3034755/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11799/2048) (14211/524288) (by norm_num) hx10
  have hc10r : (8530137083/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2200900649/2500000000) := cos_encl2 _ (11799/2048) (isub (8530137083/10000000000) (2200900649/2500000000) (imul_nn (8665277661/10000000000) (4334231009/5000000000) pt53.1 hd10.1 (by norm_num)) (imul_nx (-67570289/5000000000) (67570289/5000000000) pt53.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5220717873/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1187240821/2500000000) := sin_encl2 _ (11799/2048) (iadd (-5220717873/10000000000) (-1187240821/2500000000) (imul_py (-4985756337/10000000000) (-249196241/500000000) pt53.2 hd10.1 (by norm_num)) (imul_px (-1835637/78125000) (1835637/78125000) pt53.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8530137083/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2200900649/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5220717873/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1187240821/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2173730789/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2410796991/10000000000) := imul_nn (2173730789/10000000000) (2410796991/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1429652327/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-605088031/5000000000) := imul_px (-1429652327/10000000000) (-605088031/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1861551499/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5608119219/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6855117969/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-4922749117/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (2438799769308449027889/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1220718127581376008777/23552000000000000000) := imul_nn (2438799769308449027889/47104000000000000000) (1220718127581376008777/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1582225/1048576) (1641327/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (787/512) (29551/1048576) (by norm_num) hx11
  have hc11r : (55011649/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (123693243/2000000000) := cos_encl2 _ (787/512) (isub (55011649/10000000000) (123693243/2000000000) (imul_nn (42084007/1250000000) (21050363/625000000) pt54.1 hd11.1 (by norm_num)) (imul_px (-281660407/10000000000) (281660407/10000000000) pt54.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9980865729/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000763671/2000000000) := sin_encl2 _ (787/512) (iadd (9980865729/10000000000) (2000763671/2000000000) (imul_nn (9990357601/10000000000) (9994326483/10000000000) pt54.2 hd11.1 (by norm_num)) (imul_px (-296621/312500000) (296621/312500000) pt54.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (55011649/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (123693243/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9980865729/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000763671/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (1655913/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (8026069/500000000) := imul_nn (1655913/1250000000) (8026069/500000000) hp11 hc11 (by norm_num)
  have hi11 : (2403483123/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2596466361/10000000000) := imul_nn (2403483123/10000000000) (2596466361/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1868175151/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5768640599/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2225817423/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-581570689/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (5054590859744911228371/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1265013792367879859547/23552000000000000000) := imul_nn (5054590859744911228371/94208000000000000000) (1265013792367879859547/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3552505/1048576) (3613447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3499/1024) (30471/1048576) (by norm_num) hx12
  have hc12r : (-9702187959/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-381603259/400000000) := cos_encl2 _ (3499/1024) (isub (-9702187959/10000000000) (-381603259/400000000) (imul_py (-9623166287/10000000000) (-9619103147/10000000000) pt55.1 hd12.1 (by norm_num)) (imul_nx (-9877709/1250000000) (9877709/1250000000) pt55.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-187434869/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2438522669/10000000000) := sin_encl2 _ (3499/1024) (iadd (-187434869/625000000) (-2438522669/10000000000) (imul_py (-42489287/156250000) (-543633241/2000000000) pt55.2 hd12.1 (by norm_num)) (imul_nx (-17477721/625000000) (17477721/625000000) pt55.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9702187959/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-381603259/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-187434869/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2438522669/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2397896949/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1090832319/5000000000) := imul_px (-2397896949/10000000000) (-1090832319/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-46324551/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-557651283/10000000000) := imul_px (-46324551/625000000) (-557651283/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1338453353/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3586975961/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2596413831/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2883934039/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (5217407092149681256083/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (130576185394761640197/2355200000000000000) := imul_nn (5217407092149681256083/94208000000000000000) (130576185394761640197/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2682157/524288) (2713811/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (10539/2048) (15827/524288) (by norm_num) hx13
  have hc13r : (490701823/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4475407551/10000000000) := cos_encl2 _ (10539/2048) (isub (490701823/1250000000) (4475407551/10000000000) (imul_nn (1049888469/2500000000) (4201468259/10000000000) pt56.1 hd13.1 (by norm_num)) (imul_nx (-68484823/2500000000) (68484823/2500000000) pt56.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4600696833/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1788718867/2000000000) := sin_encl2 _ (10539/2048) (iadd (-4600696833/5000000000) (-1788718867/2000000000) (imul_py (-4537280697/5000000000) (-9070426607/10000000000) pt56.2 hd13.1 (by norm_num)) (imul_px (-7927017/625000000) (7927017/625000000) pt56.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (490701823/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (4475407551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4600696833/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1788718867/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (26751833/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (528700561/5000000000) := imul_nn (26751833/312500000) (528700561/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2174006249/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1950329353/10000000000) := imul_px (-2174006249/10000000000) (-1950329353/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (2194512009/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (4644377083/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-7366833911/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-151070731/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (67101892226788646943/1177600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (167936083287957630501/2944000000000000000) := imul_nn (67101892226788646943/1177600000000000000) (167936083287957630501/2944000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (453911/1048576) (518889/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (475/1024) (32489/1048576) (by norm_num) hx14
  have hc14r : (440018587/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9081914883/10000000000) := cos_encl2 _ (475/1024) (isub (440018587/500000000) (9081914883/10000000000) (imul_nn (8938996913/10000000000) (894328971/1000000000) pt57.1 hd14.1 (by norm_num)) (imul_px (-138625173/10000000000) (138625173/10000000000) pt57.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (4194854023/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2375599017/5000000000) := sin_encl2 _ (475/1024) (iadd (4194854023/10000000000) (2375599017/5000000000) (imul_nn (55899403/125000000) (4474099817/10000000000) pt57.2 hd14.1 (by norm_num)) (imul_px (-277098217/10000000000) (277098217/10000000000) pt57.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (440018587/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9081914883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (4194854023/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2375599017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1836483901/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2058167537/10000000000) := imul_nn (1836483901/10000000000) (2058167537/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (43769639/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1076729047/10000000000) := imul_nn (43769639/500000000) (1076729047/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (403099591/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (335127231/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-6491441131/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-751506869/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (5508490950913514062707/94208000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (5385201126278777661/92000000000000000) := imul_nn (5508490950913514062707/94208000000000000000) (5385201126278777661/92000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (504079/262144) (520689/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (4003/2048) (8305/262144) (by norm_num) hx15
  have hc15r : (-4038169881/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-862191237/2500000000) := cos_encl2 _ (4003/2048) (isub (-4038169881/10000000000) (-862191237/2500000000) (imul_py (-3744406971/10000000000) (-1871263929/5000000000) pt58.1 hd15.1 (by norm_num)) (imul_px (-29376291/1000000000) (29376291/1000000000) pt58.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (9149228491/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9391135423/10000000000) := sin_encl2 _ (4003/2048) (iadd (9149228491/10000000000) (9391135423/10000000000) (imul_nn (2316963819/2500000000) (4636254319/5000000000) pt58.2 hd15.1 (by norm_num)) (imul_nx (-23725357/2000000000) (23725357/2000000000) pt58.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-4038169881/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-862191237/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (9149228491/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9391135423/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-17606117/200000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-172702693/2500000000) := imul_px (-17606117/200000000) (-172702693/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (183265189/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2047232209/10000000000) := imul_nn (183265189/1000000000) (2047232209/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (157534503/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (751466731/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-4658789241/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-213787767/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-2630133559/10000000000) (-319991959/2500000000) hM hS15 (by norm_num)
  have e2 := imul_px (-100700227923/10000000000) (-36928441851/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-52818351/40000000) (-518108079/500000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-7283434327/625000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-48570571267/10000000000) := iadd (-7283434327/625000000) (-48570571267/10000000000) (iadd (-51665180741/5000000000) (-38208409687/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (68028959459/10000000000) (32486067591/2500000000) hT hS15 (by norm_num)
  have f2 := imul_nx (347405121/5000000000) (2038220293/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (549795567/200000000) (6141696627/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (35282256031/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (25439920443/2500000000) := isub (35282256031/10000000000) (25439920443/2500000000) (isub (32995369583/5000000000) (64624730061/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (70160469/2500000000) (38513381/1000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (39570188991/10000000000) (22125571623/5000000000) hT hi15 (by norm_num)
  have hY := iadd (39850830867/10000000000) (697441829/156250000) u1 u2 (by norm_num)
  have v1 := imul_px (-19027905139/10000000000) (-14915823869/10000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-223916023/2500000000) (-74451483/1000000000) hM hi15 (by norm_num)
  have hYI := isub (-18283390309/10000000000) (-14020159777/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-467472616129/1000000000) (-4664328327603/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1686856643/625000000) (2026416281/500000000) hT h2s (by norm_num)
  have g1 := imul_nx (64443365057/2000000000) (205759439347/5000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (4946273623/10000000000) (8297089359/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (81790774727/2500000000) (419815968053/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1783866107/5000000000) (-1864477983/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-191404999313/2000000000) (-213702253129/2500000000) hw hi15 (by norm_num)
  have hZI := isub (425620640151/5000000000) (477580259291/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-137035514989/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-33081837883/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (23510727071/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (116207824253/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (33081837883/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (33081837883/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (23510727071/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (9/16) (19/32) (509079/23552) (1828685/8388608) (33081837883/5000000000) (23510727071/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1015959/47104) ≤ t) (h4 : t ≤ (2034117/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1015959/47104) ≤ t ∧ t ≤ (2034117/94208) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp59 rp60 h1 h2
  have hx2r : (352104558206777652213/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (704971231740430986789/47104000000000000000) := imul_nn (352104558206777652213/23552000000000000000) (704971231740430986789/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2499071/1048576) (2516481/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2449/1024) (8705/1048576) (by norm_num) hx2
  have hc2r : (-3686768359/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-290404399/400000000) := cos_encl2 _ (2449/1024) (isub (-3686768359/5000000000) (-290404399/400000000) (imul_py (-914618677/1250000000) (-7316697277/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28293651/5000000000) (28293651/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (844418019/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (687706579/1000000000) := sin_encl2 _ (2449/1024) (iadd (844418019/1250000000) (687706579/1000000000) (imul_nn (6816087527/10000000000) (1363264483/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-485947/80000000) (485947/80000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3686768359/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-290404399/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (844418019/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (687706579/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4885841533/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4707597741/10000000000) := imul_px (-4885841533/10000000000) (-4707597741/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2190148839/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1139217683/2500000000) := imul_nn (2190148839/5000000000) (1139217683/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (5114158467/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5292402259/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2190148839/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1139217683/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp61 rp62 h1 h2
  have hx3r : (558072521091008746851/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2234705932790518238883/94208000000000000000) := imul_nn (558072521091008746851/23552000000000000000) (2234705932790518238883/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5080739/1048576) (5108061/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4975/1024) (13661/1048576) (by norm_num) hx3
  have hc3r : (165736691/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49493981/312500000) := cos_encl2 _ (4975/1024) (isub (165736691/1250000000) (49493981/312500000) (imul_nn (1454788723/10000000000) (1454912197/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-25779039/2000000000) (25779039/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2478137559/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2468450247/2500000000) := sin_encl2 _ (4975/1024) (iadd (-2478137559/2500000000) (-2468450247/2500000000) (imul_py (-9893595429/10000000000) (-1978551159/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-18954807/10000000000) (18954807/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (165736691/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (49493981/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2478137559/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2468450247/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (667279393/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (412459927/5000000000) := imul_nn (667279393/10000000000) (412459927/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5162912823/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4969165167/10000000000) := imul_px (-5162912823/10000000000) (-4969165167/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (289071893/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6117322113/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-156523029/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-82458887/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp63 rp64 h1 h2
  have hx4r : (704209116414027725361/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140994246347995882563/4710400000000000000) := imul_nn (704209116414027725361/23552000000000000000) (140994246347995882563/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2499511/524288) (2516553/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (9797/2048) (8521/524288) (by norm_num) hx4
  have hc4r : (34388371/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (17490649/200000000) := cos_encl2 _ (9797/2048) (isub (34388371/625000000) (17490649/200000000) (imul_nn (712326147/10000000000) (712420239/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-162112211/10000000000) (162112211/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2496542303/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9961694599/10000000000) := sin_encl2 _ (9797/2048) (iadd (-2496542303/2500000000) (-9961694599/10000000000) (imul_py (-9974590589/10000000000) (-4986636611/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-11578623/10000000000) (11578623/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (34388371/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (17490649/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2496542303/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9961694599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3614631/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (383975009/10000000000) := imul_nn (3614631/156250000) (383975009/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-175382373/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-261773451/625000000) := imul_px (-175382373/400000000) (-261773451/625000000) hp4 hs4 (by norm_num)
  have hS4 : (1503193561/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3250648561/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-516717447/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4600669651/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5r : (1635122932077687912153/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (327378501812852455383/9420800000000000000) := imul_nn (1635122932077687912153/47104000000000000000) (327378501812852455383/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (864317/262144) (874179/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6791/2048) (4931/262144) (by norm_num) hx5
  have hc5r : (-1976212613/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9814070273/10000000000) := cos_encl2 _ (6791/2048) (isub (-1976212613/2000000000) (-9814070273/10000000000) (imul_py (-9848437829/10000000000) (-9846695509/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-8156309/2500000000) (8156309/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1919688977/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1548878537/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1919688977/10000000000) (-1548878537/10000000000) (imul_py (-86721859/500000000) (-867065167/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-185251797/10000000000) (185251797/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1976212613/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9814070273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1919688977/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1548878537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3800059393/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-224322463/625000000) := imul_px (-3800059393/10000000000) (-224322463/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-369137009/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-566449171/10000000000) := imul_px (-369137009/5000000000) (-566449171/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2212714851/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1456068857/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-738181061/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2583559411/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (1820354158596516624039/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (728929679253914783313/18841600000000000000) := imul_nn (1820354158596516624039/47104000000000000000) (728929679253914783313/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (496139/524288) (518133/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1981/2048) (10997/524288) (by norm_num) hx6
  have hc6r : (2750711093/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2924033489/5000000000) := cos_encl2 _ (1981/2048) (isub (2750711093/5000000000) (2924033489/5000000000) (imul_nn (2837060177/5000000000) (567536881/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-21587271/1250000000) (21587271/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (811262707/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8352521257/10000000000) := sin_encl2 _ (1981/2048) (iadd (811262707/1000000000) (8352521257/10000000000) (imul_nn (2057917143/2500000000) (1646695951/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59520751/5000000000) (59520751/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2750711093/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2924033489/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (811262707/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8352521257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1795271921/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (252287231/1250000000) := imul_nn (1795271921/10000000000) (252287231/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (2647383003/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (360330083/1250000000) := imul_nn (2647383003/10000000000) (360330083/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1001996693/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2465217781/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-651613097/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1142239079/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp69 rp70 h1 h2
  have hx7r : (1976964929123137834461/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (989552228666939627967/23552000000000000000) := imul_nn (1976964929123137834461/47104000000000000000) (989552228666939627967/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2239285/524288) (2263243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4397/1024) (11979/524288) (by norm_num) hx7
  have hc7r : (-1068039347/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-770711959/2000000000) := cos_encl2 _ (4397/1024) (isub (-1068039347/2500000000) (-770711959/2000000000) (imul_py (-2031694451/5000000000) (-4062328281/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-104384243/5000000000) (104384243/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1846013057/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9041998629/10000000000) := sin_encl2 _ (4397/1024) (iadd (-1846013057/2000000000) (-9041998629/10000000000) (imul_py (-182744489/200000000) (-1141854933/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18568167/2000000000) (18568167/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1068039347/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-770711959/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1846013057/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9041998629/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1345459139/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1142024963/10000000000) := imul_px (-1345459139/10000000000) (-1142024963/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2906886279/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2679649131/10000000000) := imul_px (-2906886279/10000000000) (-2679649131/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2662527633/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3788410599/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1541237941/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4964127289/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp71 rp72 h1 h2
  have hx8r : (2112627349242554581059/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4229827390438975363059/94208000000000000000) := imul_nn (2112627349242554581059/47104000000000000000) (4229827390438975363059/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (909801/1048576) (961047/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1827/2048) (25623/1048576) (by norm_num) hx8
  have hc8r : (3042893197/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6468073187/10000000000) := cos_encl2 _ (1827/2048) (isub (3042893197/5000000000) (6468073187/10000000000) (imul_nn (6275992633/10000000000) (1569466737/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-190206239/10000000000) (190206239/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3814062173/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7937260163/10000000000) := sin_encl2 _ (1827/2048) (iadd (3814062173/5000000000) (7937260163/10000000000) (imul_nn (1945382571/2500000000) (311354169/400000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-76702969/5000000000) (76702969/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3042893197/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6468073187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3814062173/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7937260163/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (414787053/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (940882613/5000000000) := imul_nn (414787053/2500000000) (940882613/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2079630807/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (288649721/1250000000) := imul_nn (2079630807/10000000000) (288649721/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (864335169/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (226807033/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4085320957/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2654929521/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp73 rp74 h1 h2
  have hx9r : (558072521091244449339/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4469411865579232215987/94208000000000000000) := imul_nn (558072521091244449339/11776000000000000000) (4469411865579232215987/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (893483/262144) (906965/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (7033/2048) (6741/262144) (by norm_num) hx9
  have hc9r : (-9649436079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2374494837/2500000000) := cos_encl2 _ (7033/2048) (isub (-9649436079/10000000000) (-2374494837/2500000000) (imul_py (-9575290641/10000000000) (-4786062393/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-37072719/5000000000) (37072719/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3129595071/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2636186959/10000000000) := sin_encl2 _ (7033/2048) (iadd (-3129595071/10000000000) (-2636186959/10000000000) (imul_py (-720841919/2500000000) (-1441207177/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-49245479/2000000000) (49245479/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9649436079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2374494837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3129595071/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2636186959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1308852341/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1202816669/5000000000) := imul_px (-1308852341/5000000000) (-1202816669/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-212249597/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-133537861/2000000000) := imul_px (-212249597/2500000000) (-133537861/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1703971163/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3264542487/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-986863869/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1661309413/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp75 rp76 h1 h2
  have hx10r : (233933204849218704249/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (101820162643643136951/2048000000000000000) := imul_nn (233933204849218704249/4710400000000000000) (101820162643643136951/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (186137/32768) (187911/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (11689/2048) (887/32768) (by norm_num) hx10
  have hc10r : (4118932447/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8535662789/10000000000) := cos_encl2 _ (11689/2048) (isub (4118932447/5000000000) (8535662789/10000000000) (imul_nn (8385227239/10000000000) (2097075111/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-29472469/2000000000) (29472469/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5670997517/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5214875683/10000000000) := sin_encl2 _ (11689/2048) (iadd (-5670997517/10000000000) (-5214875683/10000000000) (imul_py (-2721966921/5000000000) (-2720969679/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-9082547/400000000) (9082547/400000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4118932447/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8535662789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5670997517/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5214875683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (976752101/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1087570723/5000000000) := imul_nn (976752101/5000000000) (1087570723/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1445139299/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1236641009/10000000000) := imul_px (-1445139299/10000000000) (-1236641009/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (731495073/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5439683933/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1594864661/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-911851967/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp77 rp78 h1 h2
  have hx11r : (1218081641728004124603/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4877599538620618455771/94208000000000000000) := imul_nn (1218081641728004124603/23552000000000000000) (4877599538620618455771/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (190491/131072) (197861/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1517/1024) (3685/131072) (by norm_num) hx11
  have hc11r : (611947391/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1172343381/10000000000) := cos_encl2 _ (1517/1024) (isub (611947391/10000000000) (1172343381/10000000000) (imul_nn (891969059/10000000000) (892321713/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-70005417/2500000000) (70005417/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9931085203/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (199703911/200000000) := sin_encl2 _ (1517/1024) (iadd (9931085203/10000000000) (199703911/200000000) (imul_nn (9956172221/10000000000) (2490027133/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-12543509/5000000000) (12543509/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (611947391/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1172343381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9931085203/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (199703911/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (68361781/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (70577821/2500000000) := imul_nn (68361781/5000000000) (70577821/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2218839993/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (60113219/250000000) := imul_nn (2218839993/10000000000) (60113219/250000000) hp11 hs11 (by norm_num)
  have hS11 : (3794198927/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5721995217/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4160618651/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-86189243/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12r : (2524563275011014738417/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5054590859748633662481/94208000000000000000) := imul_nn (2524563275011014738417/47104000000000000000) (5054590859748633662481/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3491469/1048576) (3552627/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6879/2048) (30579/1048576) (by norm_num) hx12
  have hc12r : (-9827714593/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9697820989/10000000000) := cos_encl2 _ (6879/2048) (isub (-9827714593/10000000000) (-9697820989/10000000000) (imul_py (-976484391/1000000000) (-1220086459/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-62870683/10000000000) (62870683/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2440647477/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870198041/10000000000) := sin_encl2 _ (6879/2048) (iadd (-2440647477/10000000000) (-1870198041/10000000000) (imul_py (-17247049/80000000) (-2154964393/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-17797897/625000000) (17797897/625000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9827714593/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9697820989/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2440647477/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1870198041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2247444679/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-256504843/1250000000) := imul_px (-2247444679/10000000000) (-256504843/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-558137921/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-197865007/5000000000) := imul_px (-558137921/10000000000) (-197865007/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (193344281/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3669956473/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1179689143/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2550461089/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp81 rp82 h1 h2
  have hx13r : (2605883384256312699441/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (521740709215340572431/9420800000000000000) := imul_nn (2605883384256312699441/47104000000000000000) (521740709215340572431/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5302045/1048576) (5364963/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (10417/2048) (31459/1048576) (by norm_num) hx13
  have hc13r : (3372843313/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933034217/10000000000) := cos_encl2 _ (10417/2048) (isub (3372843313/10000000000) (3933034217/10000000000) (imul_nn (1826058289/5000000000) (456720119/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-55854653/2000000000) (55854653/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9418218659/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1838958337/2000000000) := sin_encl2 _ (10417/2048) (iadd (-9418218659/10000000000) (-1838958337/2000000000) (imul_py (-9308599837/10000000000) (-9304410507/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-54809411/5000000000) (54809411/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (3372843313/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3933034217/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9418218659/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1838958337/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (678861569/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (857677829/10000000000) := imul_nn (678861569/10000000000) (857677829/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2053833473/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-231332667/1250000000) := imul_px (-2053833473/10000000000) (-231332667/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (2225615817/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2263817151/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1354518009/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-176044897/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp83 rp84 h1 h2
  have hx14r : (33514675569220436661/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (671018922268352282223/11776000000000000000) := imul_nn (33514675569220436661/588800000000000000) (671018922268352282223/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (48685/131072) (56787/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (103/256) (4051/131072) (by norm_num) hx14
  have hc14r : (2269009951/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1165310099/1250000000) := cos_encl2 _ (103/256) (isub (2269009951/2500000000) (1165310099/1250000000) (imul_nn (9197062937/10000000000) (9201457659/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-121023133/10000000000) (121023133/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (3629503379/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2100073279/5000000000) := sin_encl2 _ (103/256) (iadd (3629503379/10000000000) (2100073279/5000000000) (imul_nn (1956944931/5000000000) (156630403/400000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-284386483/10000000000) (284386483/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2269009951/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1165310099/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (3629503379/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2100073279/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (174407841/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (972720861/5000000000) := imul_nn (174407841/1000000000) (972720861/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (697456007/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (219124623/2500000000) := imul_nn (697456007/10000000000) (219124623/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (3969694227/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (809134503/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3037567019/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3524623933/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-525937427/2000000000) (-297727067/2000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-65586433339/5000000000) (-76020580127/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (1220854887/500000000) (6809046027/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-109385456073/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-25136515677/5000000000) := iadd (-109385456073/10000000000) (-25136515677/5000000000) (iadd (-133802553813/10000000000) (-38754607731/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (42810022261/5000000000) (17470642067/1250000000) hT hS14 (by norm_num)
  have f2 := imul_nx (660866987/5000000000) (2468023203/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (4882192049/5000000000) (1533872361/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (70881042431/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (4021219327/312500000) := isub (70881042431/10000000000) (4021219327/312500000) (isub (83152021319/10000000000) (69221701281/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-7903357/100000000) (-654029403/10000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (15043026227/10000000000) (18925149489/10000000000) hT hi14 (by norm_num)
  have hY := iadd (14252690527/10000000000) (9135560043/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (37617021003/10000000000) (42005520543/10000000000) hT hr14 (by norm_num)
  have v2 := imul_py (-356077513/10000000000) (-130773001/5000000000) hM hi14 (by norm_num)
  have hYI := isub (7575713401/2000000000) (5295199757/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2332291116927/5000000000) (-930839059423/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10110198311/2500000000) (53979412577/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-3544794099/39062500) (-405864076681/5000000000) hw hr14 (by norm_num)
  have g2 := imul_nn (2820567417/10000000000) (4731287373/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-904646721927/10000000000) (-806996865989/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3526595719/5000000000) (1312672517/1250000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-408849929379/10000000000) (-81152411693/2500000000) hw hi14 (by norm_num)
  have hZI := isub (33166283821/1000000000) (83870261903/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-123905818033/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-6220292939/1000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (51674426963/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (11223587371/1000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6220292939/1000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (6220292939/1000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (51674426963/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (19/32) (5/8) (2034117/94208) (3501117/16777216) (6220292939/1000000000) (51674426963/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (2034117/94208) ≤ t) (h4 : t ≤ (509079/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2034117/94208) ≤ t ∧ t ≤ (509079/23552) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp59 rp60 h1 h2
  have hx2r : (704971231738579940319/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (176433336766364405943/11776000000000000000) := imul_nn (704971231738579940319/47104000000000000000) (176433336766364405943/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (629119/262144) (633473/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1233/512) (2177/262144) (by norm_num) hx2
  have hc2r : (-7484687791/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7373251077/10000000000) := cos_encl2 _ (1233/512) (isub (-7484687791/10000000000) (-7373251077/10000000000) (imul_py (-1857274381/2500000000) (-58037823/78125000) pt45.1 hd2.1 (by norm_num)) (imul_px (-55590267/10000000000) (55590267/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6631989411/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1688902887/2500000000) := sin_encl2 _ (1233/512) (iadd (6631989411/10000000000) (1688902887/2500000000) (imul_nn (1338737013/2000000000) (3346957947/5000000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-30847827/5000000000) (30847827/5000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7484687791/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7373251077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6631989411/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1688902887/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-991898457/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4780960651/10000000000) := imul_px (-991898457/2000000000) (-4780960651/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1075078011/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4476392909/10000000000) := imul_nn (1075078011/2500000000) (4476392909/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1008101543/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5219039349/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1075078011/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4476392909/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp61 rp62 h1 h2
  have hx3r : (1117352966393407055913/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (559280445303325341921/23552000000000000000) := imul_nn (1117352966393407055913/47104000000000000000) (559280445303325341921/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2554027/524288) (2567509/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10003/2048) (6741/524288) (by norm_num) hx3
  have hc3r : (316722173/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (73484461/400000000) := cos_encl2 _ (10003/2048) (isub (316722173/2000000000) (73484461/400000000) (imul_nn (342058101/2000000000) (342086377/2000000000) pt46.1 hd3.1 (by norm_num)) (imul_nx (-3166991/250000000) (3166991/250000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2468656773/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9829829161/10000000000) := sin_encl2 _ (10003/2048) (iadd (-2468656773/2500000000) (-9829829161/10000000000) (imul_py (-9852635321/10000000000) (-2462955233/2500000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-21991771/10000000000) (21991771/10000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (316722173/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (73484461/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2468656773/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9829829161/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (398490103/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (239213079/2500000000) := imul_nn (398490103/5000000000) (239213079/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-5143160703/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2473517783/5000000000) := imul_px (-5143160703/10000000000) (-2473517783/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (5837487921/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1235178333/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-842848659/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-470642657/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp63 rp64 h1 h2
  have hx4r : (1409942463478105745043/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35286667353250278081/1177600000000000000) := imul_nn (1409942463478105745043/47104000000000000000) (35286667353250278081/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5032819/1048576) (5066893/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9863/2048) (17037/1048576) (by norm_num) hx4
  have hc4r : (174339503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1195048993/10000000000) := cos_encl2 _ (9863/2048) (isub (174339503/2000000000) (1195048993/10000000000) (imul_nn (1033305049/10000000000) (1033441459/10000000000) pt47.1 hd4.1 (by norm_num)) (imul_nx (-80803767/5000000000) (80803767/5000000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9963247691/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964176307/5000000000) := sin_encl2 _ (9863/2048) (iadd (-9963247691/10000000000) (-4964176307/5000000000) (imul_py (-9946456593/10000000000) (-310785741/312500000) pt47.2 hd4.1 (by norm_num)) (imul_px (-8395549/5000000000) (8395549/5000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (174339503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1195048993/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9963247691/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4964176307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (366503533/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (20988081/400000000) := imul_nn (366503533/10000000000) (20988081/400000000) hp4 hc4 (by norm_num)
  have hi4 : (-4374495329/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4174356643/10000000000) := imul_px (-4374495329/10000000000) (-4174356643/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3101995727/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (670059369/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1304335997/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-46449993/100000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5r : (3273785018124816358539/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (81933104302449227421/2355200000000000000) := imul_nn (3273785018124816358539/94208000000000000000) (81933104302449227421/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (874165/262144) (884043/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (4939/262144) (by norm_num) hx5
  have hc5r : (-4907956103/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9734917509/10000000000) := cos_encl2 _ (1717/512) (isub (-4907956103/5000000000) (-9734917509/10000000000) (imul_py (-9776282443/10000000000) (-1221818409/1250000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-39629763/10000000000) (39629763/10000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2287595271/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-76753447/400000000) := sin_encl2 _ (1717/512) (iadd (-2287595271/10000000000) (-76753447/400000000) (imul_py (-525850597/2500000000) (-1051514529/5000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-184192883/10000000000) (184192883/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4907956103/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9734917509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2287595271/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-76753447/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-151000147/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-890053/2500000) := imul_px (-151000147/400000000) (-890053/2500000) hp5 hc5 (by norm_num)
  have hi5 : (-879763427/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-701748481/10000000000) := imul_px (-879763427/10000000000) (-701748481/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2428987779/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (314038169/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1219421483/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5346747781/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (3644648396265863687157/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (182429423767120418331/4710400000000000000) := imul_nn (3644648396265863687157/94208000000000000000) (182429423767120418331/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1036133/1048576) (1080475/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2067/2048) (22171/1048576) (by norm_num) hx6
  have hc6r : (257228159/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1100739517/2000000000) := cos_encl2 _ (2067/2048) (isub (257228159/500000000) (1100739517/2000000000) (imul_nn (5323535257/10000000000) (1331181377/2500000000) pt49.1 hd6.1 (by norm_num)) (imul_px (-178972077/10000000000) (178972077/10000000000) pt49.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8349995089/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4288529123/5000000000) := sin_encl2 _ (2067/2048) (iadd (8349995089/10000000000) (4288529123/5000000000) (imul_nn (528911289/625000000) (8464472711/10000000000) pt49.2 hd6.1 (by norm_num)) (imul_px (-22517107/2000000000) (22517107/2000000000) pt49.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (257228159/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1100739517/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8349995089/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4288529123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1678818587/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1899448319/10000000000) := imul_nn (1678818587/10000000000) (1899448319/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2724842999/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2960133367/10000000000) := imul_nn (2724842999/10000000000) (2960133367/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2053903183/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5039830009/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-105383263/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1193307207/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp69 rp70 h1 h2
  have hx7r : (3958208914664046248343/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (247655498192845819029/5888000000000000000) := imul_nn (3958208914664046248343/94208000000000000000) (247655498192845819029/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4526197/1048576) (4574091/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (8887/2048) (23947/1048576) (by norm_num) hx7
  have hc7r : (-77141799/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-686159891/2000000000) := cos_encl2 _ (8887/2048) (isub (-77141799/200000000) (-686159891/2000000000) (imul_py (-3644419897/10000000000) (-910867377/2500000000) pt50.1 hd7.1 (by norm_num)) (imul_nx (-212670053/10000000000) (212670053/10000000000) pt50.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2348872719/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4613301271/5000000000) := sin_encl2 _ (8887/2048) (iadd (-2348872719/2500000000) (-4613301271/5000000000) (imul_py (-931226093/1000000000) (-1163729061/1250000000) pt50.2 hd7.1 (by norm_num)) (imul_nx (-41614973/5000000000) (41614973/5000000000) pt50.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-77141799/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-686159891/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2348872719/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4613301271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1214739171/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-508368733/5000000000) := imul_px (-1214739171/10000000000) (-508368733/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-739746217/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2734357579/10000000000) := imul_px (-739746217/2500000000) (-2734357579/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (578613439/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4023092543/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1582812321/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5120971993/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp71 rp72 h1 h2
  have hx8r : (4229827390435261065417/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1058600020597282820433/23552000000000000000) := imul_nn (4229827390435261065417/94208000000000000000) (1058600020597282820433/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (961031/1048576) (1012217/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1927/2048) (25593/1048576) (by norm_num) hx8
  have hc8r : (5691474209/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3043850263/5000000000) := cos_encl2 _ (1927/2048) (isub (5691474209/10000000000) (3043850263/5000000000) (imul_nn (5888710099/10000000000) (1472616159/2500000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-19723589/1000000000) (19723589/1000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3967406907/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (205619063/250000000) := sin_encl2 _ (1927/2048) (iadd (3967406907/5000000000) (205619063/250000000) (imul_nn (8078584663/10000000000) (8080991671/10000000000) pt51.2 hd8.1 (by norm_num)) (imul_px (-143770849/10000000000) (143770849/10000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (5691474209/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (3043850263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3967406907/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (205619063/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1551648159/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1771102897/10000000000) := imul_nn (1551648159/10000000000) (1771102897/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1081621281/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (478568243/2000000000) := imul_nn (1081621281/5000000000) (478568243/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (2222357677/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (72427443/125000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2084003361/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1364065389/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp73 rp74 h1 h2
  have hx9r : (1117352966393878971057/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1118560890606199130769/23552000000000000000) := imul_nn (1117352966393878971057/23552000000000000000) (1118560890606199130769/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1813855/524288) (1840801/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (3569/1024) (13473/524288) (by norm_num) hx9
  have hc9r : (-9501553197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2331306833/2500000000) := cos_encl2 _ (3569/1024) (isub (-9501553197/10000000000) (-2331306833/2500000000) (imul_py (-9414944607/10000000000) (-4705917961/5000000000) pt52.1 hd9.1 (by norm_num)) (imul_nx (-8660859/1000000000) (8660859/1000000000) pt52.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3612227067/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563614623/5000000000) := sin_encl2 _ (3569/1024) (iadd (-3612227067/10000000000) (-1563614623/5000000000) (imul_py (-421285571/1250000000) (-673834349/2000000000) pt52.2 hd9.1 (by norm_num)) (imul_nx (-241942499/10000000000) (241942499/10000000000) pt52.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9501553197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2331306833/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3612227067/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1563614623/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2577586927/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2361878977/10000000000) := imul_px (-2577586927/10000000000) (-2361878977/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-979927079/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-792059727/10000000000) := imul_px (-979927079/10000000000) (-792059727/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1867128427/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3432316463/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5147933801/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-704038101/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp75 rp76 h1 h2
  have hx10r : (468372748160386593387/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25482559055581957437/512000000000000000) := imul_nn (468372748160386593387/9420800000000000000) (25482559055581957437/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3006333/524288) (3034755/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11799/2048) (14211/524288) (by norm_num) hx10
  have hc10r : (8530137083/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2200900649/2500000000) := cos_encl2 _ (11799/2048) (isub (8530137083/10000000000) (2200900649/2500000000) (imul_nn (8665277661/10000000000) (4334231009/5000000000) pt53.1 hd10.1 (by norm_num)) (imul_nx (-67570289/5000000000) (67570289/5000000000) pt53.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5220717873/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1187240821/2500000000) := sin_encl2 _ (11799/2048) (iadd (-5220717873/10000000000) (-1187240821/2500000000) (imul_py (-4985756337/10000000000) (-249196241/500000000) pt53.2 hd10.1 (by norm_num)) (imul_px (-1835637/78125000) (1835637/78125000) pt53.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8530137083/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2200900649/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5220717873/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1187240821/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (202281281/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (4486841/20000000) := imul_nn (202281281/1000000000) (4486841/20000000) hp10 hc10 (by norm_num)
  have hi10 : (-1330394617/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-140769481/1250000000) := imul_px (-1330394617/10000000000) (-140769481/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (3889941237/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5675736963/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3239164209/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-4646346353/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp77 rp78 h1 h2
  have hx11r : (2438799769308449027889/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1220718127581376008777/23552000000000000000) := imul_nn (2438799769308449027889/47104000000000000000) (1220718127581376008777/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1582225/1048576) (1641327/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (787/512) (29551/1048576) (by norm_num) hx11
  have hc11r : (55011649/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (123693243/2000000000) := cos_encl2 _ (787/512) (isub (55011649/10000000000) (123693243/2000000000) (imul_nn (42084007/1250000000) (21050363/625000000) pt54.1 hd11.1 (by norm_num)) (imul_px (-281660407/10000000000) (281660407/10000000000) pt54.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9980865729/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000763671/2000000000) := sin_encl2 _ (787/512) (iadd (9980865729/10000000000) (2000763671/2000000000) (imul_nn (9990357601/10000000000) (9994326483/10000000000) pt54.2 hd11.1 (by norm_num)) (imul_px (-296621/312500000) (296621/312500000) pt54.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (55011649/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (123693243/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9980865729/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000763671/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (12290907/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (148932467/10000000000) := imul_nn (12290907/10000000000) (148932467/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (69686317/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1204506653/5000000000) := imul_nn (69686317/312500000) (1204506653/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (243889509/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (582466943/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2124183137/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2237333047/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12r : (5054590859744911228371/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1265013792367879859547/23552000000000000000) := imul_nn (5054590859744911228371/94208000000000000000) (1265013792367879859547/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3552505/1048576) (3613447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3499/1024) (30471/1048576) (by norm_num) hx12
  have hc12r : (-9702187959/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-381603259/400000000) := cos_encl2 _ (3499/1024) (isub (-9702187959/10000000000) (-381603259/400000000) (imul_py (-9623166287/10000000000) (-9619103147/10000000000) pt55.1 hd12.1 (by norm_num)) (imul_nx (-9877709/1250000000) (9877709/1250000000) pt55.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-187434869/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2438522669/10000000000) := sin_encl2 _ (3499/1024) (iadd (-187434869/625000000) (-2438522669/10000000000) (imul_py (-42489287/156250000) (-543633241/2000000000) pt55.2 hd12.1 (by norm_num)) (imul_nx (-17477721/625000000) (17477721/625000000) pt55.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9702187959/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-381603259/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-187434869/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2438522669/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-22187387/100000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2018661391/10000000000) := imul_px (-22187387/100000000) (-2018661391/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-685814787/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-515986323/10000000000) := imul_px (-685814787/10000000000) (-515986323/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (420873361/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3806008039/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-4934181061/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-275331937/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp81 rp82 h1 h2
  have hx13r : (5217407092149681256083/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (130576185394761640197/2355200000000000000) := imul_nn (5217407092149681256083/94208000000000000000) (130576185394761640197/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2682157/524288) (2713811/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (10539/2048) (15827/524288) (by norm_num) hx13
  have hc13r : (490701823/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4475407551/10000000000) := cos_encl2 _ (10539/2048) (isub (490701823/1250000000) (4475407551/10000000000) (imul_nn (1049888469/2500000000) (4201468259/10000000000) pt56.1 hd13.1 (by norm_num)) (imul_nx (-68484823/2500000000) (68484823/2500000000) pt56.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4600696833/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1788718867/2000000000) := sin_encl2 _ (10539/2048) (iadd (-4600696833/5000000000) (-1788718867/2000000000) (imul_py (-4537280697/5000000000) (-9070426607/10000000000) pt56.2 hd13.1 (by norm_num)) (imul_px (-7927017/625000000) (7927017/625000000) pt56.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (490701823/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (4475407551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4600696833/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1788718867/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (395059691/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (975953327/10000000000) := imul_nn (395059691/5000000000) (975953327/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2006550389/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-360020429/2000000000) := imul_px (-2006550389/10000000000) (-360020429/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (1236806413/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2390980683/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-138814629/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-910684303/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp83 rp84 h1 h2
  have hx14r : (67101892226788646943/1177600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (167936083287957630501/2944000000000000000) := imul_nn (67101892226788646943/1177600000000000000) (167936083287957630501/2944000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (453911/1048576) (518889/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (475/1024) (32489/1048576) (by norm_num) hx14
  have hc14r : (440018587/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9081914883/10000000000) := cos_encl2 _ (475/1024) (isub (440018587/500000000) (9081914883/10000000000) (imul_nn (8938996913/10000000000) (894328971/1000000000) pt57.1 hd14.1 (by norm_num)) (imul_px (-138625173/10000000000) (138625173/10000000000) pt57.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (4194854023/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2375599017/5000000000) := sin_encl2 _ (475/1024) (iadd (4194854023/10000000000) (2375599017/5000000000) (imul_nn (55899403/125000000) (4474099817/10000000000) pt57.2 hd14.1 (by norm_num)) (imul_px (-277098217/10000000000) (277098217/10000000000) pt57.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (440018587/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9081914883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (4194854023/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2375599017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1691105227/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (947619873/5000000000) := imul_nn (1691105227/10000000000) (947619873/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (201523861/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (247873369/2500000000) := imul_nn (201523861/2500000000) (247873369/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (4164718053/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (834650139/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3067318003/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3561928039/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-339076619/1250000000) (-1561769269/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-6630040683/500000000) (-76908313273/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (11837736589/5000000000) (6633339111/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-55818976717/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-25968363049/5000000000) := iadd (-55818976717/5000000000) (-25968363049/5000000000) (iadd (-33828356653/2500000000) (-39235041271/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (44961806809/5000000000) (144328416479/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (667861507/5000000000) (1246097939/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (1410667027/1250000000) (1735113583/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (18387627269/2500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (131707357249/10000000000) := isub (18387627269/2500000000) (131707357249/10000000000) (isub (4371570887/500000000) (28598538693/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-769941147/10000000000) (-31708223/500000000) hM hr14 (by norm_num)
  have u2 := imul_nn (17405023419/10000000000) (21431237571/10000000000) hT hi14 (by norm_num)
  have hY := iadd (519846321/312500000) (20797073111/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (36513946703/10000000000) (5120726237/1250000000) hT hr14 (by norm_num)
  have v2 := imul_py (-16111769/400000000) (-302285791/10000000000) hM hi14 (by norm_num)
  have hYI := isub (18408116247/5000000000) (41368604121/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-233733378377/500000000) (-4664269733853/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5060569929/1250000000) (27018883747/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-442980788667/5000000000) (-157755418541/2000000000) hw hr14 (by norm_num)
  have g2 := imul_nn (3263441891/10000000000) (5357809393/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-882698135443/10000000000) (-48963705207/625000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3423182503/5000000000) (5120726237/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-463490239569/10000000000) (-93996164551/2500000000) hw hi14 (by norm_num)
  have hZI := isub (38283102321/1000000000) (473731692043/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-127290645559/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-64917477253/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11028992621/2000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (116119072503/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (64917477253/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (64917477253/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (11028992621/2000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (19/32) (5/8) (509079/23552) (3501117/16777216) (64917477253/10000000000) (11028992621/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (509079/23552) ≤ t) (h4 : t ≤ (2038515/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (509079/23552) ≤ t ∧ t ≤ (2038515/94208) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp86 rp87 h1 h2
  have hx2r : (176433336765901144053/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (141299092478096852151/9420800000000000000) := imul_nn (176433336765901144053/11776000000000000000) (141299092478096852151/9420800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2533441/1048576) (2550719/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4965/2048) (8639/1048576) (by norm_num) hx2
  have hc2r : (-1518029163/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7481577201/10000000000) := cos_encl2 _ (4965/2048) (isub (-1518029163/2000000000) (-7481577201/10000000000) (imul_py (-753598939/1000000000) (-3767866813/5000000000) pt85.1 hd2.1 (by norm_num)) (imul_px (-2166257/400000000) (2166257/400000000) pt85.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1627758603/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6635432411/10000000000) := sin_encl2 _ (4965/2048) (iadd (1627758603/2500000000) (6635432411/10000000000) (imul_nn (1314624373/2000000000) (3286672479/5000000000) pt85.2 hd2.1 (by norm_num)) (imul_nx (-62087453/10000000000) (62087453/10000000000) pt85.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1518029163/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7481577201/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1627758603/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6635432411/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2683522421/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-647114149/1250000000) := imul_px (-2683522421/5000000000) (-647114149/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4505341459/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4691960361/10000000000) := imul_nn (4505341459/10000000000) (4691960361/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2316477579/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (602885851/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4505341459/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4691960361/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp89 rp90 h1 h2
  have hx3r : (279640222651199154531/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (447907525927216899297/18841600000000000000) := imul_nn (279640222651199154531/11776000000000000000) (447907525927216899297/18841600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (320905/65536) (322615/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (10055/2048) (855/65536) (by norm_num) hx3
  have hc3r : (73276773/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2087950393/10000000000) := cos_encl2 _ (10055/2048) (isub (73276773/400000000) (2087950393/10000000000) (imul_nn (1959851457/10000000000) (1960018261/10000000000) pt88.1 hd3.1 (by norm_num)) (imul_nx (-31983033/2500000000) (31983033/2500000000) pt88.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9831606223/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9779629869/10000000000) := sin_encl2 _ (10055/2048) (iadd (-9831606223/10000000000) (-9779629869/10000000000) (imul_py (-4903017653/5000000000) (-4902600393/5000000000) pt88.2 hd3.1 (by norm_num)) (imul_px (-25570917/10000000000) (25570917/10000000000) pt88.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (73276773/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2087950393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9831606223/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9779629869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (204392787/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (602739537/5000000000) := imul_nn (204392787/2000000000) (602739537/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1419070539/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5455714613/10000000000) := imul_px (-1419070539/2500000000) (-5455714613/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (5654919093/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3014282941/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1170940697/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-190938563/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp92 rp93 h1 h2
  have hx4r : (352866673532039009841/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (28259818495601268417/942080000000000000) := imul_nn (352866673532039009841/11776000000000000000) (28259818495601268417/942080000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5066473/1048576) (5100823/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9929/2048) (17175/1048576) (by norm_num) hx4
  have hc4r : (148865173/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1515676047/10000000000) := cos_encl2 _ (9929/2048) (isub (148865173/1250000000) (1515676047/10000000000) (imul_nn (676603971/5000000000) (1353389489/10000000000) pt91.1 hd4.1 (by norm_num)) (imul_nx (-81143279/5000000000) (81143279/5000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1986032247/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9884496861/10000000000) := sin_encl2 _ (9929/2048) (iadd (-1986032247/2000000000) (-9884496861/10000000000) (imul_py (-4953996793/5000000000) (-990666451/1000000000) pt91.2 hd4.1 (by norm_num)) (imul_px (-22167649/10000000000) (22167649/10000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (148865173/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1515676047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1986032247/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9884496861/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (570214931/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (151567641/2000000000) := imul_nn (570214931/10000000000) (151567641/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2482540901/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4732711813/10000000000) := imul_px (-2482540901/5000000000) (-4732711813/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (778141753/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6786404087/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-6136022499/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1099293213/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp95 rp96 h1 h2
  have hx5r : (819331043023564223193/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (65617266521348272797/1884160000000000000) := imul_nn (819331043023564223193/23552000000000000000) (65617266521348272797/1884160000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (884013/262144) (893907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6945/2048) (4947/262144) (by norm_num) hx5
  have hc5r : (-1947381959/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9641982897/10000000000) := cos_encl2 _ (6945/2048) (isub (-1947381959/2000000000) (-9641982897/10000000000) (imul_py (-969030909/1000000000) (-4844291801/5000000000) pt94.1 hd5.1 (by norm_num)) (imul_nx (-9320141/2000000000) (9320141/2000000000) pt94.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2652263413/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2286086099/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2652263413/10000000000) (-2286086099/10000000000) (imul_py (-2469394611/10000000000) (-2468954901/10000000000) pt94.2 hd5.1 (by norm_num)) (imul_nx (-91434401/5000000000) (91434401/5000000000) pt94.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1947381959/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9641982897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2652263413/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2286086099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4252422/9765625) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2050257329/5000000000) := imul_px (-4252422/9765625) (-2050257329/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-593064359/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-486110049/5000000000) := imul_px (-593064359/5000000000) (-486110049/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (233831737/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2685889429/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7322151217/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6468686163/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp98 rp99 h1 h2
  have hx6r : (912147118834673531559/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (146101142176609712667/3768320000000000000) := imul_nn (912147118834673531559/23552000000000000000) (146101142176609712667/3768320000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (67487/65536) (70241/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (269/256) (1377/65536) (by norm_num) hx6
  have hc6r : (598187051/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (643908899/1250000000) := cos_encl2 _ (269/256) (isub (598187051/1250000000) (643908899/1250000000) (imul_nn (2483917691/5000000000) (2484466109/5000000000) pt97.1 hd6.1 (by norm_num)) (imul_px (-91169487/5000000000) (91169487/5000000000) pt97.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (85717973/100000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (878252087/1000000000) := sin_encl2 _ (269/256) (iadd (85717973/100000000) (878252087/1000000000) (imul_nn (8676201287/10000000000) (8678116883/10000000000) pt97.2 hd6.1 (by norm_num)) (imul_px (-104403987/10000000000) (104403987/10000000000) pt97.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (598187051/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (643908899/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (85717973/100000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (878252087/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (923642683/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2102998349/10000000000) := imul_nn (923642683/5000000000) (2102998349/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (132354551/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3585450309/10000000000) := imul_nn (132354551/400000000) (3585450309/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1858969631/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2394443889/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2006643721/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1441617927/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp101 rp102 h1 h2
  have hx7r : (990621992770454206941/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (198338351375165384853/4710400000000000000) := imul_nn (990621992770454206941/23552000000000000000) (198338351375165384853/4710400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4573825/1048576) (4621695/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2245/512) (23935/1048576) (by norm_num) hx7
  have hc7r : (-3434057741/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-750244527/2500000000) := cos_encl2 _ (2245/512) (isub (-3434057741/10000000000) (-750244527/2500000000) (imul_py (-321793709/1000000000) (-3217098759/10000000000) pt100.1 hd7.1 (by norm_num)) (imul_nx (-216120651/10000000000) (216120651/10000000000) pt100.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-238538783/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4696089097/5000000000) := sin_encl2 _ (2245/512) (iadd (-238538783/250000000) (-4696089097/5000000000) (imul_py (-9468098061/10000000000) (-9465631453/10000000000) pt100.2 hd7.1 (by norm_num)) (imul_nx (-73453259/10000000000) (73453259/10000000000) pt100.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3434057741/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-750244527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-238538783/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4696089097/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-259590463/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-533671839/5000000000) := imul_px (-259590463/2000000000) (-533671839/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-180318439/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-83511789/250000000) := imul_px (-180318439/500000000) (-83511789/250000000) hp7 hs7 (by norm_num)
  have hS7 : (2419986947/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (37215441/100000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3809828111/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3111853707/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp104 rp105 h1 h2
  have hx8r : (1058600020596353242179/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (847794554867857440081/18841600000000000000) := imul_nn (1058600020596353242179/23552000000000000000) (847794554867857440081/18841600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1011785/1048576) (1062839/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1013/1024) (25527/1048576) (by norm_num) hx8
  have hc8r : (264402377/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (284826433/500000000) := cos_encl2 _ (1013/1024) (isub (264402377/500000000) (284826433/500000000) (imul_nn (219658969/400000000) (219724079/400000000) pt103.1 hd8.1 (by norm_num)) (imul_px (-40685337/2000000000) (40685337/2000000000) pt103.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4109991253/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2122477923/2500000000) := sin_encl2 _ (1013/1024) (iadd (4109991253/5000000000) (2122477923/2500000000) (imul_nn (8353709021/10000000000) (8356185177/10000000000) pt103.2 hd8.1 (by norm_num)) (imul_px (-26745303/2000000000) (26745303/2000000000) pt103.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (264402377/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (284826433/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4109991253/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2122477923/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (35039557/200000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2014027837/10000000000) := imul_nn (35039557/200000000) (2014027837/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (170209647/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3001638279/10000000000) := imul_nn (170209647/625000000) (3001638279/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4171964797/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5735571937/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-489630187/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-644413827/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp107 rp108 h1 h2
  have hx9r : (279640222651317260859/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (895815051854072166033/18841600000000000000) := imul_nn (279640222651317260859/5888000000000000000) (895815051854072166033/18841600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3681489/1048576) (3735343/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7243/2048) (26927/1048576) (by norm_num) hx9
  have hc9r : (-93286801/100000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-365119561/400000000) := cos_encl2 _ (7243/2048) (isub (-93286801/100000000) (-365119561/400000000) (imul_py (-46149281/50000000) (-369072517/400000000) pt106.1 hd9.1 (by norm_num)) (imul_nx (-988239/100000000) (988239/100000000) pt106.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4085363297/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3610056601/10000000000) := sin_encl2 _ (7243/2048) (iadd (-4085363297/10000000000) (-3610056601/10000000000) (imul_py (-3848344389/10000000000) (-3847075509/10000000000) pt106.2 hd9.1 (by norm_num)) (imul_nx (-59254727/2500000000) (59254727/2500000000) pt106.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-93286801/100000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-365119561/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4085363297/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3610056601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-3109561517/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2840753351/10000000000) := imul_px (-3109561517/10000000000) (-2840753351/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2659743/19531250) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-44939933/400000000) := imul_px (-2659743/19531250) (-44939933/400000000) hp9 hs9 (by norm_num)
  have hS9 : (13280041/125000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1447409293/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3129045143/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-217278373/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp110 rp111 h1 h2
  have hx10r : (117219771655583944569/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (20408061960202504509/409600000000000000) := imul_nn (117219771655583944569/2355200000000000000) (20408061960202504509/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3034747/524288) (3063173/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (5955/1024) (14213/524288) (by norm_num) hx10
  have hc10r : (8800314249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9048055747/10000000000) := cos_encl2 _ (5955/1024) (isub (8800314249/10000000000) (9048055747/10000000000) (imul_nn (8922545087/10000000000) (8925824909/10000000000) pt109.1 hd10.1 (by norm_num)) (imul_nx (-61115419/5000000000) (61115419/5000000000) pt109.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-4750812773/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4265213001/10000000000) := sin_encl2 _ (5955/1024) (iadd (-4750812773/10000000000) (-4265213001/10000000000) (imul_py (-4508841281/10000000000) (-4507184493/10000000000) pt109.2 hd10.1 (by norm_num)) (imul_px (-60492873/2500000000) (60492873/2500000000) pt109.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8800314249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9048055747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-4750812773/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4265213001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (647422711/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (572249557/2000000000) := imul_nn (647422711/2500000000) (572249557/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-187792451/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1255135071/10000000000) := imul_px (-187792451/1250000000) (-1255135071/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (913023531/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5756066371/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3880214947/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-5600702531/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp113 rp114 h1 h2
  have hx11r : (610359063790222451643/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (977629096406077922889/18841600000000000000) := imul_nn (610359063790222451643/11776000000000000000) (977629096406077922889/18841600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1641295/1048576) (1700017/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3263/2048) (29361/1048576) (by norm_num) hx11
  have hc11r : (-126143171/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (553907/100000000) := cos_encl2 _ (3263/2048) (isub (-126143171/2500000000) (553907/100000000) (imul_py (-14039689/625000000) (-2806837/125000000) pt112.1 hd11.1 (by norm_num)) (imul_px (-13996883/500000000) (13996883/500000000) pt112.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (312102107/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000753321/2000000000) := sin_encl2 _ (3263/2048) (iadd (312102107/312500000) (2000753321/2000000000) (imul_nn (624597337/625000000) (9997476637/10000000000) pt112.2 hd11.1 (by norm_num)) (imul_nx (-393123/625000000) (393123/625000000) pt112.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-126143171/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (553907/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (312102107/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000753321/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-3042689/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (4175233/2500000000) := imul_px (-3042689/200000000) (4175233/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (111754899/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (150812517/500000000) := imul_nn (111754899/400000000) (150812517/500000000) hp11 hs11 (by norm_num)
  have hS11 : (1749979837/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5772767303/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4966557419/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2584452191/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp116 rp117 h1 h2
  have hx12r : (1265013792366948244977/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1013103895838881042779/18841600000000000000) := imul_nn (1265013792366948244977/23552000000000000000) (1013103895838881042779/18841600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3613429/1048576) (3674379/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (7117/2048) (30475/1048576) (by norm_num) hx12
  have hc12r : (-9544148107/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4674938251/5000000000) := cos_encl2 _ (7117/2048) (isub (-9544148107/10000000000) (-4674938251/5000000000) (imul_py (-9449007631/10000000000) (-4722508489/5000000000) pt115.1 hd12.1 (by norm_num)) (imul_nx (-23785119/2500000000) (23785119/2500000000) pt115.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1774093877/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1498783971/5000000000) := sin_encl2 _ (7117/2048) (iadd (-1774093877/5000000000) (-1498783971/5000000000) (imul_py (-3273569121/10000000000) (-130887463/400000000) pt115.2 hd12.1 (by norm_num)) (imul_nx (-274618633/10000000000) (274618633/10000000000) pt115.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9544148107/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4674938251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1774093877/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1498783971/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2755159897/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2497414211/10000000000) := imul_px (-2755159897/10000000000) (-2497414211/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-512137097/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-800670337/10000000000) := imul_px (-512137097/5000000000) (-800670337/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (744799777/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (818838273/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5990831613/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-105785079/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp119 rp120 h1 h2
  have hx13r : (1305761853946684278321/23552000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (104573754788550509829/1884160000000000000) := imul_nn (1305761853946684278321/23552000000000000000) (104573754788550509829/1884160000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5427487/1048576) (5490401/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5331/1024) (31457/1048576) (by norm_num) hx13
  have hc13r : (279516277/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (312671819/625000000) := cos_encl2 _ (5331/1024) (isub (279516277/625000000) (312671819/625000000) (imul_nn (296027413/625000000) (296160683/625000000) pt118.1 hd13.1 (by norm_num)) (imul_nx (-515973/19531250) (515973/19531250) pt118.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-13981521/15625000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346395963/400000000) := sin_encl2 _ (5331/1024) (iadd (-13981521/15625000) (-346395963/400000000) (imul_py (-8806017577/10000000000) (-4401027469/5000000000) pt118.2 hd13.1 (by norm_num)) (imul_px (-142155863/10000000000) (142155863/10000000000) pt118.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (279516277/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (312671819/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-13981521/15625000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-346395963/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1144839147/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (13875137/100000000) := imul_nn (1144839147/10000000000) (13875137/100000000) hp13 hc13 (by norm_num)
  have hi13 : (-2481778113/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-277102363/1250000000) := imul_px (-2481778113/10000000000) (-277102363/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (472409731/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (582858349/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-4236304863/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-700242679/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp122 rp123 h1 h2
  have hx14r : (16793608328784105141/294400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (134493948807061752357/2355200000000000000) := imul_nn (16793608328784105141/294400000000000000) (134493948807061752357/2355200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (518869/1048576) (583979/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1077/2048) (32555/1048576) (by norm_num) hx14
  have hc14r : (4244407771/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2201169471/2500000000) := cos_encl2 _ (1077/2048) (isub (4244407771/5000000000) (2201169471/2500000000) (imul_nn (8644662543/10000000000) (8648830883/10000000000) pt121.1 hd14.1 (by norm_num)) (imul_px (-155847001/10000000000) (155847001/10000000000) pt121.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (4748795109/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (5288252603/10000000000) := sin_encl2 _ (1077/2048) (iadd (4748795109/10000000000) (5288252603/10000000000) (imul_nn (1003462843/2000000000) (5019733497/10000000000) pt121.2 hd14.1 (by norm_num)) (imul_px (-134259553/5000000000) (134259553/5000000000) pt121.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4244407771/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2201169471/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (4748795109/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (5288252603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1044567003/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1176575207/5000000000) := imul_nn (1044567003/5000000000) (1176575207/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (73043681/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (35333643/250000000) := imul_nn (73043681/625000000) (35333643/250000000) hp14 hs14 (by norm_num)
  have hS14 : (397877293/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3508008603/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-730391083/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-8180851/19531250) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp125 rp126 h1 h2
  have hx15r : (1378611488326433939409/23552000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (4312813246641948477/73600000000000000) := imul_nn (1378611488326433939409/23552000000000000000) (4312813246641948477/73600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (520567/262144) (537225/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (1033/512) (8329/262144) (by norm_num) hx15
  have hc15r : (-2303596757/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2015967481/5000000000) := cos_encl2 _ (1033/512) (isub (-2303596757/5000000000) (-2015967481/5000000000) (imul_py (-4320654663/10000000000) (-4318473813/10000000000) pt124.1 hd15.1 (by norm_num)) (imul_px (-286538851/10000000000) (286538851/10000000000) pt124.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (8876591903/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9155700931/10000000000) := sin_encl2 _ (1033/512) (iadd (8876591903/10000000000) (9155700931/10000000000) (imul_nn (4506935197/5000000000) (225460561/250000000) pt124.2 hd15.1 (by norm_num)) (imul_nx (-137278491/10000000000) (137278491/10000000000) pt124.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-2303596757/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2015967481/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (8876591903/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9155700931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-47582917/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-239141409/2500000000) := imul_px (-47582917/400000000) (-239141409/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (2105947357/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (590998289/2500000000) := imul_nn (2105947357/10000000000) (590998289/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (557840001/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (605945157/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-5197963473/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-456150639/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp128 rp129 h1 h2
  have hx16r : (705733347064313723259/11776000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (282598184955922581807/4710400000000000000) := imul_nn (705733347064313723259/11776000000000000000) (282598184955922581807/4710400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3545369/1048576) (3613415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (6991/2048) (34023/1048576) (by norm_num) hx16
  have hc16r : (-485978503/500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-596260539/625000000) := cos_encl2 _ (6991/2048) (isub (-485978503/500000000) (-596260539/625000000) (imul_py (-9632404589/10000000000) (-1925466819/2000000000) pt127.1 hd16.1 (by norm_num)) (imul_nx (-87165471/10000000000) (87165471/10000000000) pt127.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-1499474081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186225723/5000000000) := sin_encl2 _ (6991/2048) (iadd (-1499474081/5000000000) (-1186225723/5000000000) (imul_py (-1343203433/5000000000) (-1342496371/5000000000) pt127.2 hd16.1 (by norm_num)) (imul_nx (-19533831/625000000) (19533831/625000000) pt127.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-485978503/500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-596260539/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-1499474081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1186225723/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-1214946837/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2187091749/10000000000) := imul_px (-1214946837/5000000000) (-2187091749/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-749737399/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-271943253/5000000000) := imul_px (-749737399/10000000000) (-271943253/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (359306331/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3872359821/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-743462609/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-1184244531/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp131 rp132 h1 h2
  have hx17r : (360582353994578962701/5888000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1155109580012116326033/18841600000000000000) := imul_nn (360582353994578962701/5888000000000000000) (1155109580012116326033/18841600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (1229857/262144) (1247199/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (2419/512) (8671/262144) (by norm_num) hx17
  have hc17r : (-208613649/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (452948607/10000000000) := cos_encl2 _ (2419/512) (isub (-208613649/10000000000) (452948607/10000000000) (imul_nn (122134053/10000000000) (24440181/2000000000) pt130.1 hd17.1 (by norm_num)) (imul_nx (-165373851/5000000000) (165373851/5000000000) pt130.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (-10003295389/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989741139/10000000000) := sin_encl2 _ (2419/512) (iadd (-10003295389/10000000000) (-9989741139/10000000000) (imul_py (-249981333/250000000) (-1249222901/1250000000) pt130.2 hd17.1 (by norm_num)) (imul_px (-4042069/10000000000) (4042069/10000000000) pt130.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-208613649/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (452948607/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (-10003295389/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9989741139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-3162267/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (1373203/125000000) := imul_px (-3162267/625000000) (1373203/125000000) hp17 hc17 (by norm_num)
  have hi17 : (-48523139/200000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-2217573107/10000000000) := imul_px (-48523139/200000000) (-2217573107/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (308710059/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3982216061/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-4186928911/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-4586062169/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp134 rp135 h1 h2
  have hx18r : (183928445517192842337/2944000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (58920661840495252659/942080000000000000) := imul_nn (183928445517192842337/2944000000000000000) (58920661840495252659/942080000000000000) hT hL18 (by norm_num)
  have hx18 := ared 9 (6214931/1048576) (6286061/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (763/128) (35565/1048576) (by norm_num) hx18
  have hc18r : (9372387163/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9592675667/10000000000) := cos_encl2 _ (763/128) (isub (9372387163/10000000000) (9592675667/10000000000) (imul_nn (9479803473/10000000000) (9485259357/10000000000) pt133.1 hd18.1 (by norm_num)) (imul_nx (-10741631/1000000000) (10741631/1000000000) pt133.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (-3488710217/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2843457387/10000000000) := sin_encl2 _ (763/128) (iadd (-3488710217/10000000000) (-2843457387/10000000000) (imul_py (-49484291/156250000) (-158258649/500000000) pt133.2 hd18.1 (by norm_num)) (imul_px (-321715593/10000000000) (321715593/10000000000) pt133.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (9372387163/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (9592675667/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (-3488710217/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2843457387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (2018303093/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (1130508317/5000000000) := imul_nn (2018303093/10000000000) (1130508317/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-205574339/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-306163133/5000000000) := imul_px (-205574339/2500000000) (-306163133/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (72719161/312500000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1248646539/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (-4598077589/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (-1039677687/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-780404087/2500000000) (-218157483/2000000000) hM hS18 (by norm_num)
  have e2 := imul_px (-39798106897/2000000000) (-22472744447/2000000000) hT hI18 (by norm_num)
  have e3 := icmul (18164727837/5000000000) (10174574853/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (-165782695159/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (-36378105119/5000000000) := iadd (-165782695159/10000000000) (-36378105119/5000000000) (iadd (-202112150833/10000000000) (-2269090193/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6287329783/1250000000) (67546936021/5000000000) hT hS18 (by norm_num)
  have f2 := imul_nx (1218372289/5000000000) (4598077589/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (-1850169051/1250000000) (-2755468197/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (56722433463/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (576009687/39062500) := isub (56722433463/10000000000) (576009687/39062500) (isub (1828022427/400000000) (16582140933/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1130508317/10000000000) (-473039787/5000000000) hM hr18 (by norm_num)
  have u2 := imul_px (-4448309843/2500000000) (-3308874439/2500000000) hT hi18 (by norm_num)
  have hY := iadd (-18923747689/10000000000) (-1418157733/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10906459327/2500000000) (24462446521/5000000000) hT hr18 (by norm_num)
  have v2 := imul_nx (287027937/10000000000) (205574339/5000000000) hM hi18 (by norm_num)
  have hYI := isub (4321468863/1000000000) (9727573021/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2342440492837/5000000000) (-4674472255039/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (13524030603/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-264814845923/2500000000) (-117931272631/1250000000) hw hr18 (by norm_num)
  have g2 := imul_px (-1112077461/10000000000) (0) hwi hi18 (by norm_num)
  have hZ := iadd (-1060371461153/10000000000) (-117931272631/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (382225727/1250000000) hwi hr18 (by norm_num)
  have g4 := imul_nx (559043387/19531250) (38523652477/1000000000) hw hi18 (by norm_num)
  have hZI := isub (-38523652477/1000000000) (-35396551041/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-163601033629/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (-13532432261/2000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (382749981/125000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (62270076093/5000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13532432261/2000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_neg (d := (13532432261/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (382749981/125000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (1/2) (17/32) (2038515/94208) (1977215/8388608) (13532432261/2000000000) (382749981/125000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (2038515/94208) ≤ t) (h4 : t ≤ (1020357/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2038515/94208) ≤ t ∧ t ≤ (1020357/47104) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp86 rp87 h1 h2
  have hx2r : (141299092477725842421/9420800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (353628788857755448869/23552000000000000000) := imul_nn (141299092477725842421/9420800000000000000) (353628788857755448869/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2550407/1048576) (2567545/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2499/1024) (8569/1048576) (by norm_num) hx2
  have hc2r : (-384682151/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-379397559/500000000) := cos_encl2 _ (2499/1024) (isub (-384682151/500000000) (-379397559/500000000) (imul_py (-764092467/1000000000) (-764066953/1000000000) pt136.1 hd2.1 (by norm_num)) (imul_px (-1054367/200000000) (1054367/200000000) pt136.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3194205027/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1628377319/2500000000) := sin_encl2 _ (2499/1024) (iadd (3194205027/5000000000) (1628377319/2500000000) (imul_nn (161271299/250000000) (645106737/1000000000) pt136.2 hd2.1 (by norm_num)) (imul_nx (-31220953/5000000000) (31220953/5000000000) pt136.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-384682151/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-379397559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3194205027/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1628377319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1088045687/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5250519177/10000000000) := imul_px (-1088045687/2000000000) (-5250519177/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4420490947/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (921149533/2000000000) := imul_nn (4420490947/10000000000) (921149533/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (911954313/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4749480823/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4420490947/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (921149533/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp89 rp90 h1 h2
  have hx3r : (223953762963237236067/9420800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1120976739029433812643/47104000000000000000) := imul_nn (223953762963237236067/9420800000000000000) (1120976739029433812643/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5161833/1048576) (5188759/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2527/512) (13463/1048576) (by norm_num) hx3
  have hc3r : (1043855617/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (18268067/78125000) := cos_encl2 _ (2527/512) (isub (1043855617/5000000000) (18268067/78125000) (imul_nn (1106460349/5000000000) (276637889/1250000000) pt137.1 hd3.1 (by norm_num)) (imul_nx (-15651183/1250000000) (15651183/1250000000) pt137.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4890224559/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861407923/5000000000) := sin_encl2 _ (2527/512) (iadd (-4890224559/5000000000) (-4861407923/5000000000) (imul_py (-609502149/625000000) (-487561529/500000000) pt137.2 hd3.1 (by norm_num)) (imul_px (-14207367/5000000000) (14207367/5000000000) pt137.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1043855617/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (18268067/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4890224559/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4861407923/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (46586453/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (135002579/1000000000) := imul_nn (46586453/400000000) (135002579/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5646746579/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-108480401/200000000) := imul_px (-5646746579/10000000000) (-108480401/200000000) hp3 hs3 (by norm_num)
  have hS3 : (572443289/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6099506613/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-76640977/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-163654477/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp92 rp93 h1 h2
  have hx4r : (282598184955641266737/9420800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70725757771505785923/2355200000000000000) := imul_nn (282598184955641266737/9420800000000000000) (70725757771505785923/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2550407/524288) (2567545/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2499/512) (8569/524288) (by norm_num) hx4
  have hc4r : (1515395229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (57433523/312500000) := cos_encl2 _ (2499/512) (isub (1515395229/10000000000) (57433523/312500000) (imul_nn (335304401/2000000000) (41918649/250000000) pt138.1 hd4.1 (by norm_num)) (imul_nx (-20140847/1250000000) (20140847/1250000000) pt138.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-617864301/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9829702371/10000000000) := sin_encl2 _ (2499/512) (iadd (-617864301/625000000) (-9829702371/10000000000) (imul_py (-9858423961/10000000000) (-4928553613/5000000000) pt138.2 hd4.1 (by norm_num)) (imul_px (-5480971/2000000000) (5480971/2000000000) pt138.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1515395229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (57433523/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-617864301/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9829702371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (725573491/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (229734147/2500000000) := imul_nn (725573491/10000000000) (229734147/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-4942915587/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-470647613/1000000000) := imul_px (-4942915587/10000000000) (-470647613/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (6450006381/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7018443201/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-6169171219/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1104949703/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp95 rp96 h1 h2
  have hx5r : (656172665212739485401/18841600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (164220124001842909143/4710400000000000000) := imul_nn (656172665212739485401/18841600000000000000) (164220124001842909143/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3575445/1048576) (3615083/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3511/1024) (19819/1048576) (by norm_num) hx5
  have hc5r : (-9644164601/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9535400879/10000000000) := cos_encl2 _ (3511/1024) (isub (-9644164601/10000000000) (-9535400879/10000000000) (imul_py (-1198829911/1250000000) (-599307887/625000000) pt139.1 hd5.1 (by norm_num)) (imul_nx (-53525313/10000000000) (53525313/10000000000) pt139.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-753291997/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2650119271/10000000000) := sin_encl2 _ (3511/1024) (iadd (-753291997/2500000000) (-2650119271/10000000000) (imul_py (-2831896549/10000000000) (-283139071/1000000000) pt139.2 hd5.1 (by norm_num)) (imul_nx (-181271439/10000000000) (181271439/10000000000) pt139.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9644164601/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9535400879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-753291997/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2650119271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2695627/6250000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-811037553/2000000000) := imul_px (-2695627/6250000) (-811037553/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1347530213/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-45081403/400000000) := imul_px (-1347530213/10000000000) (-45081403/400000000) hp5 hs5 (by norm_num)
  have hS5 : (2137003181/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (740813859/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-939587679/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-665178359/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp98 rp99 h1 h2
  have hx6r : (730505710882304913063/18841600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (365646863348807726673/9420800000000000000) := imul_nn (730505710882304913063/18841600000000000000) (365646863348807726673/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (561921/524288) (583935/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1119/1024) (11007/524288) (by norm_num) hx6
  have hc6r : (2206411699/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196663637/2500000000) := cos_encl2 _ (1119/1024) (isub (2206411699/5000000000) (1196663637/2500000000) (imul_nn (1149808019/2500000000) (460024587/1000000000) pt140.1 hd6.1 (by norm_num)) (imul_px (-93204339/5000000000) (93204339/5000000000) pt140.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8780526601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (70122189/78125000) := sin_encl2 _ (1119/1024) (iadd (8780526601/10000000000) (70122189/78125000) (imul_nn (8877105021/10000000000) (2219765443/2500000000) pt140.2 hd6.1 (by norm_num)) (imul_px (-4828921/500000000) (4828921/500000000) pt140.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2206411699/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1196663637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8780526601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (70122189/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (851713531/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (977072089/5000000000) := imul_nn (851713531/5000000000) (977072089/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3389436939/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (458036371/1250000000) := imul_nn (3389436939/10000000000) (458036371/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (3840430243/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2458699807/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4127264493/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1493746311/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp101 rp102 h1 h2
  have hx7r : (793353405499917481437/18841600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (496380760490135286207/11776000000000000000) := imul_nn (793353405499917481437/18841600000000000000) (496380760490135286207/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4621453/1048576) (4669299/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (9073/2048) (23923/1048576) (by norm_num) hx7
  have hc7r : (-600788419/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1282486339/5000000000) := cos_encl2 _ (9073/2048) (isub (-600788419/2000000000) (-1282486339/5000000000) (imul_py (-2784819771/10000000000) (-1392047501/5000000000) pt141.1 hd7.1 (by norm_num)) (imul_nx (-54780581/2500000000) (54780581/2500000000) pt141.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9667949519/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9538379969/10000000000) := sin_encl2 _ (9073/2048) (iadd (-9667949519/10000000000) (-9538379969/10000000000) (imul_py (-192088291/200000000) (-4800957469/5000000000) pt141.2 hd7.1 (by norm_num)) (imul_nx (-63534969/10000000000) (63534969/10000000000) pt141.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-600788419/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1282486339/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9667949519/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9538379969/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-56769191/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-912271691/10000000000) := imul_px (-56769191/500000000) (-912271691/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1827071413/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-3392470453/10000000000) := imul_px (-1827071413/5000000000) (-3392470453/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2705046423/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4005127923/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7781407319/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-255198523/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp104 rp105 h1 h2
  have hx8r : (847794554867112974403/18841600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2121772733144721559539/47104000000000000000) := imul_nn (847794554867112974403/18841600000000000000) (2121772733144721559539/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1062823/1048576) (1114201/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1063/1024) (25689/1048576) (by norm_num) hx8
  have hc8r : (608266751/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (528974237/1000000000) := cos_encl2 _ (1063/1024) (isub (608266751/1250000000) (528974237/1000000000) (imul_nn (1269294033/2500000000) (2539350123/5000000000) pt142.1 hd8.1 (by norm_num)) (imul_px (-52760531/2500000000) (52760531/2500000000) pt142.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4243664591/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (218468997/250000000) := sin_encl2 _ (1063/1024) (iadd (4243664591/5000000000) (218468997/250000000) (imul_nn (8611751953/10000000000) (8614337109/10000000000) pt142.2 hd8.1 (by norm_num)) (imul_px (-124422771/10000000000) (124422771/10000000000) pt142.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (608266751/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (528974237/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4243664591/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (218468997/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1612194091/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1870207107/10000000000) := imul_nn (1612194091/10000000000) (1870207107/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1405964359/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (617923887/2000000000) := imul_nn (1405964359/5000000000) (617923887/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (2158620257/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (587533503/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4969478601/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-82258591/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp107 rp108 h1 h2
  have hx9r : (223953762963331823163/4710400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2241953478057962568627/47104000000000000000) := imul_nn (223953762963331823163/4710400000000000000) (2241953478057962568627/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (933817/262144) (947271/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (1837/512) (6727/262144) (by norm_num) hx9
  have hc9r : (-4565637097/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4453389709/5000000000) := cos_encl2 _ (1837/512) (isub (-4565637097/5000000000) (-4453389709/5000000000) (imul_py (-9020511833/10000000000) (-9017541779/10000000000) pt143.1 hd9.1 (by norm_num)) (imul_nx (-110762361/10000000000) (110762361/10000000000) pt143.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-284235649/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2041695029/5000000000) := sin_encl2 _ (1837/512) (iadd (-284235649/625000000) (-2041695029/5000000000) (imul_py (-4316290803/10000000000) (-4314869639/10000000000) pt143.2 hd9.1 (by norm_num)) (imul_nx (-231479581/10000000000) (231479581/10000000000) pt143.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4565637097/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4453389709/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-284235649/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2041695029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-3043759517/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2771909937/10000000000) := imul_px (-3043759517/10000000000) (-2771909937/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-303184837/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-317701521/2500000000) := imul_px (-303184837/2000000000) (-317701521/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1273480997/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3103425093/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3242701393/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1140287431/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp110 rp111 h1 h2
  have hx10r : (93877085016856992633/1884160000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51075191689848607671/1024000000000000000) := imul_nn (93877085016856992633/1884160000000000000) (51075191689848607671/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (1531463/262144) (1545657/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (3005/512) (7097/262144) (by norm_num) hx10
  have hc10r : (452136861/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9263929279/10000000000) := cos_encl2 _ (3005/512) (isub (452136861/500000000) (9263929279/10000000000) (imul_nn (366066229/400000000) (4577505387/5000000000) pt144.1 hd10.1 (by norm_num)) (imul_nx (-21783701/2000000000) (21783701/2000000000) pt144.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1067751987/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886914037/5000000000) := sin_encl2 _ (3005/512) (iadd (-1067751987/2500000000) (-1886914037/5000000000) (imul_py (-4023155197/10000000000) (-160867233/400000000) pt144.2 hd10.1 (by norm_num)) (imul_px (-247852751/10000000000) (247852751/10000000000) pt144.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (452136861/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9263929279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1067751987/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1886914037/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (665257317/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1464756511/5000000000) := imul_nn (665257317/2500000000) (1464756511/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-135061193/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-55526699/500000000) := imul_px (-135061193/1000000000) (-55526699/500000000) hp10 hs10 (by norm_num)
  have hS10 : (786902053/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1206587623/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1959003679/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-708960463/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp113 rp114 h1 h2
  have hx11r : (488814548202666117051/9420800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2446709226867637596891/47104000000000000000) := imul_nn (488814548202666117051/9420800000000000000) (2446709226867637596891/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (53125/32768) (54971/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (1689/1024) (923/32768) (by norm_num) hx11
  have hc11r : (-533087477/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-20169959/400000000) := cos_encl2 _ (1689/1024) (isub (-533087477/5000000000) (-20169959/400000000) (imul_py (-785367747/10000000000) (-392528091/5000000000) pt145.1 hd11.1 (by norm_num)) (imul_px (-280807207/10000000000) (280807207/10000000000) pt145.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4971517649/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497808549/2500000000) := sin_encl2 _ (1689/1024) (iadd (4971517649/5000000000) (2497808549/2500000000) (imul_nn (9965157321/10000000000) (9969112173/10000000000) pt145.2 hd11.1 (by norm_num)) (imul_nx (-22122023/10000000000) (22122023/10000000000) pt145.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-533087477/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-20169959/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4971517649/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2497808549/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-160731987/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-141060339/10000000000) := imul_px (-160731987/5000000000) (-141060339/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (695374707/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (120498867/400000000) := imul_nn (695374707/2500000000) (120498867/400000000) hp11 hs11 (by norm_num)
  have hS11 : (3613046291/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (368242361/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-315907243/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2659212029/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp116 rp117 h1 h2
  have hx12r : (1013103895838134946289/18841600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2535491894458645494801/47104000000000000000) := imul_nn (1013103895838134946289/18841600000000000000) (2535491894458645494801/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3674249/1048576) (3735415/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1809/512) (30583/1048576) (by norm_num) hx12
  have hc12r : (-9354276677/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456385177/500000000) := cos_encl2 _ (1809/512) (isub (-9354276677/10000000000) (-456385177/500000000) (imul_py (-4621477891/5000000000) (-1847804887/2000000000) pt146.1 hd12.1 (by norm_num)) (imul_nx (-22264179/2000000000) (22264179/2000000000) pt146.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1021589177/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-886392277/2500000000) := sin_encl2 _ (1809/512) (iadd (-1021589177/2500000000) (-886392277/2500000000) (imul_py (-3816774611/10000000000) (-763030241/2000000000) pt146.2 hd12.1 (by norm_num)) (imul_nx (-269582097/10000000000) (269582097/10000000000) pt146.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9354276677/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-456385177/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1021589177/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-886392277/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2700348703/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-487614067/2000000000) := imul_px (-2700348703/10000000000) (-487614067/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1179630283/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-473522547/5000000000) := imul_px (-1179630283/10000000000) (-473522547/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (228174397/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3453807441/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-6234146171/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-3606257123/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp119 rp120 h1 h2
  have hx13r : (1045737547884758594097/18841600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (261716403153229268751/4710400000000000000) := imul_nn (1045737547884758594097/18841600000000000000) (261716403153229268751/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5490383/1048576) (5553457/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (10785/2048) (31537/1048576) (by norm_num) hx13
  have hc13r : (1250097479/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3446503/6250000) := cos_encl2 _ (10785/2048) (isub (1250097479/2500000000) (3446503/6250000) (imul_nn (5256208171/10000000000) (1051717309/2000000000) pt147.1 hd13.1 (by norm_num)) (imul_nx (-51163651/2000000000) (51163651/2000000000) pt147.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-270746159/312500000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4171857653/5000000000) := sin_encl2 _ (10785/2048) (iadd (-270746159/312500000) (-4171857653/5000000000) (imul_py (-8505719697/10000000000) (-8501872697/10000000000) pt147.2 hd13.1 (by norm_num)) (imul_px (-158157391/10000000000) (158157391/10000000000) pt147.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (1250097479/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3446503/6250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-270746159/312500000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4171857653/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (256006653/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1529421533/10000000000) := imul_nn (256006653/2000000000) (1529421533/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-48058569/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2135880067/10000000000) := imul_px (-48058569/200000000) (-2135880067/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (2192730853/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2491614487/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-8637074621/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-574213719/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp122 rp123 h1 h2
  have hx14r : (13449394880696838837/235520000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (336597577459393500783/5888000000000000000) := imul_nn (13449394880696838837/235520000000000000) (336597577459393500783/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (291731/524288) (324205/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (1203/2048) (16237/524288) (by norm_num) hx14
  have hc14r : (4074102743/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8495464921/10000000000) := cos_encl2 _ (1203/2048) (isub (4074102743/5000000000) (8495464921/10000000000) (imul_nn (207995983/250000000) (8323831087/10000000000) pt148.1 hd14.1 (by norm_num)) (imul_px (-85816917/5000000000) (85816917/5000000000) pt148.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (5281562897/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (22655439/39062500) := sin_encl2 _ (1203/2048) (iadd (5281562897/10000000000) (22655439/39062500) (imul_nn (5539348781/10000000000) (11084013/20000000) pt148.2 hd14.1 (by norm_num)) (imul_px (-64446471/2500000000) (64446471/2500000000) pt148.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4074102743/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (8495464921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (5281562897/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (22655439/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (2005308407/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2270509729/10000000000) := imul_nn (2005308407/10000000000) (2270509729/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (1299815339/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1550060551/10000000000) := imul_nn (1299815339/10000000000) (1550060551/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (209901963/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7253738703/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3668629641/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-4192076639/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp125 rp126 h1 h2
  have hx15r : (1104080191139591490513/18841600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (10793663980652187063/184000000000000000) := imul_nn (1104080191139591490513/18841600000000000000) (10793663980652187063/184000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (134305/65536) (138463/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (2131/1024) (2079/65536) (by norm_num) hx15
  have hc15r : (-1290212013/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-575593587/1250000000) := cos_encl2 _ (2131/1024) (isub (-1290212013/2500000000) (-575593587/1250000000) (imul_py (-976805427/2000000000) (-4881569613/10000000000) pt149.1 hd15.1 (by norm_num)) (imul_px (-276820917/10000000000) (276820917/10000000000) pt149.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (68534853/80000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8881119631/10000000000) := sin_encl2 _ (2131/1024) (iadd (68534853/80000000) (8881119631/10000000000) (imul_nn (1090224091/1250000000) (1090772941/1250000000) pt149.2 hd15.1 (by norm_num)) (imul_nx (-154936103/10000000000) (154936103/10000000000) pt149.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-1290212013/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-575593587/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (68534853/80000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (8881119631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-1332525993/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1092464141/10000000000) := imul_px (-1332525993/10000000000) (-1092464141/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (1016231751/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2293096529/10000000000) := imul_nn (1016231751/5000000000) (2293096529/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2865513267/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3080637281/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-265239789/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-189898011/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp128 rp129 h1 h2
  have hx16r : (565196369911471299963/9420800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (707257577714832360333/11776000000000000000) := imul_nn (565196369911471299963/9420800000000000000) (707257577714832360333/11776000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (451605/131072) (460139/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (7123/2048) (4267/131072) (by norm_num) hx16
  have hc16r : (-119335589/125000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1865380811/2000000000) := cos_encl2 _ (7123/2048) (isub (-119335589/125000000) (-1865380811/2000000000) (imul_py (-117992207/125000000) (-1886874923/2000000000) pt150.1 hd16.1 (by norm_num)) (imul_nx (-671691/62500000) (671691/62500000) pt150.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-3608533051/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1496096481/5000000000) := sin_encl2 _ (7123/2048) (iadd (-3608533051/10000000000) (-1496096481/5000000000) (imul_py (-3301237673/10000000000) (-164974417/500000000) pt150.2 hd16.1 (by norm_num)) (imul_nx (-153647689/5000000000) (153647689/5000000000) pt150.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-119335589/125000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1865380811/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-3608533051/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1496096481/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-2386712919/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1069100333/5000000000) := imul_px (-2386712919/10000000000) (-1069100333/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-902133693/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-342981387/5000000000) := imul_px (-902133693/10000000000) (-342981387/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (119700087/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (502884237/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-6206929473/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-646235721/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp131 rp132 h1 h2
  have hx17r : (288777395002842047757/4710400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (2890889068102081608627/47104000000000000000) := imul_nn (288777395002842047757/4710400000000000000) (2890889068102081608627/47104000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (4988323/1048576) (5058141/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (9811/2048) (34909/1048576) (by norm_num) hx17
  have hc17r : (448253807/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1112491091/10000000000) := cos_encl2 _ (9811/2048) (isub (448253807/10000000000) (1112491091/10000000000) (imul_nn (390078079/5000000000) (39029437/500000000) pt151.1 hd17.1 (by norm_num)) (imul_nx (-331902351/10000000000) (331902351/10000000000) pt151.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (-9995474729/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-397519019/400000000) := sin_encl2 _ (9811/2048) (iadd (-9995474729/10000000000) (-397519019/400000000) (imul_py (-9969487511/10000000000) (-9963962693/10000000000) pt151.2 hd17.1 (by norm_num)) (imul_px (-12993609/5000000000) (12993609/5000000000) pt151.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (448253807/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (1112491091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (-9995474729/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-397519019/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (2487641/250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (67454721/2500000000) := imul_nn (2487641/250000000) (67454721/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-7575813/31250000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-137880119/625000000) := imul_px (-7575813/31250000) (-137880119/625000000) hp17 hs17 (by norm_num)
  have hS17 : (144576497/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (214644639/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-8631189633/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-1197756197/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-214644639/1000000000) (-271080931/10000000000) hM hS17 (by norm_num)
  have e2 := imul_px (-93483512657/5000000000) (-1295879317/125000000) hT hI17 (by norm_num)
  have e3 := icmul (42289897/250000000) (1146730257/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (-11713867239/625000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (-99354505263/10000000000) := iadd (-11713867239/625000000) (-99354505263/10000000000) (iadd (-23639183963/1250000000) (-103941426291/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6256822303/5000000000) (92991745889/10000000000) hT hS17 (by norm_num)
  have f2 := imul_nx (2245792869/10000000000) (4315594817/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (-128788821/31250000) (-2343962023/625000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (45701442157/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (6597918787/500000000) := isub (45701442157/10000000000) (6597918787/500000000) (isub (8198049789/10000000000) (4537297651/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-67454721/5000000000) (-11660817/2500000000) hM hr17 (by norm_num)
  have u2 := imul_px (-13128454187/2500000000) (-4773619069/1000000000) hT hi17 (by norm_num)
  have hY := iadd (-5264872619/1000000000) (-23891416979/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (33642933/156250000) (1168952051/2000000000) hT hr17 (by norm_num)
  have v2 := imul_nx (258525223/2500000000) (7575813/62500000) hM hi17 (by norm_num)
  have hYI := isub (29406801/312500000) (4810659363/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4694988113257/10000000000) (-4684568485673/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (3384654833/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-989684729/78125000) (-46614098529/10000000000) hw hr17 (by norm_num)
  have g2 := imul_px (-3282113547/10000000000) (0) hwi hi17 (by norm_num)
  have hZ := iadd (-129961758859/10000000000) (-46614098529/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (91324379/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_nx (1033454176429/10000000000) (227637452693/2000000000) hw hi17 (by norm_num)
  have hZI := isub (-227637452693/2000000000) (-1033088878913/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-164167526291/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (-1465172853/200000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4714595393/1250000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (126423705753/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1465172853/200000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_neg (d := (1465172853/200000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (4714595393/1250000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (1/2) (17/32) (1020357/47104) (4069075/16777216) (1465172853/200000000) (4714595393/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (509079/23552) ≤ t) (h4 : t ≤ (2038515/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (509079/23552) ≤ t ∧ t ≤ (2038515/94208) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp152 rp153 h1 h2
  have hx2r : (176433336765901144053/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (141299092478096852151/9420800000000000000) := imul_nn (176433336765901144053/11776000000000000000) (141299092478096852151/9420800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2533441/1048576) (2550719/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4965/2048) (8639/1048576) (by norm_num) hx2
  have hc2r : (-1518029163/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7481577201/10000000000) := cos_encl2 _ (4965/2048) (isub (-1518029163/2000000000) (-7481577201/10000000000) (imul_py (-753598939/1000000000) (-3767866813/5000000000) pt85.1 hd2.1 (by norm_num)) (imul_px (-2166257/400000000) (2166257/400000000) pt85.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1627758603/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6635432411/10000000000) := sin_encl2 _ (4965/2048) (iadd (1627758603/2500000000) (6635432411/10000000000) (imul_nn (1314624373/2000000000) (3286672479/5000000000) pt85.2 hd2.1 (by norm_num)) (imul_nx (-62087453/10000000000) (62087453/10000000000) pt85.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1518029163/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7481577201/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1627758603/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6635432411/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1313010007/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1266495603/2500000000) := imul_px (-1313010007/2500000000) (-1266495603/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4408801103/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4591421229/10000000000) := imul_nn (4408801103/10000000000) (4591421229/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1186989993/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1233504397/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4408801103/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4591421229/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp154 rp155 h1 h2
  have hx3r : (279640222651199154531/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (447907525927216899297/18841600000000000000) := imul_nn (279640222651199154531/11776000000000000000) (447907525927216899297/18841600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (320905/65536) (322615/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (10055/2048) (855/65536) (by norm_num) hx3
  have hc3r : (73276773/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2087950393/10000000000) := cos_encl2 _ (10055/2048) (isub (73276773/400000000) (2087950393/10000000000) (imul_nn (1959851457/10000000000) (1960018261/10000000000) pt88.1 hd3.1 (by norm_num)) (imul_nx (-31983033/2500000000) (31983033/2500000000) pt88.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9831606223/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9779629869/10000000000) := sin_encl2 _ (10055/2048) (iadd (-9831606223/10000000000) (-9779629869/10000000000) (imul_py (-4903017653/5000000000) (-4902600393/5000000000) pt88.2 hd3.1 (by norm_num)) (imul_px (-25570917/10000000000) (25570917/10000000000) pt88.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (73276773/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2087950393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9831606223/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9779629869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (30858553/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1164795367/10000000000) := imul_nn (30858553/312500000) (1164795367/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-274235667/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2635794909/5000000000) := imul_px (-274235667/500000000) (-2635794909/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1433858417/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1219762591/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1075912237/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-680168589/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp156 rp157 h1 h2
  have hx4r : (352866673532039009841/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (28259818495601268417/942080000000000000) := imul_nn (352866673532039009841/11776000000000000000) (28259818495601268417/942080000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5066473/1048576) (5100823/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9929/2048) (17175/1048576) (by norm_num) hx4
  have hc4r : (148865173/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1515676047/10000000000) := cos_encl2 _ (9929/2048) (isub (148865173/1250000000) (1515676047/10000000000) (imul_nn (676603971/5000000000) (1353389489/10000000000) pt91.1 hd4.1 (by norm_num)) (imul_nx (-81143279/5000000000) (81143279/5000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1986032247/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9884496861/10000000000) := sin_encl2 _ (9929/2048) (iadd (-1986032247/2000000000) (-9884496861/10000000000) (imul_py (-4953996793/5000000000) (-990666451/1000000000) pt91.2 hd4.1 (by norm_num)) (imul_px (-22167649/10000000000) (22167649/10000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (148865173/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1515676047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1986032247/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9884496861/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (68254961/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1814271/25000000) := imul_nn (68254961/1250000000) (1814271/25000000) hp4 hc4 (by norm_num)
  have hi4 : (-9286287/19531250) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1133015087/2500000000) := imul_px (-9286287/19531250) (-1133015087/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1570368339/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1364904271/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5830491181/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5212228937/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp158 rp159 h1 h2
  have hx5r : (819331043023564223193/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (65617266521348272797/1884160000000000000) := imul_nn (819331043023564223193/23552000000000000000) (65617266521348272797/1884160000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (884013/262144) (893907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6945/2048) (4947/262144) (by norm_num) hx5
  have hc5r : (-1947381959/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9641982897/10000000000) := cos_encl2 _ (6945/2048) (isub (-1947381959/2000000000) (-9641982897/10000000000) (imul_py (-969030909/1000000000) (-4844291801/5000000000) pt94.1 hd5.1 (by norm_num)) (imul_nx (-9320141/2000000000) (9320141/2000000000) pt94.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2652263413/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2286086099/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2652263413/10000000000) (-2286086099/10000000000) (imul_py (-2469394611/10000000000) (-2468954901/10000000000) pt94.2 hd5.1 (by norm_num)) (imul_nx (-91434401/5000000000) (91434401/5000000000) pt94.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1947381959/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9641982897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2652263413/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2286086099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2070443899/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-487422483/1250000000) := imul_px (-2070443899/5000000000) (-487422483/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1127947721/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-924531623/10000000000) := imul_px (-1127947721/10000000000) (-924531623/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1070292779/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2925141491/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3479219451/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-76709507/125000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp160 rp161 h1 h2
  have hx6r : (912147118834673531559/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (146101142176609712667/3768320000000000000) := imul_nn (912147118834673531559/23552000000000000000) (146101142176609712667/3768320000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (67487/65536) (70241/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (269/256) (1377/65536) (by norm_num) hx6
  have hc6r : (598187051/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (643908899/1250000000) := cos_encl2 _ (269/256) (isub (598187051/1250000000) (643908899/1250000000) (imul_nn (2483917691/5000000000) (2484466109/5000000000) pt97.1 hd6.1 (by norm_num)) (imul_px (-91169487/5000000000) (91169487/5000000000) pt97.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (85717973/100000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (878252087/1000000000) := sin_encl2 _ (269/256) (iadd (85717973/100000000) (878252087/1000000000) (imul_nn (8676201287/10000000000) (8678116883/10000000000) pt97.2 hd6.1 (by norm_num)) (imul_px (-104403987/10000000000) (104403987/10000000000) pt97.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (598187051/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (643908899/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (85717973/100000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (878252087/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (436673421/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (198848237/1000000000) := imul_nn (436673421/2500000000) (198848237/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (625736723/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (169510469/500000000) := imul_nn (625736723/2000000000) (169510469/500000000) hp6 hs6 (by norm_num)
  have hS6 : (1943639621/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4913623861/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3829755287/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-137327559/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp162 rp163 h1 h2
  have hx7r : (990621992770454206941/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (198338351375165384853/4710400000000000000) := imul_nn (990621992770454206941/23552000000000000000) (198338351375165384853/4710400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4573825/1048576) (4621695/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2245/512) (23935/1048576) (by norm_num) hx7
  have hc7r : (-3434057741/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-750244527/2500000000) := cos_encl2 _ (2245/512) (isub (-3434057741/10000000000) (-750244527/2500000000) (imul_py (-321793709/1000000000) (-3217098759/10000000000) pt100.1 hd7.1 (by norm_num)) (imul_nx (-216120651/10000000000) (216120651/10000000000) pt100.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-238538783/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4696089097/5000000000) := sin_encl2 _ (2245/512) (iadd (-238538783/250000000) (-4696089097/5000000000) (imul_py (-9468098061/10000000000) (-9465631453/10000000000) pt100.2 hd7.1 (by norm_num)) (imul_nx (-73453259/10000000000) (73453259/10000000000) pt100.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3434057741/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-750244527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-238538783/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4696089097/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-610688043/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-6277331/62500000) := imul_px (-610688043/5000000000) (-6277331/62500000) hp7 hc7 (by norm_num)
  have hi7 : (-3393601237/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-3143391747/10000000000) := imul_px (-3393601237/10000000000) (-3143391747/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (666475789/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3909250901/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1805839131/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5889942927/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp164 rp165 h1 h2
  have hx8r : (1058600020596353242179/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (847794554867857440081/18841600000000000000) := imul_nn (1058600020596353242179/23552000000000000000) (847794554867857440081/18841600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1011785/1048576) (1062839/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1013/1024) (25527/1048576) (by norm_num) hx8
  have hc8r : (264402377/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (284826433/500000000) := cos_encl2 _ (1013/1024) (isub (264402377/500000000) (284826433/500000000) (imul_nn (219658969/400000000) (219724079/400000000) pt103.1 hd8.1 (by norm_num)) (imul_px (-40685337/2000000000) (40685337/2000000000) pt103.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4109991253/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2122477923/2500000000) := sin_encl2 _ (1013/1024) (iadd (4109991253/5000000000) (2122477923/2500000000) (imul_nn (8353709021/10000000000) (8356185177/10000000000) pt103.2 hd8.1 (by norm_num)) (imul_px (-26745303/2000000000) (26745303/2000000000) pt103.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (264402377/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (284826433/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4109991253/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2122477923/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1641750097/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1887313029/10000000000) := imul_nn (1641750097/10000000000) (1887313029/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (25520113/100000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1406393429/5000000000) := imul_nn (25520113/100000000) (1406393429/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (4307653253/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (579656393/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-583918153/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3077156069/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp166 rp167 h1 h2
  have hx9r : (279640222651317260859/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (895815051854072166033/18841600000000000000) := imul_nn (279640222651317260859/5888000000000000000) (895815051854072166033/18841600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3681489/1048576) (3735343/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7243/2048) (26927/1048576) (by norm_num) hx9
  have hc9r : (-93286801/100000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-365119561/400000000) := cos_encl2 _ (7243/2048) (isub (-93286801/100000000) (-365119561/400000000) (imul_py (-46149281/50000000) (-369072517/400000000) pt106.1 hd9.1 (by norm_num)) (imul_nx (-988239/100000000) (988239/100000000) pt106.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4085363297/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3610056601/10000000000) := sin_encl2 _ (7243/2048) (iadd (-4085363297/10000000000) (-3610056601/10000000000) (imul_py (-3848344389/10000000000) (-3847075509/10000000000) pt106.2 hd9.1 (by norm_num)) (imul_nx (-59254727/2500000000) (59254727/2500000000) pt106.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-93286801/100000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-365119561/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4085363297/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3610056601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2903213903/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2652243789/10000000000) := imul_px (-2903213903/10000000000) (-2652243789/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1271421401/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-32779503/312500000) := imul_px (-1271421401/10000000000) (-32779503/312500000) hp9 hs9 (by norm_num)
  have hS9 : (28088787/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3144320141/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-47542133/80000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-825220033/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp168 rp169 h1 h2
  have hx10r : (117219771655583944569/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (20408061960202504509/409600000000000000) := imul_nn (117219771655583944569/2355200000000000000) (20408061960202504509/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3034747/524288) (3063173/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (5955/1024) (14213/524288) (by norm_num) hx10
  have hc10r : (8800314249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9048055747/10000000000) := cos_encl2 _ (5955/1024) (isub (8800314249/10000000000) (9048055747/10000000000) (imul_nn (8922545087/10000000000) (8925824909/10000000000) pt109.1 hd10.1 (by norm_num)) (imul_nx (-61115419/5000000000) (61115419/5000000000) pt109.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-4750812773/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4265213001/10000000000) := sin_encl2 _ (5955/1024) (iadd (-4750812773/10000000000) (-4265213001/10000000000) (imul_py (-4508841281/10000000000) (-4507184493/10000000000) pt109.2 hd10.1 (by norm_num)) (imul_px (-60492873/2500000000) (60492873/2500000000) pt109.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8800314249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9048055747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-4750812773/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4265213001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2409893879/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1331298531/5000000000) := imul_nn (2409893879/10000000000) (1331298531/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-43688599/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-583996799/5000000000) := imul_px (-43688599/312500000) (-583996799/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3814333229/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5806917203/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7340801793/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-5294093763/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp170 rp171 h1 h2
  have hx11r : (610359063790222451643/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (977629096406077922889/18841600000000000000) := imul_nn (610359063790222451643/11776000000000000000) (977629096406077922889/18841600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1641295/1048576) (1700017/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3263/2048) (29361/1048576) (by norm_num) hx11
  have hc11r : (-126143171/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (553907/100000000) := cos_encl2 _ (3263/2048) (isub (-126143171/2500000000) (553907/100000000) (imul_py (-14039689/625000000) (-2806837/125000000) pt112.1 hd11.1 (by norm_num)) (imul_px (-13996883/500000000) (13996883/500000000) pt112.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (312102107/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000753321/2000000000) := sin_encl2 _ (3263/2048) (iadd (312102107/312500000) (2000753321/2000000000) (imul_nn (624597337/625000000) (9997476637/10000000000) pt112.2 hd11.1 (by norm_num)) (imul_nx (-393123/625000000) (393123/625000000) pt112.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-126143171/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (553907/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (312102107/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000753321/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-70575523/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (7747601/5000000000) := imul_px (-70575523/5000000000) (7747601/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (259216763/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (559698199/2000000000) := imul_nn (259216763/1000000000) (559698199/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (3673182183/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1164482481/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4748634163/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-155975173/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp172 rp173 h1 h2
  have hx12r : (1265013792366948244977/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1013103895838881042779/18841600000000000000) := imul_nn (1265013792366948244977/23552000000000000000) (1013103895838881042779/18841600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3613429/1048576) (3674379/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (7117/2048) (30475/1048576) (by norm_num) hx12
  have hc12r : (-9544148107/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4674938251/5000000000) := cos_encl2 _ (7117/2048) (isub (-9544148107/10000000000) (-4674938251/5000000000) (imul_py (-9449007631/10000000000) (-4722508489/5000000000) pt115.1 hd12.1 (by norm_num)) (imul_nx (-23785119/2500000000) (23785119/2500000000) pt115.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1774093877/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1498783971/5000000000) := sin_encl2 _ (7117/2048) (iadd (-1774093877/5000000000) (-1498783971/5000000000) (imul_py (-3273569121/10000000000) (-130887463/400000000) pt115.2 hd12.1 (by norm_num)) (imul_nx (-274618633/10000000000) (274618633/10000000000) pt115.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9544148107/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4674938251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1774093877/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1498783971/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1274654147/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1155410171/5000000000) := imul_px (-1274654147/5000000000) (-1155410171/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-947745611/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-92606049/1250000000) := imul_px (-947745611/10000000000) (-92606049/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (1123873889/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3511592063/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2848189887/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-80911279/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp174 rp175 h1 h2
  have hx13r : (1305761853946684278321/23552000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (104573754788550509829/1884160000000000000) := imul_nn (1305761853946684278321/23552000000000000000) (104573754788550509829/1884160000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5427487/1048576) (5490401/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5331/1024) (31457/1048576) (by norm_num) hx13
  have hc13r : (279516277/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (312671819/625000000) := cos_encl2 _ (5331/1024) (isub (279516277/625000000) (312671819/625000000) (imul_nn (296027413/625000000) (296160683/625000000) pt118.1 hd13.1 (by norm_num)) (imul_nx (-515973/19531250) (515973/19531250) pt118.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-13981521/15625000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346395963/400000000) := sin_encl2 _ (5331/1024) (iadd (-13981521/15625000) (-346395963/400000000) (imul_py (-8806017577/10000000000) (-4401027469/5000000000) pt118.2 hd13.1 (by norm_num)) (imul_px (-142155863/10000000000) (142155863/10000000000) pt118.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (279516277/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (312671819/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-13981521/15625000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-346395963/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (52832811/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (640319339/5000000000) := imul_nn (52832811/500000000) (640319339/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-572653993/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1023032577/5000000000) := imul_px (-572653993/2500000000) (-1023032577/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (2180530109/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (4792230741/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-3993497873/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-2641258157/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp176 rp177 h1 h2
  have hx14r : (16793608328784105141/294400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (134493948807061752357/2355200000000000000) := imul_nn (16793608328784105141/294400000000000000) (134493948807061752357/2355200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (518869/1048576) (583979/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1077/2048) (32555/1048576) (by norm_num) hx14
  have hc14r : (4244407771/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2201169471/2500000000) := cos_encl2 _ (1077/2048) (isub (4244407771/5000000000) (2201169471/2500000000) (imul_nn (8644662543/10000000000) (8648830883/10000000000) pt121.1 hd14.1 (by norm_num)) (imul_px (-155847001/10000000000) (155847001/10000000000) pt121.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (4748795109/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (5288252603/10000000000) := sin_encl2 _ (1077/2048) (iadd (4748795109/10000000000) (5288252603/10000000000) (imul_nn (1003462843/2000000000) (5019733497/10000000000) pt121.2 hd14.1 (by norm_num)) (imul_px (-134259553/5000000000) (134259553/5000000000) pt121.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4244407771/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2201169471/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (4748795109/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (5288252603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1923755267/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (67714741/312500000) := imul_nn (1923755267/10000000000) (67714741/312500000) hp14 hc14 (by norm_num)
  have hi14 : (538091537/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (650731641/5000000000) := imul_nn (538091537/5000000000) (650731641/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (64129459/156250000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6959102453/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-13497681/19531250) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-497631629/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp178 rp179 h1 h2
  have hx15r : (1378611488326433939409/23552000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (4312813246641948477/73600000000000000) := imul_nn (1378611488326433939409/23552000000000000000) (4312813246641948477/73600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (520567/262144) (537225/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (1033/512) (8329/262144) (by norm_num) hx15
  have hc15r : (-2303596757/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2015967481/5000000000) := cos_encl2 _ (1033/512) (isub (-2303596757/5000000000) (-2015967481/5000000000) (imul_py (-4320654663/10000000000) (-4318473813/10000000000) pt124.1 hd15.1 (by norm_num)) (imul_px (-286538851/10000000000) (286538851/10000000000) pt124.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (8876591903/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9155700931/10000000000) := sin_encl2 _ (1033/512) (iadd (8876591903/10000000000) (9155700931/10000000000) (imul_nn (4506935197/5000000000) (225460561/250000000) pt124.2 hd15.1 (by norm_num)) (imul_nx (-137278491/10000000000) (137278491/10000000000) pt124.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-2303596757/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2015967481/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (8876591903/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9155700931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-1093045541/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-439472729/5000000000) := imul_px (-1093045541/10000000000) (-439472729/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (193506101/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2172167947/10000000000) := imul_nn (193506101/1000000000) (2172167947/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (602247967/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1216031399/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-2487875831/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-361777017/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp180 rp181 h1 h2
  have hx16r : (705733347064313723259/11776000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (282598184955922581807/4710400000000000000) := imul_nn (705733347064313723259/11776000000000000000) (282598184955922581807/4710400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3545369/1048576) (3613415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (6991/2048) (34023/1048576) (by norm_num) hx16
  have hc16r : (-485978503/500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-596260539/625000000) := cos_encl2 _ (6991/2048) (isub (-485978503/500000000) (-596260539/625000000) (imul_py (-9632404589/10000000000) (-1925466819/2000000000) pt127.1 hd16.1 (by norm_num)) (imul_nx (-87165471/10000000000) (87165471/10000000000) pt127.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-1499474081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186225723/5000000000) := sin_encl2 _ (6991/2048) (iadd (-1499474081/5000000000) (-1186225723/5000000000) (imul_py (-1343203433/5000000000) (-1342496371/5000000000) pt127.2 hd16.1 (by norm_num)) (imul_nx (-19533831/625000000) (19533831/625000000) pt127.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-485978503/500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-596260539/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-1499474081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1186225723/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-1114111289/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2005572149/10000000000) := imul_px (-1114111289/5000000000) (-2005572149/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-42969519/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-62343271/1250000000) := imul_px (-42969519/625000000) (-62343271/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (783017257/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2037292423/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-2831631983/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-2307631253/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1909961647/10000000000) (-342570049/10000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-61272124149/5000000000) (-49879696443/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-1114111289/312500000) (-2005572149/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-160105771193/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-20577855219/2500000000) := iadd (-160105771193/10000000000) (-20577855219/2500000000) (iadd (-24890841989/2000000000) (-12555566623/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1692500179/1000000000) (1102096203/125000000) hT hS16 (by norm_num)
  have f2 := imul_nx (1009588673/10000000000) (530930997/2000000000) hM hI16 (by norm_num)
  have f3 := icmul (-42969519/39062500) (-62343271/78125000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (22250285493/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (98158304431/10000000000) := isub (22250285493/10000000000) (98158304431/10000000000) (isub (2854069361/2000000000) (87158107567/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (175487563/2000000000) (522239667/5000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-14876699903/10000000000) (-2156090357/2000000000) hT hi16 (by norm_num)
  have hY := iadd (-1749907761/1250000000) (-9735972451/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9643056107/2000000000) (-43350656591/10000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (27275181/1250000000) (322271393/10000000000) hM hi16 (by norm_num)
  have hYI := isub (-6067193991/1250000000) (-43568858039/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-585607681803/1250000000) (-4674452723789/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (13509441873/10000000000) (5409612241/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (117186902433/1250000000) (208778281351/2000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-58112109/312500000) (-168444559/2500000000) hwi hi16 (by norm_num)
  have hZ := iadd (116954453997/1250000000) (1043217628519/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6026910067/10000000000) (-677354009/2500000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (58284134587/2500000000) (161044994623/5000000000) hw hi16 (by norm_num)
  have hZI := isub (-328116899313/10000000000) (-14740372149/625000000) g3 g4 (by norm_num)
  have hPR2 : (-150364682719/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-69878364683/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5290721541/1250000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (2423974321/200000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (69878364683/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (69878364683/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (5290721541/1250000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (17/32) (9/16) (2038515/94208) (961549/4194304) (69878364683/10000000000) (5290721541/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (2038515/94208) ≤ t) (h4 : t ≤ (1020357/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2038515/94208) ≤ t ∧ t ≤ (1020357/47104) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp152 rp153 h1 h2
  have hx2r : (141299092477725842421/9420800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (353628788857755448869/23552000000000000000) := imul_nn (141299092477725842421/9420800000000000000) (353628788857755448869/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2550407/1048576) (2567545/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2499/1024) (8569/1048576) (by norm_num) hx2
  have hc2r : (-384682151/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-379397559/500000000) := cos_encl2 _ (2499/1024) (isub (-384682151/500000000) (-379397559/500000000) (imul_py (-764092467/1000000000) (-764066953/1000000000) pt136.1 hd2.1 (by norm_num)) (imul_px (-1054367/200000000) (1054367/200000000) pt136.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3194205027/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1628377319/2500000000) := sin_encl2 _ (2499/1024) (iadd (3194205027/5000000000) (1628377319/2500000000) (imul_nn (161271299/250000000) (645106737/1000000000) pt136.2 hd2.1 (by norm_num)) (imul_nx (-31220953/5000000000) (31220953/5000000000) pt136.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-384682151/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-379397559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3194205027/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1628377319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2661827723/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5138011169/10000000000) := imul_px (-2661827723/5000000000) (-5138011169/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (865153753/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (901411179/2000000000) := imul_nn (865153753/2000000000) (901411179/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (2338172277/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4861988831/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (865153753/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (901411179/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp154 rp155 h1 h2
  have hx3r : (223953762963237236067/9420800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1120976739029433812643/47104000000000000000) := imul_nn (223953762963237236067/9420800000000000000) (1120976739029433812643/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5161833/1048576) (5188759/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2527/512) (13463/1048576) (by norm_num) hx3
  have hc3r : (1043855617/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (18268067/78125000) := cos_encl2 _ (2527/512) (isub (1043855617/5000000000) (18268067/78125000) (imul_nn (1106460349/5000000000) (276637889/1250000000) pt137.1 hd3.1 (by norm_num)) (imul_nx (-15651183/1250000000) (15651183/1250000000) pt137.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4890224559/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861407923/5000000000) := sin_encl2 _ (2527/512) (iadd (-4890224559/5000000000) (-4861407923/5000000000) (imul_py (-609502149/625000000) (-487561529/500000000) pt137.2 hd3.1 (by norm_num)) (imul_px (-14207367/5000000000) (14207367/5000000000) pt137.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1043855617/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (18268067/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4890224559/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4861407923/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (225071039/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1304463777/10000000000) := imul_nn (225071039/2000000000) (1304463777/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5456174559/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2620482457/5000000000) := imul_px (-5456174559/10000000000) (-2620482457/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (5801699749/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (48175411/78125000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-565202897/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-733909019/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp156 rp157 h1 h2
  have hx4r : (282598184955641266737/9420800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70725757771505785923/2355200000000000000) := imul_nn (282598184955641266737/9420800000000000000) (70725757771505785923/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2550407/524288) (2567545/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2499/512) (8569/524288) (by norm_num) hx4
  have hc4r : (1515395229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (57433523/312500000) := cos_encl2 _ (2499/512) (isub (1515395229/10000000000) (57433523/312500000) (imul_nn (335304401/2000000000) (41918649/250000000) pt138.1 hd4.1 (by norm_num)) (imul_nx (-20140847/1250000000) (20140847/1250000000) pt138.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-617864301/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9829702371/10000000000) := sin_encl2 _ (2499/512) (iadd (-617864301/625000000) (-9829702371/10000000000) (imul_py (-9858423961/10000000000) (-4928553613/5000000000) pt138.2 hd4.1 (by norm_num)) (imul_px (-5480971/2000000000) (5480971/2000000000) pt138.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1515395229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (57433523/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-617864301/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9829702371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (347405777/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (879976751/10000000000) := imul_nn (347405777/5000000000) (879976751/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4733352503/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4506936971/10000000000) := imul_px (-4733352503/10000000000) (-4506936971/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (6496511303/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7046429359/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5863758297/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-524084599/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp158 rp159 h1 h2
  have hx5r : (656172665212739485401/18841600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (164220124001842909143/4710400000000000000) := imul_nn (656172665212739485401/18841600000000000000) (164220124001842909143/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3575445/1048576) (3615083/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3511/1024) (19819/1048576) (by norm_num) hx5
  have hc5r : (-9644164601/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9535400879/10000000000) := cos_encl2 _ (3511/1024) (isub (-9644164601/10000000000) (-9535400879/10000000000) (imul_py (-1198829911/1250000000) (-599307887/625000000) pt139.1 hd5.1 (by norm_num)) (imul_nx (-53525313/10000000000) (53525313/10000000000) pt139.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-753291997/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2650119271/10000000000) := sin_encl2 _ (3511/1024) (iadd (-753291997/2500000000) (-2650119271/10000000000) (imul_py (-2831896549/10000000000) (-283139071/1000000000) pt139.2 hd5.1 (by norm_num)) (imul_nx (-181271439/10000000000) (181271439/10000000000) pt139.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9644164601/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9535400879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-753291997/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2650119271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2050722681/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-771255261/2000000000) := imul_px (-2050722681/5000000000) (-771255261/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-320358071/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1071752753/10000000000) := imul_px (-320358071/2500000000) (-1071752753/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2395065941/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1595076527/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7145190581/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6312598743/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp160 rp161 h1 h2
  have hx6r : (730505710882304913063/18841600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (365646863348807726673/9420800000000000000) := imul_nn (730505710882304913063/18841600000000000000) (365646863348807726673/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (561921/524288) (583935/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1119/1024) (11007/524288) (by norm_num) hx6
  have hc6r : (2206411699/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196663637/2500000000) := cos_encl2 _ (1119/1024) (isub (2206411699/5000000000) (1196663637/2500000000) (imul_nn (1149808019/2500000000) (460024587/1000000000) pt140.1 hd6.1 (by norm_num)) (imul_px (-93204339/5000000000) (93204339/5000000000) pt140.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8780526601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (70122189/78125000) := sin_encl2 _ (1119/1024) (iadd (8780526601/10000000000) (70122189/78125000) (imul_nn (8877105021/10000000000) (2219765443/2500000000) pt140.2 hd6.1 (by norm_num)) (imul_px (-4828921/500000000) (4828921/500000000) pt140.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2206411699/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1196663637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8780526601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (70122189/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1610669009/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (369546771/2000000000) := imul_nn (1610669009/10000000000) (369546771/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (640973853/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (5543611/16000000) := imul_nn (640973853/2000000000) (5543611/16000000) hp6 hs6 (by norm_num)
  have hS6 : (80114699/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5037886909/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-985080329/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-711960467/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp162 rp163 h1 h2
  have hx7r : (793353405499917481437/18841600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (496380760490135286207/11776000000000000000) := imul_nn (793353405499917481437/18841600000000000000) (496380760490135286207/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4621453/1048576) (4669299/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (9073/2048) (23923/1048576) (by norm_num) hx7
  have hc7r : (-600788419/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1282486339/5000000000) := cos_encl2 _ (9073/2048) (isub (-600788419/2000000000) (-1282486339/5000000000) (imul_py (-2784819771/10000000000) (-1392047501/5000000000) pt141.1 hd7.1 (by norm_num)) (imul_nx (-54780581/2500000000) (54780581/2500000000) pt141.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9667949519/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9538379969/10000000000) := sin_encl2 _ (9073/2048) (iadd (-9667949519/10000000000) (-9538379969/10000000000) (imul_py (-192088291/200000000) (-4800957469/5000000000) pt141.2 hd7.1 (by norm_num)) (imul_nx (-63534969/10000000000) (63534969/10000000000) pt141.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-600788419/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1282486339/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9667949519/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9538379969/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-534199381/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-107306231/1250000000) := imul_px (-534199381/5000000000) (-107306231/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (-859639181/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-319232283/1000000000) := imul_px (-859639181/2500000000) (-319232283/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (734334047/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4179437061/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-184471951/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3020082349/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp164 rp165 h1 h2
  have hx8r : (847794554867112974403/18841600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2121772733144721559539/47104000000000000000) := imul_nn (847794554867112974403/18841600000000000000) (2121772733144721559539/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1062823/1048576) (1114201/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1063/1024) (25689/1048576) (by norm_num) hx8
  have hc8r : (608266751/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (528974237/1000000000) := cos_encl2 _ (1063/1024) (isub (608266751/1250000000) (528974237/1000000000) (imul_nn (1269294033/2500000000) (2539350123/5000000000) pt142.1 hd8.1 (by norm_num)) (imul_px (-52760531/2500000000) (52760531/2500000000) pt142.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4243664591/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (218468997/250000000) := sin_encl2 _ (1063/1024) (iadd (4243664591/5000000000) (218468997/250000000) (imul_nn (8611751953/10000000000) (8614337109/10000000000) pt142.2 hd8.1 (by norm_num)) (imul_px (-124422771/10000000000) (124422771/10000000000) pt142.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (608266751/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (528974237/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4243664591/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (218468997/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (755380499/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (87627047/500000000) := imul_nn (755380499/5000000000) (87627047/500000000) hp8 hc8 (by norm_num)
  have hi8 : (329376613/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2895232581/10000000000) := imul_nn (329376613/1250000000) (2895232581/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2224048593/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5931978001/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-296491571/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3144932117/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp166 rp167 h1 h2
  have hx9r : (223953762963331823163/4710400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2241953478057962568627/47104000000000000000) := imul_nn (223953762963331823163/4710400000000000000) (2241953478057962568627/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (933817/262144) (947271/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (1837/512) (6727/262144) (by norm_num) hx9
  have hc9r : (-4565637097/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4453389709/5000000000) := cos_encl2 _ (1837/512) (isub (-4565637097/5000000000) (-4453389709/5000000000) (imul_py (-9020511833/10000000000) (-9017541779/10000000000) pt143.1 hd9.1 (by norm_num)) (imul_nx (-110762361/10000000000) (110762361/10000000000) pt143.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-284235649/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2041695029/5000000000) := sin_encl2 _ (1837/512) (iadd (-284235649/625000000) (-2041695029/5000000000) (imul_py (-4316290803/10000000000) (-4314869639/10000000000) pt143.2 hd9.1 (by norm_num)) (imul_nx (-231479581/10000000000) (231479581/10000000000) pt143.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4565637097/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4453389709/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-284235649/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2041695029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1420889231/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-517593751/2000000000) := imul_px (-1420889231/5000000000) (-517593751/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-44229027/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1186476659/10000000000) := imul_px (-44229027/312500000) (-1186476659/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (401579681/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1672004623/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3079597/5000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-541426097/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp168 rp169 h1 h2
  have hx10r : (93877085016856992633/1884160000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51075191689848607671/1024000000000000000) := imul_nn (93877085016856992633/1884160000000000000) (51075191689848607671/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (1531463/262144) (1545657/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (3005/512) (7097/262144) (by norm_num) hx10
  have hc10r : (452136861/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9263929279/10000000000) := cos_encl2 _ (3005/512) (isub (452136861/500000000) (9263929279/10000000000) (imul_nn (366066229/400000000) (4577505387/5000000000) pt144.1 hd10.1 (by norm_num)) (imul_nx (-21783701/2000000000) (21783701/2000000000) pt144.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1067751987/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886914037/5000000000) := sin_encl2 _ (3005/512) (iadd (-1067751987/2500000000) (-1886914037/5000000000) (imul_py (-4023155197/10000000000) (-160867233/400000000) pt144.2 hd10.1 (by norm_num)) (imul_px (-247852751/10000000000) (247852751/10000000000) pt144.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (452136861/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9263929279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1067751987/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1886914037/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2476279421/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2726122779/10000000000) := imul_nn (2476279421/10000000000) (2726122779/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1256841639/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-516715933/5000000000) := imul_px (-1256841639/10000000000) (-516715933/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (816519629/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (242805281/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7416035639/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2682420321/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp170 rp171 h1 h2
  have hx11r : (488814548202666117051/9420800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2446709226867637596891/47104000000000000000) := imul_nn (488814548202666117051/9420800000000000000) (2446709226867637596891/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (53125/32768) (54971/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (1689/1024) (923/32768) (by norm_num) hx11
  have hc11r : (-533087477/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-20169959/400000000) := cos_encl2 _ (1689/1024) (isub (-533087477/5000000000) (-20169959/400000000) (imul_py (-785367747/10000000000) (-392528091/5000000000) pt145.1 hd11.1 (by norm_num)) (imul_px (-280807207/10000000000) (280807207/10000000000) pt145.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4971517649/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497808549/2500000000) := sin_encl2 _ (1689/1024) (iadd (4971517649/5000000000) (2497808549/2500000000) (imul_nn (9965157321/10000000000) (9969112173/10000000000) pt145.2 hd11.1 (by norm_num)) (imul_nx (-22122023/10000000000) (22122023/10000000000) pt145.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-533087477/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-20169959/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4971517649/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2497808549/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-3728197/125000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-65438213/5000000000) := imul_px (-3728197/125000000) (-65438213/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (322585913/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (698746283/2500000000) := imul_nn (322585913/1250000000) (698746283/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (756868477/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5939255599/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-967069667/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-256985551/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp172 rp173 h1 h2
  have hx12r : (1013103895838134946289/18841600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2535491894458645494801/47104000000000000000) := imul_nn (1013103895838134946289/18841600000000000000) (2535491894458645494801/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3674249/1048576) (3735415/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1809/512) (30583/1048576) (by norm_num) hx12
  have hc12r : (-9354276677/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456385177/500000000) := cos_encl2 _ (1809/512) (isub (-9354276677/10000000000) (-456385177/500000000) (imul_py (-4621477891/5000000000) (-1847804887/2000000000) pt146.1 hd12.1 (by norm_num)) (imul_nx (-22264179/2000000000) (22264179/2000000000) pt146.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1021589177/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-886392277/2500000000) := sin_encl2 _ (1809/512) (iadd (-1021589177/2500000000) (-886392277/2500000000) (imul_py (-3816774611/10000000000) (-763030241/2000000000) pt146.2 hd12.1 (by norm_num)) (imul_nx (-269582097/10000000000) (269582097/10000000000) pt146.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9354276677/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-456385177/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1021589177/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-886392277/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-624648079/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2255910333/10000000000) := imul_px (-624648079/2500000000) (-2255910333/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1091494279/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-13691981/156250000) := imul_px (-1091494279/10000000000) (-13691981/156250000) hp12 hs12 (by norm_num)
  have hS12 : (1285750069/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1841672633/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2963421307/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1723071147/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp174 rp175 h1 h2
  have hx13r : (1045737547884758594097/18841600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (261716403153229268751/4710400000000000000) := imul_nn (1045737547884758594097/18841600000000000000) (261716403153229268751/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5490383/1048576) (5553457/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (10785/2048) (31537/1048576) (by norm_num) hx13
  have hc13r : (1250097479/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3446503/6250000) := cos_encl2 _ (10785/2048) (isub (1250097479/2500000000) (3446503/6250000) (imul_nn (5256208171/10000000000) (1051717309/2000000000) pt147.1 hd13.1 (by norm_num)) (imul_nx (-51163651/2000000000) (51163651/2000000000) pt147.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-270746159/312500000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4171857653/5000000000) := sin_encl2 _ (10785/2048) (iadd (-270746159/312500000) (-4171857653/5000000000) (imul_py (-8505719697/10000000000) (-8501872697/10000000000) pt147.2 hd13.1 (by norm_num)) (imul_px (-158157391/10000000000) (158157391/10000000000) pt147.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (1250097479/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3446503/6250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-270746159/312500000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4171857653/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (295359203/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1411615879/10000000000) := imul_nn (295359203/2500000000) (1411615879/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-443567961/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-7885443/40000000) := imul_px (-443567961/2000000000) (-7885443/40000000) hp13 hs13 (by norm_num)
  have hS13 : (2467186881/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1018992229/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-8144682419/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-1354375761/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp176 rp177 h1 h2
  have hx14r : (13449394880696838837/235520000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (336597577459393500783/5888000000000000000) := imul_nn (13449394880696838837/235520000000000000) (336597577459393500783/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (291731/524288) (324205/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (1203/2048) (16237/524288) (by norm_num) hx14
  have hc14r : (4074102743/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8495464921/10000000000) := cos_encl2 _ (1203/2048) (isub (4074102743/5000000000) (8495464921/10000000000) (imul_nn (207995983/250000000) (8323831087/10000000000) pt148.1 hd14.1 (by norm_num)) (imul_px (-85816917/5000000000) (85816917/5000000000) pt148.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (5281562897/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (22655439/39062500) := sin_encl2 _ (1203/2048) (iadd (5281562897/10000000000) (22655439/39062500) (imul_nn (5539348781/10000000000) (11084013/20000000) pt148.2 hd14.1 (by norm_num)) (imul_px (-64446471/2500000000) (64446471/2500000000) pt148.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4074102743/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (8495464921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (5281562897/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (22655439/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (923282709/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (104538649/500000000) := imul_nn (923282709/5000000000) (104538649/500000000) hp14 hc14 (by norm_num)
  have hi14 : (598460079/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (713677787/5000000000) := imul_nn (598460079/5000000000) (713677787/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (4313752299/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (57485873/80000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-6947762261/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-399014747/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp178 rp179 h1 h2
  have hx15r : (1104080191139591490513/18841600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (10793663980652187063/184000000000000000) := imul_nn (1104080191139591490513/18841600000000000000) (10793663980652187063/184000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (134305/65536) (138463/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (2131/1024) (2079/65536) (by norm_num) hx15
  have hc15r : (-1290212013/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-575593587/1250000000) := cos_encl2 _ (2131/1024) (isub (-1290212013/2500000000) (-575593587/1250000000) (imul_py (-976805427/2000000000) (-4881569613/10000000000) pt149.1 hd15.1 (by norm_num)) (imul_px (-276820917/10000000000) (276820917/10000000000) pt149.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (68534853/80000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8881119631/10000000000) := sin_encl2 _ (2131/1024) (iadd (68534853/80000000) (8881119631/10000000000) (imul_nn (1090224091/1250000000) (1090772941/1250000000) pt149.2 hd15.1 (by norm_num)) (imul_nx (-154936103/10000000000) (154936103/10000000000) pt149.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-1290212013/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-575593587/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (68534853/80000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (8881119631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-153049843/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1003816527/10000000000) := imul_px (-153049843/1250000000) (-1003816527/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (233442497/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (526756049/2500000000) := imul_nn (233442497/1250000000) (526756049/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (617870711/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3090958799/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1016044457/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-941561637/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-23182191/80000000) (-67579609/500000000) hM hS15 (by norm_num)
  have e2 := imul_px (-5502335651/500000000) (-40747866857/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-459149529/250000000) (-3011449581/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-26262093611/2000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-28578353471/5000000000) := iadd (-26262093611/2000000000) (-28578353471/5000000000) (iadd (-22588897379/2000000000) (-42099459037/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (66848819231/10000000000) (133911406559/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (12872913/156250000) (2381354197/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (700327491/250000000) (1580268147/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (16431051047/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (105074440487/10000000000) := isub (16431051047/5000000000) (105074440487/10000000000) (isub (32233732517/5000000000) (133087540127/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (43916973/1000000000) (35871057/625000000) hM hr15 (by norm_num)
  have u2 := imul_nn (20205334229/5000000000) (2282095881/500000000) hT hi15 (by norm_num)
  have hY := iadd (10212459547/2500000000) (11553963633/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-26522669609/10000000000) (-1357564543/625000000) hT hr15 (by norm_num)
  have v2 := imul_py (-123458449/1250000000) (-817048739/10000000000) hM hi15 (by norm_num)
  have hYI := isub (-2570562087/1000000000) (-2591670637/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4694968582007/10000000000) (-4684548954423/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6762015301/5000000000) (3384654833/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (470242766199/10000000000) (574851363493/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (1262833389/5000000000) (5705239703/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (472768432977/10000000000) (145139150799/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1657666851/5000000000) (-678782271/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-39569649607/400000000) (-874858244191/10000000000) hw hi15 (by norm_num)
  have hZI := isub (871542910489/10000000000) (987883675633/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-151791904027/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-74356311573/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (480706897/100000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (24683098713/2000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (74356311573/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (74356311573/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (480706897/100000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (17/32) (9/16) (1020357/47104) (1990177/8388608) (74356311573/10000000000) (480706897/100000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_H2_c2
end EM

#print axioms EM.RB2_H2_c2.tile0
#print axioms EM.RB2_H2_c2.tile1
#print axioms EM.RB2_H2_c2.tile2
#print axioms EM.RB2_H2_c2.tile3
#print axioms EM.RB2_H2_c2.tile4
#print axioms EM.RB2_H2_c2.tile5
#print axioms EM.RB2_H2_c2.tile6
#print axioms EM.RB2_H2_c2.tile7
