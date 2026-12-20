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
namespace RB2_H2_c3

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

theorem pt0 : ((-7743876119/10000000000) ≤ Real.cos (5031/2048) ∧ Real.cos (5031/2048) ≤ (-3871938059/5000000000)) ∧ ((1581778719/2500000000) ≤ Real.sin (5031/2048) ∧ Real.sin (5031/2048) ≤ (6327114877/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2459973417/10000000000) ≤ Real.cos (635/128) ∧ Real.cos (635/128) ≤ (1229986709/5000000000)) ∧ ((-969270503/1000000000) ≤ Real.sin (635/128) ∧ Real.sin (635/128) ≤ (-9692705029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((498380867/2500000000) ≤ Real.cos (5031/1024) ∧ Real.cos (5031/1024) ≤ (1993523469/10000000000)) ∧ ((-9799278759/10000000000) ≤ Real.sin (5031/1024) ∧ Real.sin (5031/1024) ≤ (-4899639379/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-947741391/1000000000) ≤ Real.cos (7099/2048) ∧ Real.cos (7099/2048) ≤ (-9477413909/10000000000)) ∧ ((-638079167/2000000000) ≤ Real.sin (7099/2048) ∧ Real.sin (7099/2048) ≤ (-1595197917/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1056968587/2500000000) ≤ Real.cos (2323/2048) ∧ Real.cos (2323/2048) ≤ (4227874349/10000000000)) ∧ ((906228881/1000000000) ≤ Real.sin (2323/2048) ∧ Real.sin (2323/2048) ≤ (9062288811/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-146622557/625000000) ≤ Real.cos (4583/1024) ∧ Real.cos (4583/1024) ≤ (-2345960911/10000000000)) ∧ ((-9720929349/10000000000) ≤ Real.sin (4583/1024) ∧ Real.sin (4583/1024) ≤ (-2430232337/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((931302809/2000000000) ≤ Real.cos (2225/2048) ∧ Real.cos (2225/2048) ≤ (2328257023/5000000000)) ∧ ((8849682307/10000000000) ≤ Real.sin (2225/2048) ∧ Real.sin (2225/2048) ≤ (2212420577/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-4393730829/5000000000) ≤ Real.cos (7453/2048) ∧ Real.cos (7453/2048) ≤ (-8787461657/10000000000)) ∧ ((-4772894051/10000000000) ≤ Real.sin (7453/2048) ∧ Real.sin (7453/2048) ≤ (-95457881/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9357792019/10000000000) ≤ Real.cos (6065/1024) ∧ Real.cos (6065/1024) ≤ (467889601/500000000)) ∧ ((-3525865643/10000000000) ≤ Real.sin (6065/1024) ∧ Real.sin (6065/1024) ≤ (-1762932821/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1338786093/10000000000) ≤ Real.cos (873/512) ∧ Real.cos (873/512) ≤ (-334696523/2500000000)) ∧ ((4954988693/5000000000) ≤ Real.sin (873/512) ∧ Real.sin (873/512) ≤ (9909977387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2251956939/2500000000) ≤ Real.cos (3677/1024) ∧ Real.cos (3677/1024) ≤ (-1801565551/2000000000)) ∧ ((-2171349761/5000000000) ≤ Real.sin (3677/1024) ∧ Real.sin (3677/1024) ≤ (-4342699521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((2877823847/5000000000) ≤ Real.cos (10907/2048) ∧ Real.cos (10907/2048) ≤ (1151129539/2000000000)) ∧ ((-8177561961/10000000000) ≤ Real.sin (10907/2048) ∧ Real.sin (10907/2048) ≤ (-204439049/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 17 32 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 16 32 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((497958401/625000000) ≤ Real.cos (1329/2048) ∧ Real.cos (1329/2048) ≤ (7967334417/10000000000)) ∧ ((1208661777/2000000000) ≤ Real.sin (1329/2048) ∧ Real.sin (1329/2048) ≤ (3021654443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 17 32 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 16 32 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-542362551/1000000000) ≤ Real.cos (4391/2048) ∧ Real.cos (4391/2048) ≤ (-5423625509/10000000000)) ∧ ((840144549/1000000000) ≤ Real.sin (4391/2048) ∧ Real.sin (4391/2048) ≤ (8401445491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 17 32 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 16 32 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-184104849/200000000) ≤ Real.cos (907/256) ∧ Real.cos (907/256) ≤ (-9205242449/10000000000)) ∧ ((-195342721/500000000) ≤ Real.sin (907/256) ∧ Real.sin (907/256) ≤ (-3906854419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 17 32 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 16 32 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-7844817009/10000000000) ≤ Real.cos (633/256) ∧ Real.cos (633/256) ≤ (-490301063/625000000)) ∧ ((310075983/500000000) ≤ Real.sin (633/256) ∧ Real.sin (633/256) ≤ (6201519661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((1354979163/5000000000) ≤ Real.cos (10213/2048) ∧ Real.cos (10213/2048) ≤ (2709958327/10000000000)) ∧ ((-9625805207/10000000000) ≤ Real.sin (10213/2048) ∧ Real.sin (10213/2048) ≤ (-4812902603/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((115411539/500000000) ≤ Real.cos (633/128) ∧ Real.cos (633/128) ≤ (2308230781/10000000000)) ∧ ((-9729957383/10000000000) ≤ Real.sin (633/128) ∧ Real.sin (633/128) ≤ (-4864978691/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-9350792993/10000000000) ≤ Real.cos (897/256) ∧ Real.cos (897/256) ≤ (-292212281/312500000)) ∧ ((-3544385761/10000000000) ≤ Real.sin (897/256) ∧ Real.sin (897/256) ≤ (-22152411/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((960928449/2500000000) ≤ Real.cos (2409/2048) ∧ Real.cos (2409/2048) ≤ (3843713797/10000000000)) ∧ ((9231785539/10000000000) ≤ Real.sin (2409/2048) ∧ Real.sin (2409/2048) ≤ (461589277/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-47556633/250000000) ≤ Real.cos (9259/2048) ∧ Real.cos (9259/2048) ≤ (-1902265319/10000000000)) ∧ ((-2454350559/2500000000) ≤ Real.sin (9259/2048) ∧ Real.sin (9259/2048) ≤ (-1963480447/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((4223448899/10000000000) ≤ Real.cos (581/512) ∧ Real.cos (581/512) ≤ (42234489/100000000)) ∧ ((4532176061/5000000000) ≤ Real.sin (581/512) ∧ Real.sin (581/512) ≤ (9064352123/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-853131813/1000000000) ≤ Real.cos (3779/1024) ∧ Real.cos (3779/1024) ≤ (-8531318129/10000000000)) ∧ ((-2608477093/5000000000) ≤ Real.sin (3779/1024) ∧ Real.sin (3779/1024) ≤ (-1043390837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((2383395947/2500000000) ≤ Real.cos (765/128) ∧ Real.cos (765/128) ≤ (9533583789/10000000000)) ∧ ((-3018406889/10000000000) ≤ Real.sin (765/128) ∧ Real.sin (765/128) ≤ (-377300861/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-378570413/2000000000) ≤ Real.cos (3607/2048) ∧ Real.cos (3607/2048) ≤ (-59151627/312500000)) ∧ ((981922151/1000000000) ≤ Real.sin (3607/2048) ∧ Real.sin (3607/2048) ≤ (9819221511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-874043309/1000000000) ≤ Real.cos (7473/2048) ∧ Real.cos (7473/2048) ≤ (-8740433089/10000000000)) ∧ ((-971696031/2000000000) ≤ Real.sin (7473/2048) ∧ Real.sin (7473/2048) ≤ (-2429240077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((6236108073/10000000000) ≤ Real.cos (5515/1024) ∧ Real.cos (5515/1024) ≤ (3118054037/5000000000)) ∧ ((-3908674843/5000000000) ≤ Real.sin (5515/1024) ∧ Real.sin (5515/1024) ≤ (-1563469937/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((1516137967/2000000000) ≤ Real.cos (1455/2048) ∧ Real.cos (1455/2048) ≤ (1895172459/2500000000)) ∧ ((1630435939/2500000000) ≤ Real.sin (1455/2048) ∧ Real.sin (1455/2048) ≤ (6521743757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-2972819681/5000000000) ≤ Real.cos (4521/2048) ∧ Real.cos (4521/2048) ≤ (-5945639361/10000000000)) ∧ ((1608096671/2000000000) ≤ Real.sin (4521/2048) ∧ Real.sin (4521/2048) ≤ (2010120839/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-4467247083/5000000000) ≤ Real.cos (1847/512) ∧ Real.cos (1847/512) ≤ (-1786898833/2000000000)) ∧ ((-561454779/1250000000) ≤ Real.sin (1847/512) ∧ Real.sin (1847/512) ≤ (-4491638231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 18 32 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 17 32 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 18 32 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 17 32 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 18 32 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 17 32 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((-753598939/1000000000) ≤ Real.cos (4965/2048) ∧ Real.cos (4965/2048) ≤ (-7535989389/10000000000)) ∧ ((6573344957/10000000000) ≤ Real.sin (4965/2048) ∧ Real.sin (4965/2048) ≤ (3286672479/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((98000913/500000000) ≤ Real.cos (10055/2048) ∧ Real.cos (10055/2048) ≤ (1960018261/10000000000)) ∧ ((-4903017653/5000000000) ≤ Real.sin (10055/2048) ∧ Real.sin (10055/2048) ≤ (-1961207061/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((84586843/625000000) ≤ Real.cos (9929/2048) ∧ Real.cos (9929/2048) ≤ (1353389489/10000000000)) ∧ ((-4953996793/5000000000) ≤ Real.sin (9929/2048) ∧ Real.sin (9929/2048) ≤ (-1981598717/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-969030909/1000000000) ≤ Real.cos (6945/2048) ∧ Real.cos (6945/2048) ≤ (-9690309089/10000000000)) ∧ ((-2469394611/10000000000) ≤ Real.sin (6945/2048) ∧ Real.sin (6945/2048) ≤ (-246939461/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((4968932217/10000000000) ≤ Real.cos (269/256) ∧ Real.cos (269/256) ≤ (2484466109/5000000000)) ∧ ((4339058441/5000000000) ≤ Real.sin (269/256) ∧ Real.sin (269/256) ≤ (8678116883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((-321793709/1000000000) ≤ Real.cos (2245/512) ∧ Real.cos (2245/512) ≤ (-3217937089/10000000000)) ∧ ((-9468098061/10000000000) ≤ Real.sin (2245/512) ∧ Real.sin (2245/512) ≤ (-473404903/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((2746550987/5000000000) ≤ Real.cos (1013/1024) ∧ Real.cos (1013/1024) ≤ (219724079/400000000)) ∧ ((1044523147/1250000000) ≤ Real.sin (1013/1024) ∧ Real.sin (1013/1024) ≤ (8356185177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((-46149281/50000000) ≤ Real.cos (7243/2048) ∧ Real.cos (7243/2048) ≤ (-9229856199/10000000000)) ∧ ((-3848344389/10000000000) ≤ Real.sin (7243/2048) ∧ Real.sin (7243/2048) ≤ (-962086097/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((2231456227/2500000000) ≤ Real.cos (5955/1024) ∧ Real.cos (5955/1024) ≤ (8925824909/10000000000)) ∧ ((-4508841281/10000000000) ≤ Real.sin (5955/1024) ∧ Real.sin (5955/1024) ≤ (-14090129/31250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((-14039689/625000000) ≤ Real.cos (3263/2048) ∧ Real.cos (3263/2048) ≤ (-224635023/10000000000)) ∧ ((2499369159/2500000000) ≤ Real.sin (3263/2048) ∧ Real.sin (3263/2048) ≤ (9997476637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 19 32 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 18 32 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((-9449007631/10000000000) ≤ Real.cos (7117/2048) ∧ Real.cos (7117/2048) ≤ (-944900763/1000000000)) ∧ ((-3273569121/10000000000) ≤ Real.sin (7117/2048) ∧ Real.sin (7117/2048) ≤ (-20459807/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 19 32 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 18 32 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((4738570927/10000000000) ≤ Real.cos (5331/1024) ∧ Real.cos (5331/1024) ≤ (296160683/625000000)) ∧ ((-8806017577/10000000000) ≤ Real.sin (5331/1024) ∧ Real.sin (5331/1024) ≤ (-1100752197/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp122 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 19 32 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 18 32 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((4324415441/5000000000) ≤ Real.cos (1077/2048) ∧ Real.cos (1077/2048) ≤ (8648830883/10000000000)) ∧ ((627466687/1250000000) ≤ Real.sin (1077/2048) ∧ Real.sin (1077/2048) ≤ (5019733497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 19 32 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 18 32 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((-764092467/1000000000) ≤ Real.cos (2499/1024) ∧ Real.cos (2499/1024) ≤ (-7640924669/10000000000)) ∧ ((6451067369/10000000000) ≤ Real.sin (2499/1024) ∧ Real.sin (2499/1024) ≤ (645106737/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((2213103111/10000000000) ≤ Real.cos (2527/512) ∧ Real.cos (2527/512) ≤ (276637889/1250000000)) ∧ ((-609502149/625000000) ≤ Real.sin (2527/512) ∧ Real.sin (2527/512) ≤ (-9752034383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((1676745959/10000000000) ≤ Real.cos (2499/512) ∧ Real.cos (2499/512) ≤ (41918649/250000000)) ∧ ((-9858423961/10000000000) ≤ Real.sin (2499/512) ∧ Real.sin (2499/512) ≤ (-246460599/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-1198829911/1250000000) ≤ Real.cos (3511/1024) ∧ Real.cos (3511/1024) ≤ (-9590639287/10000000000)) ∧ ((-2831896549/10000000000) ≤ Real.sin (3511/1024) ∧ Real.sin (3511/1024) ≤ (-707974137/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((4600245869/10000000000) ≤ Real.cos (1119/1024) ∧ Real.cos (1119/1024) ≤ (460024587/1000000000)) ∧ ((8879061771/10000000000) ≤ Real.sin (1119/1024) ∧ Real.sin (1119/1024) ≤ (2219765443/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((1015740049/2000000000) ≤ Real.cos (1063/1024) ∧ Real.cos (1063/1024) ≤ (2539350123/5000000000)) ∧ ((2153584277/2500000000) ≤ Real.sin (1063/1024) ∧ Real.sin (1063/1024) ≤ (8614337109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-9020511833/10000000000) ≤ Real.cos (1837/512) ∧ Real.cos (1837/512) ≤ (-1127563979/1250000000)) ∧ ((-4316290803/10000000000) ≤ Real.sin (1837/512) ∧ Real.sin (1837/512) ≤ (-2158145401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((9155010773/10000000000) ≤ Real.cos (3005/512) ∧ Real.cos (3005/512) ≤ (4577505387/5000000000)) ∧ ((-4023155197/10000000000) ≤ Real.sin (3005/512) ∧ Real.sin (3005/512) ≤ (-1005788799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-785367747/10000000000) ≤ Real.cos (1689/1024) ∧ Real.cos (1689/1024) ≤ (-392683873/5000000000)) ∧ ((2492278043/2500000000) ≤ Real.sin (1689/1024) ∧ Real.sin (1689/1024) ≤ (9969112173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-4621477891/5000000000) ≤ Real.cos (1809/512) ∧ Real.cos (1809/512) ≤ (-9242955781/10000000000)) ∧ ((-3816774611/10000000000) ≤ Real.sin (1809/512) ∧ Real.sin (1809/512) ≤ (-381677461/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((328661659/625000000) ≤ Real.cos (10785/2048) ∧ Real.cos (10785/2048) ≤ (1051717309/2000000000)) ∧ ((-8505719697/10000000000) ≤ Real.sin (10785/2048) ∧ Real.sin (10785/2048) ≤ (-531607481/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((4161915543/5000000000) ≤ Real.cos (1203/2048) ∧ Real.cos (1203/2048) ≤ (8323831087/10000000000)) ∧ ((5542006499/10000000000) ≤ Real.sin (1203/2048) ∧ Real.sin (1203/2048) ≤ (11084013/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-3793556573/5000000000) ≤ Real.cos (4981/2048) ∧ Real.cos (4981/2048) ≤ (-1517422629/2000000000)) ∧ ((6514270037/10000000000) ≤ Real.sin (4981/2048) ∧ Real.sin (4981/2048) ≤ (3257135019/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((2089122971/10000000000) ≤ Real.cos (5041/1024) ∧ Real.cos (5041/1024) ≤ (522280743/2500000000)) ∧ ((-9779343803/10000000000) ≤ Real.sin (5041/1024) ∧ Real.sin (5041/1024) ≤ (-4889671901/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((1517683607/10000000000) ≤ Real.cos (9963/2048) ∧ Real.cos (9963/2048) ≤ (189710451/1250000000)) ∧ ((-9884160889/10000000000) ≤ Real.sin (9963/2048) ∧ Real.sin (9963/2048) ≤ (-1235520111/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-9642824849/10000000000) ≤ Real.cos (6983/2048) ∧ Real.cos (6983/2048) ≤ (-602676553/625000000)) ∧ ((-1324379943/5000000000) ≤ Real.sin (6983/2048) ∧ Real.sin (6983/2048) ≤ (-529751977/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((2392821923/5000000000) ≤ Real.cos (2195/2048) ∧ Real.cos (2195/2048) ≤ (4785643847/10000000000)) ∧ ((8780524641/10000000000) ≤ Real.sin (2195/2048) ∧ Real.sin (2195/2048) ≤ (4390262321/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((-3004480931/10000000000) ≤ Real.cos (4513/1024) ∧ Real.cos (4513/1024) ≤ (-300448093/1000000000)) ∧ ((-9537981671/10000000000) ≤ Real.sin (4513/1024) ∧ Real.sin (4513/1024) ≤ (-953798167/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((2643738411/5000000000) ≤ Real.cos (519/512) ∧ Real.cos (519/512) ≤ (5287476823/10000000000)) ∧ ((339511623/400000000) ≤ Real.sin (519/512) ∧ Real.sin (519/512) ≤ (530486911/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((-456458991/500000000) ≤ Real.cos (7295/2048) ∧ Real.cos (7295/2048) ≤ (-9129179819/10000000000)) ∧ ((-4081430611/10000000000) ≤ Real.sin (7295/2048) ∧ Real.sin (7295/2048) ≤ (-408143061/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((9043678869/10000000000) ≤ Real.cos (11965/2048) ∧ Real.cos (11965/2048) ≤ (904367887/1000000000)) ∧ ((-853507411/2000000000) ≤ Real.sin (11965/2048) ∧ Real.sin (11965/2048) ≤ (-2133768527/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((-251381093/5000000000) ≤ Real.cos (415/256) ∧ Real.cos (415/256) ≤ (-100552437/2000000000)) ∧ ((1248419189/1250000000) ≤ Real.sin (415/256) ∧ Real.sin (415/256) ≤ (9987353513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 20 32 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 19 32 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 20 32 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 19 32 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt172 : ((4998718987/10000000000) ≤ Real.cos (10723/2048) ∧ Real.cos (10723/2048) ≤ (1249679747/2500000000)) ∧ ((-1732198701/2000000000) ≤ Real.sin (10723/2048) ∧ Real.sin (10723/2048) ≤ (-270656047/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp173 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 20 32 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 19 32 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt175 : ((2122586951/2500000000) ≤ Real.cos (285/512) ∧ Real.cos (285/512) ≤ (1698069561/2000000000)) ∧ ((5283369583/10000000000) ≤ Real.sin (285/512) ∧ Real.sin (285/512) ≤ (330210599/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp176 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 20 32 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 19 32 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt178 : ((-1151164971/2500000000) ≤ Real.cos (4197/2048) ∧ Real.cos (4197/2048) ≤ (-4604659883/10000000000)) ∧ ((2219193369/2500000000) ≤ Real.sin (4197/2048) ∧ Real.sin (4197/2048) ≤ (8876773477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 20 32 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 19 32 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt181 : ((-4770422237/5000000000) ≤ Real.cos (7057/2048) ∧ Real.cos (7057/2048) ≤ (-9540844473/10000000000)) ∧ ((-1497688781/5000000000) ≤ Real.sin (7057/2048) ∧ Real.sin (7057/2048) ≤ (-2995377561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp182 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 16 (by norm_num) (5/8) 20 32 (1482909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((16:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3234253/16777216) :=
  rpow_hi 16 (by norm_num) (19/32) 19 32 (3234253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt184 : ((-3898064363/5000000000) ≤ Real.cos (631/256) ∧ Real.cos (631/256) ≤ (-311845149/400000000)) ∧ ((1252523483/2000000000) ≤ Real.sin (631/256) ∧ Real.sin (631/256) ≤ (782827177/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((161721289/625000000) ≤ Real.cos (10187/2048) ∧ Real.cos (10187/2048) ≤ (828013/3200000)) ∧ ((-9659432361/10000000000) ≤ Real.sin (10187/2048) ∧ Real.sin (10187/2048) ≤ (-241485809/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((2151156379/10000000000) ≤ Real.cos (10095/2048) ∧ Real.cos (10095/2048) ≤ (107557819/500000000)) ∧ ((-122073573/125000000) ≤ Real.sin (10095/2048) ∧ Real.sin (10095/2048) ≤ (-9765885839/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt187 : ((-9416589131/10000000000) ≤ Real.cos (7137/2048) ∧ Real.cos (7137/2048) ≤ (-941658913/1000000000)) ∧ ((-134627481/400000000) ≤ Real.sin (7137/2048) ∧ Real.sin (7137/2048) ≤ (-210355439/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((4036683797/10000000000) ≤ Real.cos (1183/1024) ∧ Real.cos (1183/1024) ≤ (2018341899/5000000000)) ∧ ((9149053717/10000000000) ≤ Real.sin (1183/1024) ∧ Real.sin (1183/1024) ≤ (4574526859/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt189 : ((-2127046347/10000000000) ≤ Real.cos (2303/512) ∧ Real.cos (2303/512) ≤ (-1063523173/5000000000)) ∧ ((-9771165429/10000000000) ≤ Real.sin (2303/512) ∧ Real.sin (2303/512) ≤ (-2442791357/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((443909113/1000000000) ≤ Real.cos (2275/2048) ∧ Real.cos (2275/2048) ≤ (4439091131/10000000000)) ∧ ((8960718159/10000000000) ≤ Real.sin (2275/2048) ∧ Real.sin (2275/2048) ≤ (112008977/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt191 : ((-8661015771/10000000000) ≤ Real.cos (3753/1024) ∧ Real.cos (3753/1024) ≤ (-866101577/1000000000)) ∧ ((-624835051/1250000000) ≤ Real.sin (3753/1024) ∧ Real.sin (3753/1024) ≤ (-4998680407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt192 : ((9449095119/10000000000) ≤ Real.cos (12185/2048) ∧ Real.cos (12185/2048) ≤ (118113689/125000000)) ∧ ((-3273316579/10000000000) ≤ Real.sin (12185/2048) ∧ Real.sin (12185/2048) ≤ (-1636658289/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt193 : ((-1618865391/10000000000) ≤ Real.cos (1775/1024) ∧ Real.cos (1775/1024) ≤ (-161886539/1000000000)) ∧ ((9868093779/10000000000) ≤ Real.sin (1775/1024) ∧ Real.sin (1775/1024) ≤ (493404689/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt194 : ((-4438376483/5000000000) ≤ Real.cos (3707/1024) ∧ Real.cos (3707/1024) ≤ (-1775350593/2000000000)) ∧ ((-184187977/400000000) ≤ Real.sin (3707/1024) ∧ Real.sin (3707/1024) ≤ (-143896857/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt195 : ((6000535523/10000000000) ≤ Real.cos (10969/2048) ∧ Real.cos (10969/2048) ≤ (1500133881/2500000000)) ∧ ((-799959833/1000000000) ≤ Real.sin (10969/2048) ∧ Real.sin (10969/2048) ≤ (-7999598329/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt196 : ((3888845893/5000000000) ≤ Real.cos (87/128) ∧ Real.cos (87/128) ≤ (7777691787/10000000000)) ∧ ((3142750009/5000000000) ≤ Real.sin (87/128) ∧ Real.sin (87/128) ≤ (6285500019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt197 : ((-1137499351/2000000000) ≤ Real.cos (557/256) ∧ Real.cos (557/256) ≤ (-2843748377/5000000000)) ∧ ((4112553363/5000000000) ≤ Real.sin (557/256) ∧ Real.sin (557/256) ≤ (8225106727/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 19 32 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 18 32 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((-9074580109/10000000000) ≤ Real.cos (3661/1024) ∧ Real.cos (3661/1024) ≤ (-2268645027/2500000000)) ∧ ((-1050356959/2500000000) ≤ Real.sin (3661/1024) ∧ Real.sin (3661/1024) ≤ (-840285567/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 19 32 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 18 32 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((884066239/5000000000) ≤ Real.cos (10015/2048) ∧ Real.cos (10015/2048) ≤ (1768132479/10000000000)) ∧ ((-4921222093/5000000000) ≤ Real.sin (10015/2048) ∧ Real.sin (10015/2048) ≤ (-1968488837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/32) 19 32 (3119899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 18 32 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1020357/47104) ≤ t) (h4 : t ≤ (2042913/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1020357/47104) ≤ t ∧ t ≤ (2042913/94208) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (353628788856826923999/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (708019693040537534721/47104000000000000000) := imul_nn (353628788856826923999/23552000000000000000) (708019693040537534721/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (641843/262144) (646093/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (5031/2048) (2125/262144) (by norm_num) hx2
  have hc2r : (-7795165179/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7692332629/10000000000) := cos_encl2 _ (5031/2048) (isub (-7795165179/10000000000) (-7692332629/10000000000) (imul_py (-7743876119/10000000000) (-7743621689/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2564453/500000000) (2564453/500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6264133341/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6389888531/10000000000) := sin_encl2 _ (5031/2048) (iadd (6264133341/10000000000) (6389888531/10000000000) (imul_nn (1265381399/2000000000) (6327114877/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-31386827/5000000000) (31386827/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7795165179/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7692332629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6264133341/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6389888531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5512015459/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-266137321/500000000) := imul_px (-5512015459/10000000000) (-266137321/500000000) hp2 hc2 (by norm_num)
  have hi2 : (108362427/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4518334577/10000000000) := imul_nn (108362427/250000000) (4518334577/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4487984541/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (233862679/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (108362427/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4518334577/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (560488369513787871273/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2244369326481650754087/94208000000000000000) := imul_nn (560488369513787871273/23552000000000000000) (2244369326481650754087/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5188221/1048576) (5215619/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (635/128) (13699/1048576) (by norm_num) hx3
  have hc3r : (116656713/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2586602643/10000000000) := cos_encl2 _ (635/128) (isub (116656713/500000000) (2586602643/10000000000) (imul_nn (491952697/2000000000) (1229986709/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-5065169/400000000) (5065169/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9724843069/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9659739823/10000000000) := sin_encl2 _ (635/128) (iadd (-9724843069/10000000000) (-9659739823/10000000000) (imul_py (-969270503/1000000000) (-4845938931/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-32138039/10000000000) (32138039/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (116656713/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2586602643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9724843069/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9659739823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1301574277/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (186672021/1250000000) := imul_nn (1301574277/10000000000) (186672021/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (-2807321201/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1077766427/2000000000) := imul_px (-2807321201/5000000000) (-1077766427/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (2894779409/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1542657437/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-640072661/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-435248779/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (707257577714128314003/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (141603938608016801607/4710400000000000000) := imul_nn (707257577714128314003/23552000000000000000) (141603938608016801607/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5134745/1048576) (5168743/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5031/1024) (16999/1048576) (by norm_num) hx4
  have hc4r : (1834400403/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (538096143/2500000000) := cos_encl2 _ (5031/1024) (isub (1834400403/10000000000) (538096143/2500000000) (imul_nn (996630753/5000000000) (1993523469/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-158861103/10000000000) (158861103/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1966319357/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4882836521/5000000000) := sin_encl2 _ (5031/1024) (iadd (-1966319357/2000000000) (-4882836521/5000000000) (imul_py (-9799278759/10000000000) (-2449497767/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-16159013/5000000000) (16159013/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1834400403/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (538096143/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1966319357/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4882836521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (219578411/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1076192543/10000000000) := imul_nn (219578411/2500000000) (1076192543/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-983159913/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-584477349/1250000000) := imul_px (-983159913/2000000000) (-584477349/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3333936231/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7246822291/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-6195944887/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-110926327/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1642201240016568980619/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (328794163400630272587/9420800000000000000) := imul_nn (1642201240016568980619/47104000000000000000) (328794163400630272587/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3614837/1048576) (3654539/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7099/2048) (19851/1048576) (by norm_num) hx5
  have hc5r : (-1907562507/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9415316943/10000000000) := cos_encl2 _ (7099/2048) (isub (-1907562507/2000000000) (-9415316943/10000000000) (imul_py (-947741391/1000000000) (-592232223/625000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-483189/80000000) (483189/80000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-842454111/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-301040351/1000000000) := sin_encl2 _ (7099/2048) (iadd (-842454111/2500000000) (-301040351/1000000000) (imul_py (-638079167/2000000000) (-3189824119/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-179420609/10000000000) (179420609/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1907562507/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9415316943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-842454111/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-301040351/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1066360273/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-125128713/312500000) := imul_px (-1066360273/2500000000) (-125128713/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-1507028313/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-320063929/2500000000) := imul_px (-1507028313/10000000000) (-320063929/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (240243137/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (129708139/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-19257433/25000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3413286033/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1828234316742177502197/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (732081742512182343357/18841600000000000000) := imul_nn (1828234316742177502197/47104000000000000000) (732081742512182343357/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1167187/1048576) (1211565/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2323/2048) (22189/1048576) (by norm_num) hx6
  have hc6r : (4035159931/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4419642163/10000000000) := cos_encl2 _ (2323/2048) (isub (4035159931/10000000000) (4419642163/10000000000) (imul_nn (845385549/2000000000) (4227874349/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-95883907/5000000000) (95883907/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4485396709/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2287938799/2500000000) := sin_encl2 _ (2323/2048) (iadd (4485396709/5000000000) (2287938799/2500000000) (imul_nn (9060259803/10000000000) (9062288811/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-17893277/2000000000) (17893277/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4035159931/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4419642163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4485396709/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2287938799/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (778821177/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1804311951/10000000000) := imul_nn (778821177/5000000000) (1804311951/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (173144163/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3736189641/10000000000) := imul_nn (173144163/500000000) (3736189641/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (990018431/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2523507713/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-212004497/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-123615297/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1985523041958678993303/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (993831285084714220563/23552000000000000000) := imul_nn (1985523041958678993303/47104000000000000000) (993831285084714220563/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4669081/1048576) (4716903/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4583/1024) (23911/1048576) (by norm_num) hx7
  have hc7r : (-513526049/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1061840819/5000000000) := cos_encl2 _ (4583/1024) (isub (-513526049/2000000000) (-1061840819/5000000000) (imul_py (-146622557/625000000) (-2345350971/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-221669333/10000000000) (221669333/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1954885003/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1932981257/2000000000) := sin_encl2 _ (4583/1024) (iadd (-1954885003/2000000000) (-1932981257/2000000000) (imul_py (-9720929349/10000000000) (-9718401951/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-26747833/5000000000) (26747833/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-513526049/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1061840819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1954885003/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1932981257/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-48523669/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-151063959/2000000000) := imul_px (-48523669/500000000) (-151063959/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (-923596699/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-3437471469/10000000000) := imul_px (-923596699/2500000000) (-3437471469/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (373700043/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4291695631/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-123976199/156250000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3263926947/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2121772733142858387657/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4248118158239599037751/94208000000000000000) := imul_nn (2121772733142858387657/47104000000000000000) (4248118158239599037751/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1113719/1048576) (1164681/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2225/2048) (25481/1048576) (by norm_num) hx8
  have hc8r : (1110021699/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4871566417/10000000000) := cos_encl2 _ (2225/2048) (isub (1110021699/2500000000) (4871566417/10000000000) (imul_nn (4655139167/10000000000) (2328257023/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-215052371/10000000000) (215052371/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (8733913387/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8962838279/10000000000) := sin_encl2 _ (2225/2048) (iadd (8733913387/10000000000) (8962838279/10000000000) (imul_nn (4423534679/5000000000) (2212420577/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-113155971/10000000000) (113155971/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1110021699/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4871566417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (8733913387/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8962838279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1471040807/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1722359521/10000000000) := imul_nn (1471040807/10000000000) (1722359521/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2893624289/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (633768629/2000000000) := imul_nn (2893624289/10000000000) (633768629/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (4460641151/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (375878447/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5040852447/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3359010749/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (560488369514024594097/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4488738652961489444343/94208000000000000000) := imul_nn (560488369514024594097/11776000000000000000) (4488738652961489444343/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1894515/524288) (1921421/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (7453/2048) (13453/524288) (by norm_num) hx9
  have hc9r : (-356397281/400000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10827623/12500000) := cos_encl2 _ (7453/2048) (isub (-356397281/400000000) (-10827623/12500000) (imul_py (-4393730829/5000000000) (-8784568767/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-122470367/10000000000) (122470367/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4998376461/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1136460093/2500000000) := sin_encl2 _ (7453/2048) (iadd (-4998376461/10000000000) (-1136460093/2500000000) (imul_py (-4772894051/10000000000) (-2385661391/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-22548241/1000000000) (22548241/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-356397281/400000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-10827623/12500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4998376461/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1136460093/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1484989379/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1347880951/5000000000) := imul_px (-1484989379/5000000000) (-1347880951/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-833063141/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-707363431/5000000000) := imul_px (-833063141/5000000000) (-707363431/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1490662393/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (13273173/40000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6706978729/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4773737611/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (234945881773117074027/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (102260456958381908139/2048000000000000000) := imul_nn (234945881773117074027/4710400000000000000) (102260456958381908139/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6182209/1048576) (6238911/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (6065/1024) (28351/1048576) (by norm_num) hx10
  have hc10r : (9259040573/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4726561519/5000000000) := cos_encl2 _ (6065/1024) (isub (9259040573/10000000000) (4726561519/5000000000) (imul_nn (9354371591/10000000000) (467889601/500000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-47665509/5000000000) (47665509/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3778878073/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65431289/200000000) := sin_encl2 _ (6065/1024) (iadd (-3778878073/10000000000) (-65431289/200000000) (imul_py (-3525865643/10000000000) (-44057211/125000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-25301243/1000000000) (25301243/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9259040573/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4726561519/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3778878073/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-65431289/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (544936281/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2989341369/10000000000) := imul_nn (544936281/2000000000) (2989341369/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1194986727/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-962731587/10000000000) := imul_px (-1194986727/10000000000) (-962731587/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2107671899/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6307634619/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-493872841/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2868234599/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1223354613432885681969/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4898691425440160773119/94208000000000000000) := imul_nn (1223354613432885681969/23552000000000000000) (4898691425440160773119/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (879205/524288) (908699/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (873/512) (14747/524288) (by norm_num) hx11
  have hc11r : (-161753067/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-529755957/5000000000) := cos_encl2 _ (873/512) (isub (-161753067/1000000000) (-529755957/5000000000) (imul_py (-1338786093/10000000000) (-1338256491/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-278744577/10000000000) (278744577/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4934200117/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9947634321/10000000000) := sin_encl2 _ (873/512) (iadd (4934200117/5000000000) (9947634321/10000000000) (imul_nn (619128573/625000000) (9909977387/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-18828467/5000000000) (18828467/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-161753067/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-529755957/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4934200117/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9947634321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-97540809/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-592783/20000000) := imul_px (-97540809/2000000000) (-592783/20000000) hp11 hc11 (by norm_num)
  have hi11 : (2760620159/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2999325813/10000000000) := imul_nn (2760620159/10000000000) (2999325813/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3727639753/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6011243119/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5141345297/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-547428677/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (2535491894456778241491/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5076448098640176765309/94208000000000000000) := imul_nn (2535491894456778241491/47104000000000000000) (5076448098640176765309/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3734589/1048576) (3795907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3677/1024) (30659/1048576) (by norm_num) hx12
  have hc12r : (-9134802649/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4438501229/5000000000) := cos_encl2 _ (3677/1024) (isub (-9134802649/10000000000) (-4438501229/5000000000) (imul_py (-2251956939/2500000000) (-9003977351/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-126974893/10000000000) (126974893/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-143939897/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-63710407/156250000) := sin_encl2 _ (3677/1024) (iadd (-143939897/312500000) (-63710407/156250000) (imul_py (-2171349761/5000000000) (-434084323/1000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-131688591/5000000000) (131688591/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9134802649/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4438501229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-143939897/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-63710407/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2636991971/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-296388301/1250000000) := imul_px (-2636991971/10000000000) (-296388301/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-1329660613/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-217823661/2000000000) := imul_px (-1329660613/10000000000) (-217823661/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (545323891/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3640136711/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-647100591/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-382626169/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (2617164031530424413843/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (523996838670164525859/9420800000000000000) := imul_nn (2617164031530424413843/47104000000000000000) (523996838670164525859/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5552809/1048576) (5615959/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (10907/2048) (31575/1048576) (by norm_num) hx13
  have hc13r : (1101358661/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (6001892621/10000000000) := cos_encl2 _ (10907/2048) (isub (1101358661/2000000000) (6001892621/10000000000) (imul_nn (5753038231/10000000000) (1151129539/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-123122463/5000000000) (123122463/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8350877559/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1600107773/2000000000) := sin_encl2 _ (10907/2048) (iadd (-8350877559/10000000000) (-1600107773/2000000000) (imul_py (-8177561961/10000000000) (-8173854463/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-86657799/5000000000) (86657799/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (1101358661/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (6001892621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8350877559/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1600107773/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1409665793/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1664626401/10000000000) := imul_nn (1409665793/10000000000) (1664626401/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2316117953/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1024015733/5000000000) := imul_px (-2316117953/10000000000) (-1024015733/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (100012543/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (663095389/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-8787123863/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-1468573289/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (33659757745915983903/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (673920565802265241347/11776000000000000000) := imul_nn (33659757745915983903/588800000000000000) (673920565802265241347/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (648055/1048576) (712841/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1329/2048) (32393/1048576) (by norm_num) hx14
  have hc14r : (15553681/20000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1630805313/2000000000) := cos_encl2 _ (1329/2048) (isub (15553681/20000000) (1630805313/2000000000) (imul_nn (995441581/1250000000) (7967334417/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-46673037/2500000000) (46673037/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (5794295343/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3144719373/5000000000) := sin_encl2 _ (1329/2048) (iadd (5794295343/10000000000) (3144719373/5000000000) (imul_nn (6040425203/10000000000) (3021654443/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-12306493/500000000) (12306493/500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (15553681/20000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1630805313/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (5794295343/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3144719373/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1913913887/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2179256441/10000000000) := imul_nn (1913913887/10000000000) (2179256441/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (1426000999/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (420231029/2500000000) := imul_nn (1426000999/10000000000) (420231029/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (2207113731/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7484019553/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-460070179/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-52417113/125000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (2763177979045089573747/47104000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21610589689399005867/368000000000000000) := imul_nn (2763177979045089573747/47104000000000000000) (21610589689399005867/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (2214921/1048576) (2281463/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (4391/2048) (33271/1048576) (by norm_num) hx15
  have hc15r : (-142255021/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5154319997/10000000000) := cos_encl2 _ (4391/2048) (isub (-142255021/250000000) (-5154319997/10000000000) (imul_py (-542362551/1000000000) (-5420895327/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-26657533/1000000000) (26657533/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (8225126311/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2143383873/2500000000) := sin_encl2 _ (4391/2048) (iadd (8225126311/10000000000) (2143383873/2500000000) (imul_nn (1049652039/1250000000) (8401445491/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-172090001/10000000000) (172090001/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-142255021/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-5154319997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (8225126311/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2143383873/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-1469204373/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1222848441/10000000000) := imul_px (-1469204373/10000000000) (-1222848441/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (121961807/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2213678601/10000000000) := imul_nn (121961807/625000000) (2213678601/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2945023089/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (782646389/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-84527093/156250000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1979690439/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (1414515155428729053297/23552000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1416039386079716532297/23552000000000000000) := imul_nn (1414515155428729053297/23552000000000000000) (1416039386079716532297/23552000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (920273/262144) (937263/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (907/256) (8495/262144) (by norm_num) hx16
  have hc16r : (-4665923701/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9073804103/10000000000) := cos_encl2 _ (907/256) (isub (-4665923701/5000000000) (-9073804103/10000000000) (imul_py (-184104849/200000000) (-1840081811/2000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-15825619/1250000000) (15825619/1250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-4205158157/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3606499311/10000000000) := sin_encl2 _ (907/256) (iadd (-4205158157/10000000000) (-3606499311/10000000000) (imul_py (-195342721/500000000) (-488100381/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-298303737/10000000000) (298303737/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-4665923701/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9073804103/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-4205158157/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-3606499311/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-2332962963/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2080177287/10000000000) := imul_px (-2332962963/10000000000) (-2080177287/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-1051290041/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-413396513/5000000000) := imul_px (-1051290041/10000000000) (-413396513/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (306030063/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (167239753/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-6461023993/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-561296693/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-2090496913/10000000000) (-17931449/625000000) hM hS16 (by norm_num)
  have e2 := imul_px (-70054081971/5000000000) (-60793458069/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2332962963/625000000) (-2080177287/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-179526068263/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-18872639569/2000000000) := iadd (-179526068263/10000000000) (-18872639569/2000000000) (iadd (-28439732171/2000000000) (-61080361253/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6629159243/5000000000) (90665406739/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (328884781/2500000000) (3230511997/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-1051290041/625000000) (-413396513/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (4651298981/2000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (106170508271/10000000000) := isub (4651298981/2000000000) (106170508271/10000000000) (isub (10027806489/10000000000) (17869973523/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (975083103/10000000000) (583240741/5000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-22797364253/10000000000) (-2238727209/1250000000) hT hi16 (by norm_num)
  have hY := iadd (-436445623/200000000) (-1674333619/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-25295305949/5000000000) (-45060365489/10000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (38755923/1000000000) (525645021/10000000000) hM hi16 (by norm_num)
  have hYI := isub (-51116256919/10000000000) (-45447924719/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1176276534447/2500000000) (-586834451657/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (13553208061/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (244143939513/2500000000) (219536767129/2000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-712417633/5000000000) (0) hwi hi16 (by norm_num)
  have hZ := iadd (487575461393/5000000000) (219536767129/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-790478311/2500000000) (0) hwi hr16 (by norm_num)
  have g4 := imul_nx (388152505637/10000000000) (494643122451/10000000000) hw hi16 (by norm_num)
  have hZI := isub (-99561007139/2000000000) (-388152505637/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-20759436139/1250000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-77734953959/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (43387722703/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (64853504549/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (77734953959/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (77734953959/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (43387722703/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (1/2) (17/32) (2042913/94208) (2097153/8388608) (77734953959/10000000000) (43387722703/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (2042913/94208) ≤ t) (h4 : t ≤ (255639/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2042913/94208) ≤ t ∧ t ≤ (255639/11776) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (708019693038678483891/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88597726045695521463/5888000000000000000) := imul_nn (708019693038678483891/47104000000000000000) (88597726045695521463/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (646057/262144) (650327/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (633/256) (2135/262144) (by norm_num) hx2
  have hc2r : (-3947662267/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3897024653/5000000000) := cos_encl2 _ (633/256) (isub (-3947662267/5000000000) (-3897024653/5000000000) (imul_py (-7844817009/10000000000) (-7844556831/10000000000) pt45.1 hd2.1 (by norm_num)) (imul_px (-2020301/400000000) (2020301/400000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3068711411/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3132705411/5000000000) := sin_encl2 _ (633/256) (iadd (3068711411/5000000000) (3132705411/5000000000) (imul_nn (6201313983/10000000000) (6201519661/10000000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-63891161/10000000000) (63891161/10000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3947662267/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3897024653/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3068711411/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3132705411/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2791419417/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2696564881/5000000000) := imul_px (-2791419417/5000000000) (-2696564881/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4246819129/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1107578881/2500000000) := imul_nn (4246819129/10000000000) (1107578881/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (2208580583/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2303435119/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4246819129/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1107578881/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1122184663238965304757/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280848146863054235361/11776000000000000000) := imul_nn (1122184663238965304757/47104000000000000000) (280848146863054235361/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5215603/1048576) (5242509/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (10213/2048) (13453/1048576) (by norm_num) hx3
  have hc3r : (1293119161/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (44272739/156250000) := cos_encl2 _ (10213/2048) (isub (1293119161/5000000000) (44272739/156250000) (imul_nn (2709735291/10000000000) (2709958327/10000000000) pt46.1 hd3.1 (by norm_num)) (imul_nx (-123496969/10000000000) (123496969/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4830286689/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1918048963/2000000000) := sin_encl2 _ (10213/2048) (iadd (-4830286689/5000000000) (-1918048963/2000000000) (imul_py (-9625805207/10000000000) (-4812506493/5000000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-34768171/10000000000) (34768171/10000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1293119161/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (44272739/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4830286689/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1918048963/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (144277221/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (102243541/625000000) := imul_nn (144277221/1000000000) (102243541/625000000) hp3 hc3 (by norm_num)
  have hi3 : (-1394384067/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5350063293/10000000000) := imul_px (-1394384067/2500000000) (-5350063293/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (91561459/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3121383447/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1330717139/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-919747769/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1416039386078306922327/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (17719545209127753921/588800000000000000) := imul_nn (1416039386078306922327/47104000000000000000) (17719545209127753921/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5168457/1048576) (5202615/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (633/128) (17079/1048576) (by norm_num) hx4
  have hc4r : (429888993/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2466710417/10000000000) := cos_encl2 _ (633/128) (isub (429888993/2000000000) (2466710417/10000000000) (imul_nn (2307924601/10000000000) (2308230781/10000000000) pt47.1 hd4.1 (by norm_num)) (imul_nx (-39619909/2500000000) (39619909/2500000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9767553393/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9691070729/10000000000) := sin_encl2 _ (633/128) (iadd (-9767553393/10000000000) (-9691070729/10000000000) (imul_py (-9729957383/10000000000) (-9728666739/10000000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-3759601/1000000000) (3759601/1000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (429888993/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2466710417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9767553393/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9691070729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1029157449/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1233355503/10000000000) := imul_nn (1029157449/10000000000) (1233355503/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4883777861/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4640099093/10000000000) := imul_px (-4883777861/10000000000) (-4640099093/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (275563633/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7476122397/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1242899/2000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2779923431/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (3287941634002578495471/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41143509849696840861/1177600000000000000) := imul_nn (3287941634002578495471/94208000000000000000) (41143509849696840861/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3654229/1048576) (3693995/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (897/256) (19883/1048576) (by norm_num) hx5
  have hc5r : (-1883600261/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4640951811/5000000000) := cos_encl2 _ (897/256) (isub (-1883600261/2000000000) (-4640951811/5000000000) (imul_py (-9350792993/10000000000) (-4674555967/5000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-8401039/1250000000) (8401039/1250000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3721694623/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3366439699/10000000000) := sin_encl2 _ (897/256) (iadd (-3721694623/10000000000) (-3366439699/10000000000) (imul_py (-3544385761/10000000000) (-3543748561/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-88654431/5000000000) (88654431/5000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1883600261/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4640951811/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3721694623/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3366439699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-210592993/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3947381183/10000000000) := imul_px (-210592993/500000000) (-3947381183/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-41609827/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1431669759/10000000000) := imul_px (-41609827/250000000) (-1431669759/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (535446193/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1764370607/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-98486101/125000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6991516621/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (3660408712557185443473/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (91608719790843654171/2355200000000000000) := imul_nn (3660408712557185443473/94208000000000000000) (91608719790843654171/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (302849/262144) (313855/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (2409/2048) (5503/262144) (by norm_num) hx6
  have hc6r : (3649070661/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (31543047/78125000) := cos_encl2 _ (2409/2048) (isub (3649070661/10000000000) (31543047/78125000) (imul_nn (12008959/31250000) (3843713797/10000000000) pt49.1 hd6.1 (by norm_num)) (imul_px (-193796219/10000000000) (193796219/10000000000) pt49.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9149063113/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9312473853/10000000000) := sin_encl2 _ (2409/2048) (iadd (9149063113/10000000000) (9312473853/10000000000) (imul_nn (4614875713/5000000000) (461589277/500000000) pt49.2 hd6.1 (by norm_num)) (imul_px (-80688313/10000000000) (80688313/10000000000) pt49.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3649070661/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (31543047/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9149063113/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9312473853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (704302569/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (51509597/312500000) := imul_nn (704302569/5000000000) (51509597/312500000) hp6 hc6 (by norm_num)
  have hi6 : (1765849241/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3801802779/10000000000) := imul_nn (1765849241/5000000000) (3801802779/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4085836103/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2588524159/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2173594799/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1594856921/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (3975325140335128566027/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (124362631148644733589/2944000000000000000) := imul_nn (3975325140335128566027/94208000000000000000) (124362631148644733589/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1179177/262144) (1191127/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (9259/2048) (5975/262144) (by norm_num) hx7
  have hc7r : (-425206313/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-419501237/2500000000) := cos_encl2 _ (9259/2048) (isub (-425206313/2000000000) (-419501237/2500000000) (imul_py (-47556633/250000000) (-1901771193/10000000000) pt50.1 hd7.1 (by norm_num)) (imul_nx (-44753249/2000000000) (44753249/2000000000) pt50.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-493038011/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9771494119/10000000000) := sin_encl2 _ (9259/2048) (iadd (-493038011/500000000) (-9771494119/10000000000) (imul_py (-2454350559/2500000000) (-9814852103/10000000000) pt50.2 hd7.1 (by norm_num)) (imul_nx (-1354937/312500000) (1354937/312500000) pt50.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-425206313/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-419501237/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-493038011/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9771494119/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-25111397/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-596808077/10000000000) := imul_px (-25111397/312500000) (-596808077/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3727018449/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-173769053/500000000) := imul_px (-3727018449/10000000000) (-173769053/500000000) hp7 hs7 (by norm_num)
  have hS7 : (3282271399/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4580240241/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8074208047/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3332547451/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (4248118158235868678613/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (531586356273719369553/11776000000000000000) := imul_nn (4248118158235868678613/94208000000000000000) (531586356273719369553/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1164249/1048576) (1215527/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (581/512) (25639/1048576) (by norm_num) hx8
  have hc8r : (2000275791/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4445083693/10000000000) := cos_encl2 _ (581/512) (isub (2000275791/5000000000) (4445083693/10000000000) (imul_nn (33777491/80000000) (42234489/100000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-221634793/10000000000) (221634793/10000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (8958373867/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167620753/10000000000) := sin_encl2 _ (581/512) (iadd (8958373867/10000000000) (9167620753/10000000000) (imul_nn (9061642497/10000000000) (9064352123/10000000000) pt51.2 hd8.1 (by norm_num)) (imul_px (-10326863/1000000000) (10326863/1000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (2000275791/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4445083693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (8958373867/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9167620753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (662709413/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1571575047/10000000000) := imul_nn (662709413/5000000000) (1571575047/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2967990071/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (405155589/1250000000) := imul_nn (2967990071/10000000000) (405155589/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (184307609/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (768976911/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-638277247/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-342385019/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1122184663239439260573/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (561696293725881718929/11776000000000000000) := imul_nn (1122184663239439260573/23552000000000000000) (561696293725881718929/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3842771/1048576) (3896621/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3779/1024) (26925/1048576) (by norm_num) hx9
  have hc9r : (-1083159677/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8394546309/10000000000) := cos_encl2 _ (3779/1024) (isub (-1083159677/1250000000) (-8394546309/10000000000) (imul_py (-853131813/1000000000) (-1705701119/2000000000) pt52.1 hd9.1 (by norm_num)) (imul_nx (-66979643/5000000000) (66979643/5000000000) pt52.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1359004663/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4996169837/10000000000) := sin_encl2 _ (3779/1024) (iadd (-1359004663/2500000000) (-4996169837/10000000000) (imul_py (-2608477093/5000000000) (-5215234303/10000000000) pt52.2 hd9.1 (by norm_num)) (imul_nx (-109532233/5000000000) (109532233/5000000000) pt52.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1083159677/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8394546309/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1359004663/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4996169837/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2888427183/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2612496081/10000000000) := imul_px (-2888427183/10000000000) (-2612496081/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-906003541/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-388718867/2500000000) := imul_px (-906003541/5000000000) (-388718867/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (859631521/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3539319207/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3459112529/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2489362829/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (470398102008183332943/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (12796316317133325117/256000000000000000) := imul_nn (470398102008183332943/9420800000000000000) (12796316317133325117/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6238567/1048576) (6295193/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (765/128) (28313/1048576) (by norm_num) hx10
  have hc10r : (4724303643/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (600942809/625000000) := cos_encl2 _ (765/128) (isub (4724303643/5000000000) (600942809/625000000) (imul_nn (9530108441/10000000000) (9533583789/10000000000) pt53.1 hd10.1 (by norm_num)) (imul_nx (-16300231/2000000000) (16300231/2000000000) pt53.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3275826817/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1379943319/5000000000) := sin_encl2 _ (765/128) (iadd (-3275826817/10000000000) (-1379943319/5000000000) (imul_py (-3018406889/10000000000) (-1508653283/5000000000) pt53.2 hd10.1 (by norm_num)) (imul_px (-32177491/1250000000) (32177491/1250000000) pt53.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4724303643/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (600942809/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3275826817/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1379943319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (695116421/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (608111649/2000000000) := imul_nn (695116421/2500000000) (608111649/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-517953939/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-101519857/1250000000) := imul_px (-517953939/5000000000) (-101519857/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2249864363/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1644969363/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-994266617/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2895442257/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (2449345712718212142621/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (612995549643130794057/11776000000000000000) := imul_nn (2449345712718212142621/47104000000000000000) (612995549643130794057/11776000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1817381/1048576) (1876187/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3607/2048) (29403/1048576) (by norm_num) hx11
  have hc11r : (-271023967/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-808384113/5000000000) := cos_encl2 _ (3607/2048) (isub (-271023967/1250000000) (-808384113/5000000000) (imul_py (-378570413/2000000000) (-1892107897/10000000000) pt54.1 hd11.1 (by norm_num)) (imul_px (-275339671/10000000000) (275339671/10000000000) pt54.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2440570969/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (246807469/250000000) := sin_encl2 _ (3607/2048) (iadd (2440570969/2500000000) (246807469/250000000) (imul_nn (78522889/80000000) (9819221511/10000000000) pt54.2 hd11.1 (by norm_num)) (imul_nx (-53077249/10000000000) (53077249/10000000000) pt54.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-271023967/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-808384113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2440570969/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (246807469/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-65373467/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-452280293/10000000000) := imul_px (-65373467/1000000000) (-452280293/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (546186961/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2976611277/10000000000) := imul_nn (546186961/2000000000) (2976611277/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (480749257/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6127597159/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5223198131/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2814273237/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (5076448098636438234519/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (635239051045382817627/11776000000000000000) := imul_nn (5076448098636438234519/94208000000000000000) (635239051045382817627/11776000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (474453/131072) (482091/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (7473/2048) (3819/131072) (by norm_num) hx12
  have hc12r : (-2220498241/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4297581571/5000000000) := cos_encl2 _ (7473/2048) (isub (-2220498241/2500000000) (-4297581571/5000000000) (imul_py (-874043309/1000000000) (-1092090377/1250000000) pt55.1 hd12.1 (by norm_num)) (imul_nx (-70779937/5000000000) (70779937/5000000000) pt55.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-5113147163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-920350171/2000000000) := sin_encl2 _ (7473/2048) (iadd (-5113147163/10000000000) (-920350171/2000000000) (imul_py (-971696031/2000000000) (-4856417863/10000000000) pt55.2 hd12.1 (by norm_num)) (imul_nx (-994793/39062500) (994793/39062500) pt55.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2220498241/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4297581571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-5113147163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-920350171/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2564012057/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-573956313/2500000000) := imul_px (-2564012057/10000000000) (-573956313/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-738019667/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-245831653/2000000000) := imul_px (-738019667/5000000000) (-245831653/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (1281981999/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3831771907/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1339847493/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2021715751/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (5239968386697904684887/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (65570108879233814277/1177600000000000000) := imul_nn (5239968386697904684887/94208000000000000000) (65570108879233814277/1177600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2807971/524288) (2839389/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (5515/1024) (15709/524288) (by norm_num) hx13
  have hc13r : (5999081177/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (258813429/400000000) := cos_encl2 _ (5515/1024) (isub (5999081177/10000000000) (258813429/400000000) (imul_nn (1558327207/2500000000) (3118054037/5000000000) pt56.1 hd13.1 (by norm_num)) (imul_nx (-234227651/10000000000) (234227651/10000000000) pt56.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4002099661/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7626991021/10000000000) := sin_encl2 _ (5515/1024) (iadd (-4002099661/5000000000) (-7626991021/10000000000) (imul_py (-3908674843/5000000000) (-7813840657/10000000000) pt56.2 hd13.1 (by norm_num)) (imul_px (-46712409/2500000000) (46712409/2500000000) pt56.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (5999081177/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (258813429/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4002099661/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7626991021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (191960617/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1794549211/10000000000) := imul_nn (191960617/1250000000) (1794549211/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2219966659/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-195240819/1000000000) := imul_px (-2219966659/10000000000) (-195240819/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (563533387/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2813160559/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-2229801031/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-1498959923/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (67392056580179741427/1177600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (84330747085717935141/1472000000000000000) := imul_nn (67392056580179741427/1177600000000000000) (84330747085717935141/1472000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (89081/131072) (97159/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (1455/2048) (4039/131072) (by norm_num) hx14
  have hc14r : (7376122283/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3890829091/5000000000) := cos_encl2 _ (1455/2048) (isub (7376122283/10000000000) (3890829091/5000000000) (imul_nn (7577090629/10000000000) (1895172459/2500000000) pt57.1 hd14.1 (by norm_num)) (imul_px (-100484173/5000000000) (100484173/5000000000) pt57.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (6285047421/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (6755343659/10000000000) := sin_encl2 _ (1455/2048) (iadd (6285047421/10000000000) (6755343659/10000000000) (imul_nn (6518647323/10000000000) (6521743757/10000000000) pt57.2 hd14.1 (by norm_num)) (imul_px (-116799951/5000000000) (116799951/5000000000) pt57.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7376122283/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3890829091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (6285047421/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (6755343659/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1815295411/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2079736751/10000000000) := imul_nn (1815295411/10000000000) (2079736751/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (386694299/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1805442509/10000000000) := imul_nn (386694299/2500000000) (1805442509/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (2316481173/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7706057869/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-460776683/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-4190397183/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (5532310960482400842423/94208000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2704231427186704701/46000000000000000) := imul_nn (5532310960482400842423/94208000000000000000) (2704231427186704701/46000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (2281443/1048576) (2348061/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (4521/2048) (33309/1048576) (by norm_num) hx15
  have hc15r : (-6201052857/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1421806517/2500000000) := cos_encl2 _ (4521/2048) (isub (-6201052857/10000000000) (-1421806517/2500000000) (imul_py (-2972819681/5000000000) (-5942639563/10000000000) pt58.1 hd15.1 (by norm_num)) (imul_px (-51082699/2000000000) (51082699/2000000000) pt58.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (7847557819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8229352167/10000000000) := sin_encl2 _ (4521/2048) (iadd (7847557819/10000000000) (8229352167/10000000000) (imul_nn (803642663/1000000000) (2010120839/2500000000) pt58.2 hd15.1 (by norm_num)) (imul_nx (-188868811/10000000000) (188868811/10000000000) pt58.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-6201052857/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1421806517/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (7847557819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (8229352167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-1601105871/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-674639481/5000000000) := imul_px (-1601105871/10000000000) (-674639481/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (1861811811/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (1062405399/5000000000) := imul_nn (1861811811/10000000000) (1062405399/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (121274259/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (6356778907/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-5510615117/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-413117277/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (2832078772157559713373/47104000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (177195452091221042991/2944000000000000000) := imul_nn (2832078772157559713373/47104000000000000000) (177195452091221042991/2944000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3748477/1048576) (3816835/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1847/512) (34179/1048576) (by norm_num) hx16
  have hc16r : (-2270225491/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4391670013/5000000000) := cos_encl2 _ (1847/512) (isub (-2270225491/2500000000) (-4391670013/5000000000) (imul_py (-4467247083/5000000000) (-558109239/625000000) pt59.1 hd16.1 (by norm_num)) (imul_nx (-73203899/5000000000) (73203899/5000000000) pt59.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-2391431869/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4198026597/10000000000) := sin_encl2 _ (1847/512) (iadd (-2391431869/5000000000) (-4198026597/10000000000) (imul_py (-561454779/1250000000) (-4489252103/10000000000) pt59.2 hd16.1 (by norm_num)) (imul_nx (-145612753/5000000000) (145612753/5000000000) pt59.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-2270225491/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4391670013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-2391431869/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4198026597/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-1135113287/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2013588151/10000000000) := imul_px (-1135113287/5000000000) (-2013588151/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-239143301/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-481200579/5000000000) := imul_px (-239143301/2000000000) (-481200579/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (761629901/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1085797689/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-3353165811/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-3027987543/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1085797689/5000000000) (-697293/19531250) hM hS16 (by norm_num)
  have e2 := imul_px (-145584231447/10000000000) (-65662312281/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-1135113287/312500000) (-2013588151/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-184079452009/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-98236736713/10000000000) := iadd (-184079452009/10000000000) (-98236736713/10000000000) (iadd (-5910233073/400000000) (-66019326297/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16516045621/10000000000) (94284047357/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (35484229/250000000) (3353165811/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-239143301/125000000) (-481200579/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (14280649169/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (111996142277/10000000000) := isub (14280649169/5000000000) (111996142277/10000000000) (isub (1316287981/1000000000) (92864678197/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (188773889/2000000000) (1135113287/10000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-12978590847/5000000000) (-20869797011/10000000000) hT hi16 (by norm_num)
  have hY := iadd (-25013312249/10000000000) (-4933670931/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-24641578259/5000000000) (-8732985331/2000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (225562771/5000000000) (597858253/10000000000) hM hi16 (by norm_num)
  have hYI := isub (-49881014771/10000000000) (-44116052197/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2357617529633/5000000000) (-4704793637787/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (13567796791/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (473675836097/5000000000) (1070465193421/10000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-101395241/625000000) (0) hwi hi16 (by norm_num)
  have hZ := iadd (472864674169/5000000000) (1070465193421/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3080197283/10000000000) (0) hwi hr16 (by norm_num)
  have g4 := imul_nx (90557976903/2000000000) (140952109633/2500000000) hw hi16 (by norm_num)
  have hZI := isub (-113377727163/2000000000) (-90557976903/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-84643218229/5000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-40077370519/5000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (47666779457/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (26915673803/2000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (40077370519/5000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (40077370519/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (47666779457/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (1/2) (17/32) (255639/11776) (2097153/8388608) (40077370519/5000000000) (47666779457/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1020357/47104) ≤ t) (h4 : t ≤ (2042913/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1020357/47104) ≤ t ∧ t ≤ (2042913/94208) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2r : (353628788856826923999/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (708019693040537534721/47104000000000000000) := imul_nn (353628788856826923999/23552000000000000000) (708019693040537534721/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (641843/262144) (646093/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (5031/2048) (2125/262144) (by norm_num) hx2
  have hc2r : (-7795165179/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7692332629/10000000000) := cos_encl2 _ (5031/2048) (isub (-7795165179/10000000000) (-7692332629/10000000000) (imul_py (-7743876119/10000000000) (-7743621689/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2564453/500000000) (2564453/500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6264133341/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6389888531/10000000000) := sin_encl2 _ (5031/2048) (iadd (6264133341/10000000000) (6389888531/10000000000) (imul_nn (1265381399/2000000000) (6327114877/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-31386827/5000000000) (31386827/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7795165179/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7692332629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6264133341/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6389888531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-269695211/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5208690729/10000000000) := imul_px (-269695211/500000000) (-5208690729/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4241617573/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4421515891/10000000000) := imul_nn (4241617573/10000000000) (4421515891/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (230304789/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4791309271/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4241617573/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4421515891/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3r : (560488369513787871273/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2244369326481650754087/94208000000000000000) := imul_nn (560488369513787871273/23552000000000000000) (2244369326481650754087/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5188221/1048576) (5215619/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (635/128) (13699/1048576) (by norm_num) hx3
  have hc3r : (116656713/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2586602643/10000000000) := cos_encl2 _ (635/128) (isub (116656713/500000000) (2586602643/10000000000) (imul_nn (491952697/2000000000) (1229986709/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-5065169/400000000) (5065169/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9724843069/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9659739823/10000000000) := sin_encl2 _ (635/128) (iadd (-9724843069/10000000000) (-9659739823/10000000000) (imul_py (-969270503/1000000000) (-4845938931/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-32138039/10000000000) (32138039/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (116656713/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2586602643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9724843069/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9659739823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (628823737/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (45093007/312500000) := imul_nn (628823737/5000000000) (45093007/312500000) hp3 hc3 (by norm_num)
  have hi3 : (-2712576933/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1041392911/2000000000) := imul_px (-2712576933/5000000000) (-1041392911/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (2931871627/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1246857099/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1183536293/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-98181083/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4r : (707257577714128314003/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (141603938608016801607/4710400000000000000) := imul_nn (707257577714128314003/23552000000000000000) (141603938608016801607/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5134745/1048576) (5168743/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5031/1024) (16999/1048576) (by norm_num) hx4
  have hc4r : (1834400403/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (538096143/2500000000) := cos_encl2 _ (5031/1024) (isub (1834400403/10000000000) (538096143/2500000000) (imul_nn (996630753/5000000000) (1993523469/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-158861103/10000000000) (158861103/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1966319357/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4882836521/5000000000) := sin_encl2 _ (5031/1024) (iadd (-1966319357/2000000000) (-4882836521/5000000000) (imul_py (-9799278759/10000000000) (-2449497767/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-16159013/5000000000) (16159013/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1834400403/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (538096143/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1966319357/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4882836521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (33643041/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (51528279/500000000) := imul_nn (33643041/400000000) (51528279/500000000) hp4 hc4 (by norm_num)
  have hi4 : (-4707386109/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1119394851/2500000000) := imul_px (-4707386109/10000000000) (-1119394851/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (6704819279/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (290594043/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2945461201/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1315757017/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp66 rp67 h1 h2
  have hx5r : (1642201240016568980619/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (328794163400630272587/9420800000000000000) := imul_nn (1642201240016568980619/47104000000000000000) (328794163400630272587/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3614837/1048576) (3654539/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7099/2048) (19851/1048576) (by norm_num) hx5
  have hc5r : (-1907562507/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9415316943/10000000000) := cos_encl2 _ (7099/2048) (isub (-1907562507/2000000000) (-9415316943/10000000000) (imul_py (-947741391/1000000000) (-592232223/625000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-483189/80000000) (483189/80000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-842454111/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-301040351/1000000000) := sin_encl2 _ (7099/2048) (iadd (-842454111/2500000000) (-301040351/1000000000) (imul_py (-638079167/2000000000) (-3189824119/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-179420609/10000000000) (179420609/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1907562507/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9415316943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-842454111/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-301040351/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4056216231/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-475964043/1250000000) := imul_px (-4056216231/10000000000) (-475964043/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1433106817/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-152182219/1250000000) := imul_px (-1433106817/10000000000) (-152182219/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (331075381/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3457138731/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7324029219/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-324024291/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6r : (1828234316742177502197/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (732081742512182343357/18841600000000000000) := imul_nn (1828234316742177502197/47104000000000000000) (732081742512182343357/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1167187/1048576) (1211565/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2323/2048) (22189/1048576) (by norm_num) hx6
  have hc6r : (4035159931/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4419642163/10000000000) := cos_encl2 _ (2323/2048) (isub (4035159931/10000000000) (4419642163/10000000000) (imul_nn (845385549/2000000000) (4227874349/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-95883907/5000000000) (95883907/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4485396709/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2287938799/2500000000) := sin_encl2 _ (2323/2048) (iadd (4485396709/5000000000) (2287938799/2500000000) (imul_nn (9060259803/10000000000) (9062288811/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-17893277/2000000000) (17893277/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4035159931/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4419642163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4485396709/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2287938799/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (147282283/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (853030271/5000000000) := imul_nn (147282283/1000000000) (853030271/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (818579039/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1766370201/5000000000) := imul_nn (818579039/2500000000) (1766370201/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2060712939/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5163199273/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4049713063/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1473872709/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (1985523041958678993303/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (993831285084714220563/23552000000000000000) := imul_nn (1985523041958678993303/47104000000000000000) (993831285084714220563/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4669081/1048576) (4716903/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4583/1024) (23911/1048576) (by norm_num) hx7
  have hc7r : (-513526049/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1061840819/5000000000) := cos_encl2 _ (4583/1024) (isub (-513526049/2000000000) (-1061840819/5000000000) (imul_py (-146622557/625000000) (-2345350971/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-221669333/10000000000) (221669333/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1954885003/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1932981257/2000000000) := sin_encl2 _ (4583/1024) (iadd (-1954885003/2000000000) (-1932981257/2000000000) (imul_py (-9720929349/10000000000) (-9718401951/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-26747833/5000000000) (26747833/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-513526049/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1061840819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1954885003/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1932981257/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-913217661/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-355378869/5000000000) := imul_px (-913217661/10000000000) (-355378869/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3476426391/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1617334447/5000000000) := imul_px (-3476426391/10000000000) (-1617334447/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3208208217/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (890488307/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3763069727/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-772801789/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8r : (2121772733142858387657/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4248118158239599037751/94208000000000000000) := imul_nn (2121772733142858387657/47104000000000000000) (4248118158239599037751/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1113719/1048576) (1164681/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2225/2048) (25481/1048576) (by norm_num) hx8
  have hc8r : (1110021699/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4871566417/10000000000) := cos_encl2 _ (2225/2048) (isub (1110021699/2500000000) (4871566417/10000000000) (imul_nn (4655139167/10000000000) (2328257023/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-215052371/10000000000) (215052371/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (8733913387/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8962838279/10000000000) := sin_encl2 _ (2225/2048) (iadd (8733913387/10000000000) (8962838279/10000000000) (imul_nn (4423534679/5000000000) (2212420577/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-113155971/10000000000) (113155971/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1110021699/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4871566417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (8733913387/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8962838279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1378488539/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (32279907/200000000) := imul_nn (1378488539/10000000000) (32279907/200000000) hp8 hc8 (by norm_num)
  have hi8 : (2711568503/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2969471843/10000000000) := imul_nn (2711568503/10000000000) (2969471843/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1146674189/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1213287377/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4814570951/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3212942469/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9r : (560488369514024594097/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4488738652961489444343/94208000000000000000) := imul_nn (560488369514024594097/11776000000000000000) (4488738652961489444343/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1894515/524288) (1921421/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (7453/2048) (13453/524288) (by norm_num) hx9
  have hc9r : (-356397281/400000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10827623/12500000) := cos_encl2 _ (7453/2048) (isub (-356397281/400000000) (-10827623/12500000) (imul_py (-4393730829/5000000000) (-8784568767/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-122470367/10000000000) (122470367/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4998376461/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1136460093/2500000000) := sin_encl2 _ (7453/2048) (iadd (-4998376461/10000000000) (-1136460093/2500000000) (imul_py (-4772894051/10000000000) (-2385661391/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-22548241/1000000000) (22548241/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-356397281/400000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-10827623/12500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4998376461/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1136460093/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2772893727/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2516873829/10000000000) := imul_px (-2772893727/10000000000) (-2516873829/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-155556369/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1320846997/10000000000) := imul_px (-155556369/1000000000) (-1320846997/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1813803029/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (221847691/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6370134641/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2266894733/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (234945881773117074027/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (102260456958381908139/2048000000000000000) := imul_nn (234945881773117074027/4710400000000000000) (102260456958381908139/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6182209/1048576) (6238911/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (6065/1024) (28351/1048576) (by norm_num) hx10
  have hc10r : (9259040573/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4726561519/5000000000) := cos_encl2 _ (6065/1024) (isub (9259040573/10000000000) (4726561519/5000000000) (imul_nn (9354371591/10000000000) (467889601/500000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-47665509/5000000000) (47665509/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3778878073/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65431289/200000000) := sin_encl2 _ (6065/1024) (iadd (-3778878073/10000000000) (-65431289/200000000) (imul_py (-3525865643/10000000000) (-44057211/125000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-25301243/1000000000) (25301243/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9259040573/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4726561519/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3778878073/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-65431289/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2535512321/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (695449341/2500000000) := imul_nn (2535512321/10000000000) (695449341/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-1112021183/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-223972773/2500000000) := imul_px (-1112021183/10000000000) (-223972773/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (86986307/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (316568021/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-467634739/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2714840279/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp78 rp79 h1 h2
  have hx11r : (1223354613432885681969/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4898691425440160773119/94208000000000000000) := imul_nn (1223354613432885681969/23552000000000000000) (4898691425440160773119/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (879205/524288) (908699/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (873/512) (14747/524288) (by norm_num) hx11
  have hc11r : (-161753067/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-529755957/5000000000) := cos_encl2 _ (873/512) (isub (-161753067/1000000000) (-529755957/5000000000) (imul_py (-1338786093/10000000000) (-1338256491/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-278744577/10000000000) (278744577/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4934200117/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9947634321/10000000000) := sin_encl2 _ (873/512) (iadd (4934200117/5000000000) (9947634321/10000000000) (imul_nn (619128573/625000000) (9909977387/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-18828467/5000000000) (18828467/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-161753067/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-529755957/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4934200117/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9947634321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-90498813/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-137496693/5000000000) := imul_px (-90498813/2000000000) (-137496693/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (128065799/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (139139417/500000000) := imul_nn (128065799/500000000) (139139417/500000000) hp11 hs11 (by norm_num)
  have hS11 : (779364257/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3028183517/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1230209961/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1323446109/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp80 rp81 h1 h2
  have hx12r : (2535491894456778241491/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5076448098640176765309/94208000000000000000) := imul_nn (2535491894456778241491/47104000000000000000) (5076448098640176765309/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3734589/1048576) (3795907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3677/1024) (30659/1048576) (by norm_num) hx12
  have hc12r : (-9134802649/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4438501229/5000000000) := cos_encl2 _ (3677/1024) (isub (-9134802649/10000000000) (-4438501229/5000000000) (imul_py (-2251956939/2500000000) (-9003977351/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-126974893/10000000000) (126974893/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-143939897/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-63710407/156250000) := sin_encl2 _ (3677/1024) (iadd (-143939897/312500000) (-63710407/156250000) (imul_py (-2171349761/5000000000) (-434084323/1000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-131688591/5000000000) (131688591/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9134802649/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4438501229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-143939897/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-63710407/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1219984639/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-548487401/2500000000) := imul_px (-1219984639/5000000000) (-548487401/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-615157551/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-50387251/500000000) := imul_px (-615157551/5000000000) (-50387251/500000000) hp12 hs12 (by norm_num)
  have hS12 : (1456852007/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (386241743/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-3075577473/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1827318619/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (2617164031530424413843/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (523996838670164525859/9420800000000000000) := imul_nn (2617164031530424413843/47104000000000000000) (523996838670164525859/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5552809/1048576) (5615959/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (10907/2048) (31575/1048576) (by norm_num) hx13
  have hc13r : (1101358661/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (6001892621/10000000000) := cos_encl2 _ (10907/2048) (isub (1101358661/2000000000) (6001892621/10000000000) (imul_nn (5753038231/10000000000) (1151129539/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-123122463/5000000000) (123122463/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8350877559/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1600107773/2000000000) := sin_encl2 _ (10907/2048) (iadd (-8350877559/10000000000) (-1600107773/2000000000) (imul_py (-8177561961/10000000000) (-8173854463/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-86657799/5000000000) (86657799/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (1101358661/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (6001892621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8350877559/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1600107773/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1301084203/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (768203209/5000000000) := imul_nn (1301084203/10000000000) (768203209/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2137715999/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1890278817/10000000000) := imul_px (-2137715999/10000000000) (-1890278817/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (275793621/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (674852981/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1657774189/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-1108983211/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14r : (33659757745915983903/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (673920565802265241347/11776000000000000000) := imul_nn (33659757745915983903/588800000000000000) (673920565802265241347/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (648055/1048576) (712841/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1329/2048) (32393/1048576) (by norm_num) hx14
  have hc14r : (15553681/20000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1630805313/2000000000) := cos_encl2 _ (1329/2048) (isub (15553681/20000000) (1630805313/2000000000) (imul_nn (995441581/1250000000) (7967334417/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-46673037/2500000000) (46673037/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (5794295343/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3144719373/5000000000) := sin_encl2 _ (1329/2048) (iadd (5794295343/10000000000) (3144719373/5000000000) (imul_nn (6040425203/10000000000) (3021654443/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-12306493/500000000) (12306493/500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (15553681/20000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1630805313/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (5794295343/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3144719373/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (352481163/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2006743431/10000000000) := imul_nn (352481163/2000000000) (2006743431/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (1313116787/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (309571959/2000000000) := imul_nn (1313116787/10000000000) (309571959/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (180813681/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7405567279/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3487877079/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-199852813/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp86 rp87 h1 h2
  have hx15r : (2763177979045089573747/47104000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21610589689399005867/368000000000000000) := imul_nn (2763177979045089573747/47104000000000000000) (21610589689399005867/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (2214921/1048576) (2281463/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (4391/2048) (33271/1048576) (by norm_num) hx15
  have hc15r : (-142255021/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5154319997/10000000000) := cos_encl2 _ (4391/2048) (isub (-142255021/250000000) (-5154319997/10000000000) (imul_py (-542362551/1000000000) (-5420895327/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-26657533/1000000000) (26657533/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (8225126311/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2143383873/2500000000) := sin_encl2 _ (4391/2048) (iadd (8225126311/10000000000) (2143383873/2500000000) (imul_nn (1049652039/1250000000) (8401445491/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-172090001/10000000000) (172090001/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-142255021/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-5154319997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (8225126311/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2143383873/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-269997283/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1123620841/10000000000) := imul_px (-269997283/2000000000) (-1123620841/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (358608831/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (1017025301/5000000000) := imul_nn (358608831/2000000000) (1017025301/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (317035561/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3140973219/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-5182710003/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-981502829/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-2944662393/10000000000) (-1387030579/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-7024234699/625000000) (-42522218159/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-809991849/400000000) (-3370862523/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-67791106901/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-60763561353/10000000000) := iadd (-67791106901/5000000000) (-60763561353/10000000000) (iadd (-115332417577/10000000000) (-21954624369/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (68675580399/10000000000) (136224843363/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (34352599/400000000) (1214697657/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (1075826493/400000000) (3051075903/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (7147085211/2000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (108470366063/10000000000) := isub (7147085211/2000000000) (108470366063/10000000000) (isub (13249237017/2000000000) (33841507097/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (491584117/10000000000) (632806133/10000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (7768109523/2000000000) (352869261/80000000) hT hi15 (by norm_num)
  have hY := iadd (9833032933/2500000000) (22370731879/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-29274634819/10000000000) (-24339639743/10000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-47673061/500000000) (-784456817/10000000000) hM hi15 (by norm_num)
  have hYI := isub (-14245089001/5000000000) (-23386178523/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2352543303269/5000000000) (-2347328041003/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (13538619331/10000000000) (13553208061/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (263750670753/5000000000) (635180300023/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (97101369/400000000) (1378395551/2500000000) hwi hi15 (by norm_num)
  have hZ := iadd (529928875731/10000000000) (640693882227/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3659329353/10000000000) (-1521227483/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-19140768489/200000000) (-841772564757/10000000000) hw hi15 (by norm_num)
  have hZI := isub (209528308851/2500000000) (955517196967/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-38752224093/2500000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-38435108381/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (52084699957/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (128023883937/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (38435108381/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (38435108381/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (52084699957/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (17/32) (9/16) (2042913/94208) (1990177/8388608) (38435108381/5000000000) (52084699957/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (2042913/94208) ≤ t) (h4 : t ≤ (255639/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2042913/94208) ≤ t ∧ t ≤ (255639/11776) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2r : (708019693038678483891/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88597726045695521463/5888000000000000000) := imul_nn (708019693038678483891/47104000000000000000) (88597726045695521463/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (646057/262144) (650327/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (633/256) (2135/262144) (by norm_num) hx2
  have hc2r : (-3947662267/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3897024653/5000000000) := cos_encl2 _ (633/256) (isub (-3947662267/5000000000) (-3897024653/5000000000) (imul_py (-7844817009/10000000000) (-7844556831/10000000000) pt45.1 hd2.1 (by norm_num)) (imul_px (-2020301/400000000) (2020301/400000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3068711411/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3132705411/5000000000) := sin_encl2 _ (633/256) (iadd (3068711411/5000000000) (3132705411/5000000000) (imul_nn (6201313983/10000000000) (6201519661/10000000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-63891161/10000000000) (63891161/10000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3947662267/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3897024653/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3068711411/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3132705411/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1365802499/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2638782949/5000000000) := imul_px (-1365802499/2500000000) (-2638782949/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4155818383/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4335382907/10000000000) := imul_nn (4155818383/10000000000) (4335382907/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1134197501/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2361217051/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4155818383/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4335382907/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3r : (1122184663238965304757/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280848146863054235361/11776000000000000000) := imul_nn (1122184663238965304757/47104000000000000000) (280848146863054235361/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5215603/1048576) (5242509/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (10213/2048) (13453/1048576) (by norm_num) hx3
  have hc3r : (1293119161/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (44272739/156250000) := cos_encl2 _ (10213/2048) (isub (1293119161/5000000000) (44272739/156250000) (imul_nn (2709735291/10000000000) (2709958327/10000000000) pt46.1 hd3.1 (by norm_num)) (imul_nx (-123496969/10000000000) (123496969/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4830286689/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1918048963/2000000000) := sin_encl2 _ (10213/2048) (iadd (-4830286689/5000000000) (-1918048963/2000000000) (imul_py (-9625805207/10000000000) (-4812506493/5000000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-34768171/10000000000) (34768171/10000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1293119161/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (44272739/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4830286689/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1918048963/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (697040061/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (395171697/2500000000) := imul_nn (697040061/5000000000) (395171697/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-5389300027/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5169504121/10000000000) := imul_px (-5389300027/10000000000) (-5169504121/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2965435063/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (630312089/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-308370411/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-417060607/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4r : (1416039386078306922327/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (17719545209127753921/588800000000000000) := imul_nn (1416039386078306922327/47104000000000000000) (17719545209127753921/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5168457/1048576) (5202615/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (633/128) (17079/1048576) (by norm_num) hx4
  have hc4r : (429888993/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2466710417/10000000000) := cos_encl2 _ (633/128) (isub (429888993/2000000000) (2466710417/10000000000) (imul_nn (2307924601/10000000000) (2308230781/10000000000) pt47.1 hd4.1 (by norm_num)) (imul_nx (-39619909/2500000000) (39619909/2500000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9767553393/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9691070729/10000000000) := sin_encl2 _ (633/128) (iadd (-9767553393/10000000000) (-9691070729/10000000000) (imul_py (-9729957383/10000000000) (-9728666739/10000000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-3759601/1000000000) (3759601/1000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (429888993/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2466710417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9767553393/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9691070729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (985524547/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (295266339/2500000000) := imul_nn (985524547/10000000000) (295266339/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-4676722019/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4443374103/10000000000) := imul_px (-4676722019/10000000000) (-4443374103/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (6916394673/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3742093123/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5910203663/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5277495317/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp66 rp67 h1 h2
  have hx5r : (3287941634002578495471/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41143509849696840861/1177600000000000000) := imul_nn (3287941634002578495471/94208000000000000000) (41143509849696840861/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3654229/1048576) (3693995/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (897/256) (19883/1048576) (by norm_num) hx5
  have hc5r : (-1883600261/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4640951811/5000000000) := cos_encl2 _ (897/256) (isub (-1883600261/2000000000) (-4640951811/5000000000) (imul_py (-9350792993/10000000000) (-4674555967/5000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-8401039/1250000000) (8401039/1250000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3721694623/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3366439699/10000000000) := sin_encl2 _ (897/256) (iadd (-3721694623/10000000000) (-3366439699/10000000000) (imul_py (-3544385761/10000000000) (-3543748561/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-88654431/5000000000) (88654431/5000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1883600261/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4640951811/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3721694623/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3366439699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4005263221/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-938439439/2500000000) := imul_px (-4005263221/10000000000) (-938439439/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-791376329/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-42545149/312500000) := imul_px (-791376329/5000000000) (-42545149/312500000) hp5 hs5 (by norm_num)
  have hS5 : (727782863/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (373042849/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7492956321/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1327788017/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6r : (3660408712557185443473/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (91608719790843654171/2355200000000000000) := imul_nn (3660408712557185443473/94208000000000000000) (91608719790843654171/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (302849/262144) (313855/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (2409/2048) (5503/262144) (by norm_num) hx6
  have hc6r : (3649070661/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (31543047/78125000) := cos_encl2 _ (2409/2048) (isub (3649070661/10000000000) (31543047/78125000) (imul_nn (12008959/31250000) (3843713797/10000000000) pt49.1 hd6.1 (by norm_num)) (imul_px (-193796219/10000000000) (193796219/10000000000) pt49.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9149063113/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9312473853/10000000000) := sin_encl2 _ (2409/2048) (iadd (9149063113/10000000000) (9312473853/10000000000) (imul_nn (4614875713/5000000000) (461589277/500000000) pt49.2 hd6.1 (by norm_num)) (imul_px (-80688313/10000000000) (80688313/10000000000) pt49.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3649070661/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (31543047/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9149063113/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9312473853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (266380251/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (389637683/2500000000) := imul_nn (266380251/2000000000) (389637683/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3339384129/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (449347583/1250000000) := imul_nn (3339384129/10000000000) (449347583/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (4243032707/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2644489611/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-129799131/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3044159421/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (3975325140335128566027/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (124362631148644733589/2944000000000000000) := imul_nn (3975325140335128566027/94208000000000000000) (124362631148644733589/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1179177/262144) (1191127/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (9259/2048) (5975/262144) (by norm_num) hx7
  have hc7r : (-425206313/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-419501237/2500000000) := cos_encl2 _ (9259/2048) (isub (-425206313/2000000000) (-419501237/2500000000) (imul_py (-47556633/250000000) (-1901771193/10000000000) pt50.1 hd7.1 (by norm_num)) (imul_nx (-44753249/2000000000) (44753249/2000000000) pt50.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-493038011/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9771494119/10000000000) := sin_encl2 _ (9259/2048) (iadd (-493038011/500000000) (-9771494119/10000000000) (imul_py (-2454350559/2500000000) (-9814852103/10000000000) pt50.2 hd7.1 (by norm_num)) (imul_nx (-1354937/312500000) (1354937/312500000) pt50.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-425206313/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-419501237/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-493038011/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9771494119/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-756156217/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-561597831/10000000000) := imul_px (-756156217/10000000000) (-561597831/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3507132851/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-327034191/1000000000) := imul_px (-3507132851/10000000000) (-327034191/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (348687649/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4727381391/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7660705043/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-6314501331/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8r : (4248118158235868678613/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (531586356273719369553/11776000000000000000) := imul_nn (4248118158235868678613/94208000000000000000) (531586356273719369553/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1164249/1048576) (1215527/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (581/512) (25639/1048576) (by norm_num) hx8
  have hc8r : (2000275791/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4445083693/10000000000) := cos_encl2 _ (581/512) (isub (2000275791/5000000000) (4445083693/10000000000) (imul_nn (33777491/80000000) (42234489/100000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-221634793/10000000000) (221634793/10000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (8958373867/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167620753/10000000000) := sin_encl2 _ (581/512) (iadd (8958373867/10000000000) (9167620753/10000000000) (imul_nn (9061642497/10000000000) (9064352123/10000000000) pt51.2 hd8.1 (by norm_num)) (imul_px (-10326863/1000000000) (10326863/1000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (2000275791/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4445083693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (8958373867/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9167620753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (155253567/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (29453953/200000000) := imul_nn (155253567/1250000000) (29453953/200000000) hp8 hc8 (by norm_num)
  have hi8 : (2781255473/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (607463637/2000000000) := imul_nn (2781255473/10000000000) (607463637/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (2364452513/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6200079041/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-487944957/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1638591573/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9r : (1122184663239439260573/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (561696293725881718929/11776000000000000000) := imul_nn (1122184663239439260573/23552000000000000000) (561696293725881718929/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3842771/1048576) (3896621/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3779/1024) (26925/1048576) (by norm_num) hx9
  have hc9r : (-1083159677/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8394546309/10000000000) := cos_encl2 _ (3779/1024) (isub (-1083159677/1250000000) (-8394546309/10000000000) (imul_py (-853131813/1000000000) (-1705701119/2000000000) pt52.1 hd9.1 (by norm_num)) (imul_nx (-66979643/5000000000) (66979643/5000000000) pt52.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1359004663/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4996169837/10000000000) := sin_encl2 _ (3779/1024) (iadd (-1359004663/2500000000) (-4996169837/10000000000) (imul_py (-2608477093/5000000000) (-5215234303/10000000000) pt52.2 hd9.1 (by norm_num)) (imul_nx (-109532233/5000000000) (109532233/5000000000) pt52.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1083159677/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8394546309/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1359004663/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4996169837/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1348376919/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-487826689/2000000000) := imul_px (-1348376919/5000000000) (-487826689/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-67670559/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1451695481/10000000000) := imul_px (-67670559/400000000) (-1451695481/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (508037797/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (940236399/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1314242709/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4728878627/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (470398102008183332943/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (12796316317133325117/256000000000000000) := imul_nn (470398102008183332943/9420800000000000000) (12796316317133325117/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6238567/1048576) (6295193/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (765/128) (28313/1048576) (by norm_num) hx10
  have hc10r : (4724303643/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (600942809/625000000) := cos_encl2 _ (765/128) (isub (4724303643/5000000000) (600942809/625000000) (imul_nn (9530108441/10000000000) (9533583789/10000000000) pt53.1 hd10.1 (by norm_num)) (imul_nx (-16300231/2000000000) (16300231/2000000000) pt53.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3275826817/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1379943319/5000000000) := sin_encl2 _ (765/128) (iadd (-3275826817/10000000000) (-1379943319/5000000000) (imul_py (-3018406889/10000000000) (-1508653283/5000000000) pt53.2 hd10.1 (by norm_num)) (imul_px (-32177491/1250000000) (32177491/1250000000) pt53.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4724303643/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (600942809/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3275826817/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1379943319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (258742361/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1414729177/5000000000) := imul_nn (258742361/1000000000) (1414729177/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-963986861/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-4723577/62500000) := imul_px (-963986861/10000000000) (-4723577/62500000) hp10 hs10 (by norm_num)
  have hS10 : (2309787399/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (131808079/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3767600203/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-5484650947/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp78 rp79 h1 h2
  have hx11r : (2449345712718212142621/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (612995549643130794057/11776000000000000000) := imul_nn (2449345712718212142621/47104000000000000000) (612995549643130794057/11776000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1817381/1048576) (1876187/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3607/2048) (29403/1048576) (by norm_num) hx11
  have hc11r : (-271023967/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-808384113/5000000000) := cos_encl2 _ (3607/2048) (isub (-271023967/1250000000) (-808384113/5000000000) (imul_py (-378570413/2000000000) (-1892107897/10000000000) pt54.1 hd11.1 (by norm_num)) (imul_px (-275339671/10000000000) (275339671/10000000000) pt54.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2440570969/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (246807469/250000000) := sin_encl2 _ (3607/2048) (iadd (2440570969/2500000000) (246807469/250000000) (imul_nn (78522889/80000000) (9819221511/10000000000) pt54.2 hd11.1 (by norm_num)) (imul_nx (-53077249/10000000000) (53077249/10000000000) pt54.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-271023967/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-808384113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2440570969/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (246807469/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-303269023/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-10490693/250000000) := imul_px (-303269023/5000000000) (-10490693/250000000) hp11 hc11 (by norm_num)
  have hi11 : (2533773773/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2761713689/10000000000) := imul_nn (2533773773/10000000000) (2761713689/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (250814797/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (617077623/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5001426633/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1361468629/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp80 rp81 h1 h2
  have hx12r : (5076448098636438234519/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (635239051045382817627/11776000000000000000) := imul_nn (5076448098636438234519/94208000000000000000) (635239051045382817627/11776000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (474453/131072) (482091/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (7473/2048) (3819/131072) (by norm_num) hx12
  have hc12r : (-2220498241/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4297581571/5000000000) := cos_encl2 _ (7473/2048) (isub (-2220498241/2500000000) (-4297581571/5000000000) (imul_py (-874043309/1000000000) (-1092090377/1250000000) pt55.1 hd12.1 (by norm_num)) (imul_nx (-70779937/5000000000) (70779937/5000000000) pt55.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-5113147163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-920350171/2000000000) := sin_encl2 _ (7473/2048) (iadd (-5113147163/10000000000) (-920350171/2000000000) (imul_py (-971696031/2000000000) (-4856417863/10000000000) pt55.2 hd12.1 (by norm_num)) (imul_nx (-994793/39062500) (994793/39062500) pt55.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2220498241/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4297581571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-5113147163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-920350171/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1186221027/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2124293067/10000000000) := imul_px (-1186221027/5000000000) (-2124293067/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-682878573/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-568660959/5000000000) := imul_px (-682878573/5000000000) (-568660959/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (820297349/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4046483163/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-6367183779/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-482532397/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (5239968386697904684887/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (65570108879233814277/1177600000000000000) := imul_nn (5239968386697904684887/94208000000000000000) (65570108879233814277/1177600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2807971/524288) (2839389/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (5515/1024) (15709/524288) (by norm_num) hx13
  have hc13r : (5999081177/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (258813429/400000000) := cos_encl2 _ (5515/1024) (isub (5999081177/10000000000) (258813429/400000000) (imul_nn (1558327207/2500000000) (3118054037/5000000000) pt56.1 hd13.1 (by norm_num)) (imul_nx (-234227651/10000000000) (234227651/10000000000) pt56.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4002099661/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7626991021/10000000000) := sin_encl2 _ (5515/1024) (iadd (-4002099661/5000000000) (-7626991021/10000000000) (imul_py (-3908674843/5000000000) (-7813840657/10000000000) pt56.2 hd13.1 (by norm_num)) (imul_px (-46712409/2500000000) (46712409/2500000000) pt56.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (5999081177/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (258813429/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4002099661/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7626991021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (177174567/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (828160879/5000000000) := imul_nn (177174567/1250000000) (828160879/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2048970881/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-360404213/2000000000) := imul_px (-2048970881/10000000000) (-360404213/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (1528995617/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (5702804921/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-420807733/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-5662280241/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14r : (67392056580179741427/1177600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (84330747085717935141/1472000000000000000) := imul_nn (67392056580179741427/1177600000000000000) (84330747085717935141/1472000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (89081/131072) (97159/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (1455/2048) (4039/131072) (by norm_num) hx14
  have hc14r : (7376122283/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3890829091/5000000000) := cos_encl2 _ (1455/2048) (isub (7376122283/10000000000) (3890829091/5000000000) (imul_nn (7577090629/10000000000) (1895172459/2500000000) pt57.1 hd14.1 (by norm_num)) (imul_px (-100484173/5000000000) (100484173/5000000000) pt57.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (6285047421/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (6755343659/10000000000) := sin_encl2 _ (1455/2048) (iadd (6285047421/10000000000) (6755343659/10000000000) (imul_nn (6518647323/10000000000) (6521743757/10000000000) pt57.2 hd14.1 (by norm_num)) (imul_px (-116799951/5000000000) (116799951/5000000000) pt57.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7376122283/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3890829091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (6285047421/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (6755343659/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (835797057/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (95755093/500000000) := imul_nn (835797057/5000000000) (95755093/500000000) hp14 hc14 (by norm_num)
  have hi14 : (356083043/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (103907571/625000000) := imul_nn (356083043/2500000000) (103907571/625000000) hp14 hs14 (by norm_num)
  have hS14 : (1182396337/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7617906781/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-873977811/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-799951821/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-892723451/2500000000) (-2069193589/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-9486362671/625000000) (-86735307749/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (5850579399/2500000000) (670285651/250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-2061724671/156250000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-30996537649/5000000000) := iadd (-2061724671/156250000) (-30996537649/5000000000) (iadd (-7767634827/500000000) (-44402250669/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (102561686821/10000000000) (165373137873/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (109368413/625000000) (409677099/1250000000) hM hI14 (by norm_num)
  have f3 := icmul (2492581301/1250000000) (727352997/312500000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (608071793/80000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (143682592857/10000000000) := isub (608071793/80000000) (143682592857/10000000000) (isub (99284270029/10000000000) (32724648653/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-897703997/10000000000) (-91415303/1250000000) hM hr14 (by norm_num)
  have u2 := imul_nn (30886832439/10000000000) (9022699573/2500000000) hT hi14 (by norm_num)
  have hY := iadd (14994564221/5000000000) (8839868967/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1132773141/312500000) (41573940591/10000000000) hT hr14 (by norm_num)
  have v2 := imul_py (-779306783/10000000000) (-24925813/400000000) hM hi14 (by norm_num)
  have hYI := isub (36871885837/10000000000) (21176623687/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-294700970501/625000000) (-4704774106537/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (677660403/500000000) (27135593581/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-903011802801/10000000000) (-393223635209/5000000000) hw hr14 (by norm_num)
  have g2 := imul_nn (1930427027/10000000000) (4511349787/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-450540687887/5000000000) (-781935920631/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2265546281/10000000000) (2598371287/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-783914547613/10000000000) (-670116112193/10000000000) hw hi14 (by norm_num)
  have hZI := isub (336190829237/5000000000) (789111290187/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-9687106031/625000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-40821009999/5000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (29417311107/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (129943740953/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (40821009999/5000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (40821009999/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (29417311107/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (17/32) (9/16) (255639/11776) (2064475/8388608) (40821009999/5000000000) (29417311107/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (509079/23552) ≤ t) (h4 : t ≤ (2038515/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (509079/23552) ≤ t ∧ t ≤ (2038515/94208) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp89 rp90 h1 h2
  have hx2r : (176433336765901144053/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (141299092478096852151/9420800000000000000) := imul_nn (176433336765901144053/11776000000000000000) (141299092478096852151/9420800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2533441/1048576) (2550719/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4965/2048) (8639/1048576) (by norm_num) hx2
  have hc2r : (-1518029163/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7481577201/10000000000) := cos_encl2 _ (4965/2048) (isub (-1518029163/2000000000) (-7481577201/10000000000) (imul_py (-753598939/1000000000) (-3767866813/5000000000) pt88.1 hd2.1 (by norm_num)) (imul_px (-2166257/400000000) (2166257/400000000) pt88.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1627758603/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6635432411/10000000000) := sin_encl2 _ (4965/2048) (iadd (1627758603/2500000000) (6635432411/10000000000) (imul_nn (1314624373/2000000000) (3286672479/5000000000) pt88.2 hd2.1 (by norm_num)) (imul_nx (-62087453/10000000000) (62087453/10000000000) pt88.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1518029163/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7481577201/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1627758603/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6635432411/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-128487487/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-123935723/250000000) := imul_px (-128487487/250000000) (-123935723/250000000) hp2 hc2 (by norm_num)
  have hi2 : (4314329643/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (11232591/25000000) := imul_nn (4314329643/10000000000) (11232591/25000000) hp2 hs2 (by norm_num)
  have hS2 : (121512513/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (126064277/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4314329643/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (11232591/25000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp92 rp93 h1 h2
  have hx3r : (279640222651199154531/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (447907525927216899297/18841600000000000000) := imul_nn (279640222651199154531/11776000000000000000) (447907525927216899297/18841600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (320905/65536) (322615/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (10055/2048) (855/65536) (by norm_num) hx3
  have hc3r : (73276773/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2087950393/10000000000) := cos_encl2 _ (10055/2048) (isub (73276773/400000000) (2087950393/10000000000) (imul_nn (1959851457/10000000000) (1960018261/10000000000) pt91.1 hd3.1 (by norm_num)) (imul_nx (-31983033/2500000000) (31983033/2500000000) pt91.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9831606223/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9779629869/10000000000) := sin_encl2 _ (10055/2048) (iadd (-9831606223/10000000000) (-9779629869/10000000000) (imul_py (-4903017653/5000000000) (-4902600393/5000000000) pt91.2 hd3.1 (by norm_num)) (imul_px (-25570917/10000000000) (25570917/10000000000) pt91.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (73276773/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2087950393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9831606223/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9779629869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (119268429/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (562742367/5000000000) := imul_nn (119268429/1250000000) (562742367/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2649804983/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5093678857/10000000000) := imul_px (-2649804983/5000000000) (-5093678857/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (363415497/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3084027907/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-985280323/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-600642457/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp95 rp96 h1 h2
  have hx4r : (352866673532039009841/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (28259818495601268417/942080000000000000) := imul_nn (352866673532039009841/11776000000000000000) (28259818495601268417/942080000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5066473/1048576) (5100823/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9929/2048) (17175/1048576) (by norm_num) hx4
  have hc4r : (148865173/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1515676047/10000000000) := cos_encl2 _ (9929/2048) (isub (148865173/1250000000) (1515676047/10000000000) (imul_nn (676603971/5000000000) (1353389489/10000000000) pt94.1 hd4.1 (by norm_num)) (imul_nx (-81143279/5000000000) (81143279/5000000000) pt94.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1986032247/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9884496861/10000000000) := sin_encl2 _ (9929/2048) (iadd (-1986032247/2000000000) (-9884496861/10000000000) (imul_py (-4953996793/5000000000) (-990666451/1000000000) pt94.2 hd4.1 (by norm_num)) (imul_px (-22167649/10000000000) (22167649/10000000000) pt94.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (148865173/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1515676047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1986032247/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9884496861/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (130722347/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (347470381/5000000000) := imul_nn (130722347/2500000000) (347470381/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4553000509/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4339915791/10000000000) := imul_px (-4553000509/10000000000) (-4339915791/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (316876867/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (214468643/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-43267819/78125000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-617569781/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp98 rp99 h1 h2
  have hx5r : (819331043023564223193/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (65617266521348272797/1884160000000000000) := imul_nn (819331043023564223193/23552000000000000000) (65617266521348272797/1884160000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (884013/262144) (893907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6945/2048) (4947/262144) (by norm_num) hx5
  have hc5r : (-1947381959/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9641982897/10000000000) := cos_encl2 _ (6945/2048) (isub (-1947381959/2000000000) (-9641982897/10000000000) (imul_py (-969030909/1000000000) (-4844291801/5000000000) pt97.1 hd5.1 (by norm_num)) (imul_nx (-9320141/2000000000) (9320141/2000000000) pt97.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2652263413/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2286086099/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2652263413/10000000000) (-2286086099/10000000000) (imul_py (-2469394611/10000000000) (-2468954901/10000000000) pt97.2 hd5.1 (by norm_num)) (imul_nx (-91434401/5000000000) (91434401/5000000000) pt97.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1947381959/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9641982897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2652263413/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2286086099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3937772799/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-463513883/1250000000) := imul_px (-3937772799/10000000000) (-463513883/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-8379849/78125000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-879182347/10000000000) := imul_px (-8379849/78125000) (-879182347/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2399764541/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (394360689/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-12911917/19531250) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1163948119/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp101 rp102 h1 h2
  have hx6r : (912147118834673531559/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (146101142176609712667/3768320000000000000) := imul_nn (912147118834673531559/23552000000000000000) (146101142176609712667/3768320000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (67487/65536) (70241/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (269/256) (1377/65536) (by norm_num) hx6
  have hc6r : (598187051/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (643908899/1250000000) := cos_encl2 _ (269/256) (isub (598187051/1250000000) (643908899/1250000000) (imul_nn (2483917691/5000000000) (2484466109/5000000000) pt100.1 hd6.1 (by norm_num)) (imul_px (-91169487/5000000000) (91169487/5000000000) pt100.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (85717973/100000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (878252087/1000000000) := sin_encl2 _ (269/256) (iadd (85717973/100000000) (878252087/1000000000) (imul_nn (8676201287/10000000000) (8678116883/10000000000) pt100.2 hd6.1 (by norm_num)) (imul_px (-104403987/10000000000) (104403987/10000000000) pt100.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (598187051/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (643908899/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (85717973/100000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (878252087/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1651579709/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (94010103/500000000) := imul_nn (1651579709/10000000000) (94010103/500000000) hp6 hc6 (by norm_num)
  have hi6 : (1479157571/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1602799893/5000000000) := imul_nn (1479157571/5000000000) (1602799893/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (16205377/40000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1258771893/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1826293181/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2614140809/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp104 rp105 h1 h2
  have hx7r : (990621992770454206941/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (198338351375165384853/4710400000000000000) := imul_nn (990621992770454206941/23552000000000000000) (198338351375165384853/4710400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4573825/1048576) (4621695/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2245/512) (23935/1048576) (by norm_num) hx7
  have hc7r : (-3434057741/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-750244527/2500000000) := cos_encl2 _ (2245/512) (isub (-3434057741/10000000000) (-750244527/2500000000) (imul_py (-321793709/1000000000) (-3217098759/10000000000) pt103.1 hd7.1 (by norm_num)) (imul_nx (-216120651/10000000000) (216120651/10000000000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-238538783/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4696089097/5000000000) := sin_encl2 _ (2245/512) (iadd (-238538783/250000000) (-4696089097/5000000000) (imul_py (-9468098061/10000000000) (-9465631453/10000000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-73453259/10000000000) (73453259/10000000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3434057741/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-750244527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-238538783/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4696089097/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-229863577/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-23627931/250000000) := imul_px (-229863577/2000000000) (-23627931/250000000) hp7 hc7 (by norm_num)
  have hi7 : (-3193387069/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2957938783/10000000000) := imul_px (-3193387069/10000000000) (-2957938783/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (580405273/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1022492583/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6845973431/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-696509949/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (1058600020596353242179/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (847794554867857440081/18841600000000000000) := imul_nn (1058600020596353242179/23552000000000000000) (847794554867857440081/18841600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1011785/1048576) (1062839/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1013/1024) (25527/1048576) (by norm_num) hx8
  have hc8r : (264402377/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (284826433/500000000) := cos_encl2 _ (1013/1024) (isub (264402377/500000000) (284826433/500000000) (imul_nn (219658969/400000000) (219724079/400000000) pt106.1 hd8.1 (by norm_num)) (imul_px (-40685337/2000000000) (40685337/2000000000) pt106.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4109991253/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2122477923/2500000000) := sin_encl2 _ (1013/1024) (iadd (4109991253/5000000000) (2122477923/2500000000) (imul_nn (8353709021/10000000000) (8356185177/10000000000) pt106.2 hd8.1 (by norm_num)) (imul_px (-26745303/2000000000) (26745303/2000000000) pt106.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (264402377/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (284826433/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4109991253/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2122477923/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (769228601/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (176857061/1000000000) := imul_nn (769228601/5000000000) (176857061/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (597862027/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2635817213/10000000000) := imul_nn (597862027/2500000000) (2635817213/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4440483567/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2929270471/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4454525323/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2936262379/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp110 rp111 h1 h2
  have hx9r : (279640222651317260859/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (895815051854072166033/18841600000000000000) := imul_nn (279640222651317260859/5888000000000000000) (895815051854072166033/18841600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3681489/1048576) (3735343/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7243/2048) (26927/1048576) (by norm_num) hx9
  have hc9r : (-93286801/100000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-365119561/400000000) := cos_encl2 _ (7243/2048) (isub (-93286801/100000000) (-365119561/400000000) (imul_py (-46149281/50000000) (-369072517/400000000) pt109.1 hd9.1 (by norm_num)) (imul_nx (-988239/100000000) (988239/100000000) pt109.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4085363297/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3610056601/10000000000) := sin_encl2 _ (7243/2048) (iadd (-4085363297/10000000000) (-3610056601/10000000000) (imul_py (-3848344389/10000000000) (-3847075509/10000000000) pt109.2 hd9.1 (by norm_num)) (imul_nx (-59254727/2500000000) (59254727/2500000000) pt109.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-93286801/100000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-365119561/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4085363297/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3610056601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1355279853/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2476243497/10000000000) := imul_px (-1355279853/5000000000) (-2476243497/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-47482049/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-244834299/2500000000) := imul_px (-47482049/400000000) (-244834299/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1729923861/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (676459489/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1410394137/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-156623983/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10r : (117219771655583944569/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (20408061960202504509/409600000000000000) := imul_nn (117219771655583944569/2355200000000000000) (20408061960202504509/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3034747/524288) (3063173/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (5955/1024) (14213/524288) (by norm_num) hx10
  have hc10r : (8800314249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9048055747/10000000000) := cos_encl2 _ (5955/1024) (isub (8800314249/10000000000) (9048055747/10000000000) (imul_nn (8922545087/10000000000) (8925824909/10000000000) pt112.1 hd10.1 (by norm_num)) (imul_nx (-61115419/5000000000) (61115419/5000000000) pt112.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-4750812773/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4265213001/10000000000) := sin_encl2 _ (5955/1024) (iadd (-4750812773/10000000000) (-4265213001/10000000000) (imul_py (-4508841281/10000000000) (-4507184493/10000000000) pt112.2 hd10.1 (by norm_num)) (imul_px (-60492873/2500000000) (60492873/2500000000) pt112.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8800314249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9048055747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-4750812773/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4265213001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (560644977/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1238869277/5000000000) := imul_nn (560644977/2500000000) (1238869277/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-130097253/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1086902207/10000000000) := imul_px (-130097253/1000000000) (-1086902207/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3972503769/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5860035999/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3471274539/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2501250891/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp116 rp117 h1 h2
  have hx11r : (610359063790222451643/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (977629096406077922889/18841600000000000000) := imul_nn (610359063790222451643/11776000000000000000) (977629096406077922889/18841600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1641295/1048576) (1700017/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3263/2048) (29361/1048576) (by norm_num) hx11
  have hc11r : (-126143171/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (553907/100000000) := cos_encl2 _ (3263/2048) (isub (-126143171/2500000000) (553907/100000000) (imul_py (-14039689/625000000) (-2806837/125000000) pt115.1 hd11.1 (by norm_num)) (imul_px (-13996883/500000000) (13996883/500000000) pt115.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (312102107/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000753321/2000000000) := sin_encl2 _ (3263/2048) (iadd (312102107/312500000) (2000753321/2000000000) (imul_nn (624597337/625000000) (9997476637/10000000000) pt115.2 hd11.1 (by norm_num)) (imul_nx (-393123/625000000) (393123/625000000) pt115.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-126143171/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (553907/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (312102107/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000753321/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-26192119/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (359413/250000000) := imul_px (-26192119/2000000000) (359413/250000000) hp11 hc11 (by norm_num)
  have hi11 : (2405024709/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (259645293/1000000000) := imul_nn (2405024709/10000000000) (259645293/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1920771587/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5874412519/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4537524369/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-601512213/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp119 rp120 h1 h2
  have hx12r : (1265013792366948244977/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1013103895838881042779/18841600000000000000) := imul_nn (1265013792366948244977/23552000000000000000) (1013103895838881042779/18841600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3613429/1048576) (3674379/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (7117/2048) (30475/1048576) (by norm_num) hx12
  have hc12r : (-9544148107/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4674938251/5000000000) := cos_encl2 _ (7117/2048) (isub (-9544148107/10000000000) (-4674938251/5000000000) (imul_py (-9449007631/10000000000) (-4722508489/5000000000) pt118.1 hd12.1 (by norm_num)) (imul_nx (-23785119/2500000000) (23785119/2500000000) pt118.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1774093877/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1498783971/5000000000) := sin_encl2 _ (7117/2048) (iadd (-1774093877/5000000000) (-1498783971/5000000000) (imul_py (-3273569121/10000000000) (-130887463/400000000) pt118.2 hd12.1 (by norm_num)) (imul_nx (-274618633/10000000000) (274618633/10000000000) pt118.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9544148107/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4674938251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1774093877/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1498783971/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-117941869/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2138167791/10000000000) := imul_px (-117941869/500000000) (-2138167791/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-876935041/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-68549603/1000000000) := imul_px (-876935041/10000000000) (-68549603/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (741352897/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (467030591/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-541445941/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1545772441/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp122 rp123 h1 h2
  have hx13r : (1305761853946684278321/23552000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (104573754788550509829/1884160000000000000) := imul_nn (1305761853946684278321/23552000000000000000) (104573754788550509829/1884160000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5427487/1048576) (5490401/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5331/1024) (31457/1048576) (by norm_num) hx13
  have hc13r : (279516277/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (312671819/625000000) := cos_encl2 _ (5331/1024) (isub (279516277/625000000) (312671819/625000000) (imul_nn (296027413/625000000) (296160683/625000000) pt121.1 hd13.1 (by norm_num)) (imul_nx (-515973/19531250) (515973/19531250) pt121.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-13981521/15625000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346395963/400000000) := sin_encl2 _ (5331/1024) (iadd (-13981521/15625000) (-346395963/400000000) (imul_py (-8806017577/10000000000) (-4401027469/5000000000) pt121.2 hd13.1 (by norm_num)) (imul_px (-142155863/10000000000) (142155863/10000000000) pt121.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (279516277/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (312671819/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-13981521/15625000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-346395963/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (9752657/100000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1181995707/10000000000) := imul_nn (9752657/100000000) (1181995707/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2114178099/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-29507249/156250000) := imul_px (-2114178099/10000000000) (-29507249/156250000) hp13 hs13 (by norm_num)
  have hS13 : (1228985747/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (983648087/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-7528637509/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-2490004409/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp125 rp126 h1 h2
  have hx14r : (16793608328784105141/294400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (134493948807061752357/2355200000000000000) := imul_nn (16793608328784105141/294400000000000000) (134493948807061752357/2355200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (518869/1048576) (583979/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1077/2048) (32555/1048576) (by norm_num) hx14
  have hc14r : (4244407771/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2201169471/2500000000) := cos_encl2 _ (1077/2048) (isub (4244407771/5000000000) (2201169471/2500000000) (imul_nn (8644662543/10000000000) (8648830883/10000000000) pt124.1 hd14.1 (by norm_num)) (imul_px (-155847001/10000000000) (155847001/10000000000) pt124.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (4748795109/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (5288252603/10000000000) := sin_encl2 _ (1077/2048) (iadd (4748795109/10000000000) (5288252603/10000000000) (imul_nn (1003462843/2000000000) (5019733497/10000000000) pt124.2 hd14.1 (by norm_num)) (imul_px (-134259553/5000000000) (134259553/5000000000) pt124.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4244407771/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2201169471/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (4748795109/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (5288252603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (442866891/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (498834839/2500000000) := imul_nn (442866891/2500000000) (498834839/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (990990611/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (299609443/2500000000) := imul_nn (990990611/10000000000) (299609443/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (2114719529/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6913579791/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3268823449/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1890785523/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-3024691159/10000000000) (-1718209617/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-141464538747/10000000000) (-81739062777/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (3100068237/1250000000) (3491843873/1250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-11968868401/1000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-5552252141/1000000000) := iadd (-11968868401/1000000000) (-5552252141/1000000000) (iadd (-72244614953/5000000000) (-41728636197/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (91419777777/10000000000) (149599143467/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (1536263237/10000000000) (1430110259/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (6936934277/5000000000) (2097266101/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (71781428451/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (33547252919/2500000000) := isub (71781428451/10000000000) (33547252919/2500000000) (isub (88559557259/10000000000) (14806288023/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-872960969/10000000000) (-719658697/10000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (2142036809/1000000000) (12966167283/5000000000) hT hi14 (by norm_num)
  have hY := iadd (20547407121/10000000000) (25212675869/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (19145230469/5000000000) (43176048821/10000000000) hT hr14 (by norm_num)
  have v2 := imul_py (-262158263/5000000000) (-80517987/2000000000) hM hi14 (by norm_num)
  have hYI := isub (38693050873/10000000000) (43700365347/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1171205597981/2500000000) (-4674413661289/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (13509441873/5000000000) (1267877869/312500000) hT h2s (by norm_num)
  have g1 := imul_py (-116847631181/1250000000) (-828057218169/10000000000) hw hr14 (by norm_num)
  have g2 := imul_nn (2677546011/10000000000) (1215578183/2500000000) hwi hi14 (by norm_num)
  have hZ := iadd (-932103503437/10000000000) (-823194905437/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4786307617/10000000000) (4047754577/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-7018085137/125000000) (-231615002513/5000000000) hw hi14 (by norm_num)
  have hZI := isub (468016312643/10000000000) (284771160057/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-27568651417/2000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-14139238929/2000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (52717057161/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (59116309549/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14139238929/2000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (14139238929/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (52717057161/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (9/16) (19/32) (2038515/94208) (3802097/16777216) (14139238929/2000000000) (52717057161/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (2038515/94208) ≤ t) (h4 : t ≤ (1020357/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2038515/94208) ≤ t ∧ t ≤ (1020357/47104) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp89 rp90 h1 h2
  have hx2r : (141299092477725842421/9420800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (353628788857755448869/23552000000000000000) := imul_nn (141299092477725842421/9420800000000000000) (353628788857755448869/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2550407/1048576) (2567545/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2499/1024) (8569/1048576) (by norm_num) hx2
  have hc2r : (-384682151/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-379397559/500000000) := cos_encl2 _ (2499/1024) (isub (-384682151/500000000) (-379397559/500000000) (imul_py (-764092467/1000000000) (-764066953/1000000000) pt127.1 hd2.1 (by norm_num)) (imul_px (-1054367/200000000) (1054367/200000000) pt127.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3194205027/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1628377319/2500000000) := sin_encl2 _ (2499/1024) (iadd (3194205027/5000000000) (1628377319/2500000000) (imul_nn (161271299/250000000) (645106737/1000000000) pt127.2 hd2.1 (by norm_num)) (imul_nx (-31220953/5000000000) (31220953/5000000000) pt127.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-384682151/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-379397559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3194205027/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1628377319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-208383213/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-20111657/40000000) := imul_px (-208383213/400000000) (-20111657/40000000) hp2 hc2 (by norm_num)
  have hi2 : (1058269129/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4410478843/10000000000) := imul_nn (1058269129/2500000000) (4410478843/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (191616787/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (19888343/40000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1058269129/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4410478843/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp92 rp93 h1 h2
  have hx3r : (223953762963237236067/9420800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1120976739029433812643/47104000000000000000) := imul_nn (223953762963237236067/9420800000000000000) (1120976739029433812643/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5161833/1048576) (5188759/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2527/512) (13463/1048576) (by norm_num) hx3
  have hc3r : (1043855617/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (18268067/78125000) := cos_encl2 _ (2527/512) (isub (1043855617/5000000000) (18268067/78125000) (imul_nn (1106460349/5000000000) (276637889/1250000000) pt128.1 hd3.1 (by norm_num)) (imul_nx (-15651183/1250000000) (15651183/1250000000) pt128.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4890224559/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861407923/5000000000) := sin_encl2 _ (2527/512) (iadd (-4890224559/5000000000) (-4861407923/5000000000) (imul_py (-609502149/625000000) (-487561529/500000000) pt128.2 hd3.1 (by norm_num)) (imul_px (-14207367/5000000000) (14207367/5000000000) pt128.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1043855617/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (18268067/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4890224559/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4861407923/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (543687783/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (31510987/250000000) := imul_nn (543687783/5000000000) (31510987/250000000) hp3 hc3 (by norm_num)
  have hi3 : (-5272034339/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2532043757/5000000000) := imul_px (-5272034339/10000000000) (-2532043757/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (5877795241/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (623252523/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1038957823/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-653608671/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp95 rp96 h1 h2
  have hx4r : (282598184955641266737/9420800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70725757771505785923/2355200000000000000) := imul_nn (282598184955641266737/9420800000000000000) (70725757771505785923/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2550407/524288) (2567545/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2499/512) (8569/524288) (by norm_num) hx4
  have hc4r : (1515395229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (57433523/312500000) := cos_encl2 _ (2499/512) (isub (1515395229/10000000000) (57433523/312500000) (imul_nn (335304401/2000000000) (41918649/250000000) pt129.1 hd4.1 (by norm_num)) (imul_nx (-20140847/1250000000) (20140847/1250000000) pt129.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-617864301/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9829702371/10000000000) := sin_encl2 _ (2499/512) (iadd (-617864301/625000000) (-9829702371/10000000000) (imul_py (-9858423961/10000000000) (-4928553613/5000000000) pt129.2 hd4.1 (by norm_num)) (imul_px (-5480971/2000000000) (5480971/2000000000) pt129.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1515395229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (57433523/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-617864301/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9829702371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (665353813/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (210667161/2500000000) := imul_nn (665353813/10000000000) (210667161/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-4532673999/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1078964391/2500000000) := imul_px (-4532673999/10000000000) (-1078964391/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3271574527/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3537596937/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2785815911/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-993893247/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp98 rp99 h1 h2
  have hx5r : (656172665212739485401/18841600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (164220124001842909143/4710400000000000000) := imul_nn (656172665212739485401/18841600000000000000) (164220124001842909143/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3575445/1048576) (3615083/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3511/1024) (19819/1048576) (by norm_num) hx5
  have hc5r : (-9644164601/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9535400879/10000000000) := cos_encl2 _ (3511/1024) (isub (-9644164601/10000000000) (-9535400879/10000000000) (imul_py (-1198829911/1250000000) (-599307887/625000000) pt130.1 hd5.1 (by norm_num)) (imul_nx (-53525313/10000000000) (53525313/10000000000) pt130.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-753291997/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2650119271/10000000000) := sin_encl2 _ (3511/1024) (iadd (-753291997/2500000000) (-2650119271/10000000000) (imul_py (-2831896549/10000000000) (-283139071/1000000000) pt130.2 hd5.1 (by norm_num)) (imul_nx (-181271439/10000000000) (181271439/10000000000) pt130.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9644164601/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9535400879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-753291997/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2650119271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3900265057/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1833560891/5000000000) := imul_px (-3900265057/10000000000) (-1833560891/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1218576653/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-509591061/5000000000) := imul_px (-1218576653/10000000000) (-509591061/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2642883997/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (852018023/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-271608339/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5988648357/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp101 rp102 h1 h2
  have hx6r : (730505710882304913063/18841600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (365646863348807726673/9420800000000000000) := imul_nn (730505710882304913063/18841600000000000000) (365646863348807726673/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (561921/524288) (583935/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1119/1024) (11007/524288) (by norm_num) hx6
  have hc6r : (2206411699/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196663637/2500000000) := cos_encl2 _ (1119/1024) (isub (2206411699/5000000000) (1196663637/2500000000) (imul_nn (1149808019/2500000000) (460024587/1000000000) pt131.1 hd6.1 (by norm_num)) (imul_px (-93204339/5000000000) (93204339/5000000000) pt131.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8780526601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (70122189/78125000) := sin_encl2 _ (1119/1024) (iadd (8780526601/10000000000) (70122189/78125000) (imul_nn (8877105021/10000000000) (2219765443/2500000000) pt131.2 hd6.1 (by norm_num)) (imul_px (-4828921/500000000) (4828921/500000000) pt131.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2206411699/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1196663637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8780526601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (70122189/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (380740521/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1747117829/10000000000) := imul_nn (380740521/2500000000) (1747117829/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (15151761/50000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (819021973/2500000000) := imul_nn (15151761/50000000) (819021973/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (4165846081/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5155189921/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-150394251/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-542512093/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp104 rp105 h1 h2
  have hx7r : (793353405499917481437/18841600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (496380760490135286207/11776000000000000000) := imul_nn (793353405499917481437/18841600000000000000) (496380760490135286207/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4621453/1048576) (4669299/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (9073/2048) (23923/1048576) (by norm_num) hx7
  have hc7r : (-600788419/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1282486339/5000000000) := cos_encl2 _ (9073/2048) (isub (-600788419/2000000000) (-1282486339/5000000000) (imul_py (-2784819771/10000000000) (-1392047501/5000000000) pt132.1 hd7.1 (by norm_num)) (imul_nx (-54780581/2500000000) (54780581/2500000000) pt132.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9667949519/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9538379969/10000000000) := sin_encl2 _ (9073/2048) (iadd (-9667949519/10000000000) (-9538379969/10000000000) (imul_py (-192088291/200000000) (-4800957469/5000000000) pt132.2 hd7.1 (by norm_num)) (imul_nx (-63534969/10000000000) (63534969/10000000000) pt132.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-600788419/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1282486339/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9667949519/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9538379969/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1005365849/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-807803259/10000000000) := imul_px (-1005365849/10000000000) (-807803259/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-808922573/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-750995761/2500000000) := imul_px (-808922573/2500000000) (-750995761/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (395060029/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2173693331/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6995546567/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5716543509/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (847794554867112974403/18841600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2121772733144721559539/47104000000000000000) := imul_nn (847794554867112974403/18841600000000000000) (2121772733144721559539/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1062823/1048576) (1114201/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1063/1024) (25689/1048576) (by norm_num) hx8
  have hc8r : (608266751/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (528974237/1000000000) := cos_encl2 _ (1063/1024) (isub (608266751/1250000000) (528974237/1000000000) (imul_nn (1269294033/2500000000) (2539350123/5000000000) pt133.1 hd8.1 (by norm_num)) (imul_px (-52760531/2500000000) (52760531/2500000000) pt133.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4243664591/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (218468997/250000000) := sin_encl2 _ (1063/1024) (iadd (4243664591/5000000000) (218468997/250000000) (imul_nn (8611751953/10000000000) (8614337109/10000000000) pt133.2 hd8.1 (by norm_num)) (imul_px (-124422771/10000000000) (124422771/10000000000) pt133.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (608266751/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (528974237/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4243664591/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (218468997/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (88481841/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (821138929/5000000000) := imul_nn (88481841/625000000) (821138929/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (617306889/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2713075771/10000000000) := imul_nn (617306889/2500000000) (2713075771/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (572023711/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (149741613/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4526319011/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1501733869/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp110 rp111 h1 h2
  have hx9r : (223953762963331823163/4710400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2241953478057962568627/47104000000000000000) := imul_nn (223953762963331823163/4710400000000000000) (2241953478057962568627/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (933817/262144) (947271/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (1837/512) (6727/262144) (by norm_num) hx9
  have hc9r : (-4565637097/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4453389709/5000000000) := cos_encl2 _ (1837/512) (isub (-4565637097/5000000000) (-4453389709/5000000000) (imul_py (-9020511833/10000000000) (-9017541779/10000000000) pt134.1 hd9.1 (by norm_num)) (imul_nx (-110762361/10000000000) (110762361/10000000000) pt134.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-284235649/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2041695029/5000000000) := sin_encl2 _ (1837/512) (iadd (-284235649/625000000) (-2041695029/5000000000) (imul_py (-4316290803/10000000000) (-4314869639/10000000000) pt134.2 hd9.1 (by norm_num)) (imul_nx (-231479581/10000000000) (231479581/10000000000) pt134.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4565637097/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4453389709/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-284235649/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2041695029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-82912533/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2416233691/10000000000) := imul_px (-82912533/312500000) (-2416233691/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1321409141/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1107743233/10000000000) := imul_px (-1321409141/10000000000) (-1107743233/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (240373579/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3573430829/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-730966019/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4111210971/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10r : (93877085016856992633/1884160000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51075191689848607671/1024000000000000000) := imul_nn (93877085016856992633/1884160000000000000) (51075191689848607671/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (1531463/262144) (1545657/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (3005/512) (7097/262144) (by norm_num) hx10
  have hc10r : (452136861/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9263929279/10000000000) := cos_encl2 _ (3005/512) (isub (452136861/500000000) (9263929279/10000000000) (imul_nn (366066229/400000000) (4577505387/5000000000) pt135.1 hd10.1 (by norm_num)) (imul_nx (-21783701/2000000000) (21783701/2000000000) pt135.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1067751987/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886914037/5000000000) := sin_encl2 _ (3005/512) (iadd (-1067751987/2500000000) (-1886914037/5000000000) (imul_py (-4023155197/10000000000) (-160867233/400000000) pt135.2 hd10.1 (by norm_num)) (imul_px (-247852751/10000000000) (247852751/10000000000) pt135.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (452136861/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9263929279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1067751987/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1886914037/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2304356439/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (507370763/2000000000) := imul_nn (2304356439/10000000000) (507370763/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-116958177/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-961682819/10000000000) := imul_px (-116958177/1000000000) (-961682819/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4227345071/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1527571161/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3508654961/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-507289379/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp116 rp117 h1 h2
  have hx11r : (488814548202666117051/9420800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2446709226867637596891/47104000000000000000) := imul_nn (488814548202666117051/9420800000000000000) (2446709226867637596891/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (53125/32768) (54971/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (1689/1024) (923/32768) (by norm_num) hx11
  have hc11r : (-533087477/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-20169959/400000000) := cos_encl2 _ (1689/1024) (isub (-533087477/5000000000) (-20169959/400000000) (imul_py (-785367747/10000000000) (-392528091/5000000000) pt136.1 hd11.1 (by norm_num)) (imul_px (-280807207/10000000000) (280807207/10000000000) pt136.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4971517649/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497808549/2500000000) := sin_encl2 _ (1689/1024) (iadd (4971517649/5000000000) (2497808549/2500000000) (imul_nn (9965157321/10000000000) (9969112173/10000000000) pt136.2 hd11.1 (by norm_num)) (imul_nx (-22122023/10000000000) (22122023/10000000000) pt136.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-533087477/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-20169959/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4971517649/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2497808549/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-138361539/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-121427733/10000000000) := imul_px (-138361539/5000000000) (-121427733/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (598593303/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1296600087/5000000000) := imul_nn (598593303/2500000000) (1296600087/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3950621993/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5988856911/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-462293671/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-154980851/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp119 rp120 h1 h2
  have hx12r : (1013103895838134946289/18841600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2535491894458645494801/47104000000000000000) := imul_nn (1013103895838134946289/18841600000000000000) (2535491894458645494801/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3674249/1048576) (3735415/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1809/512) (30583/1048576) (by norm_num) hx12
  have hc12r : (-9354276677/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456385177/500000000) := cos_encl2 _ (1809/512) (isub (-9354276677/10000000000) (-456385177/500000000) (imul_py (-4621477891/5000000000) (-1847804887/2000000000) pt137.1 hd12.1 (by norm_num)) (imul_nx (-22264179/2000000000) (22264179/2000000000) pt137.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1021589177/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-886392277/2500000000) := sin_encl2 _ (1809/512) (iadd (-1021589177/2500000000) (-886392277/2500000000) (imul_py (-3816774611/10000000000) (-763030241/2000000000) pt137.2 hd12.1 (by norm_num)) (imul_nx (-269582097/10000000000) (269582097/10000000000) pt137.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9354276677/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-456385177/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1021589177/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-886392277/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2311910633/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1043680187/5000000000) := imul_px (-2311910633/10000000000) (-1043680187/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-252485891/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-405407583/5000000000) := imul_px (-252485891/2500000000) (-405407583/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (5120973/31250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3901496537/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2816440137/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1645254391/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp122 rp123 h1 h2
  have hx13r : (1045737547884758594097/18841600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (261716403153229268751/4710400000000000000) := imul_nn (1045737547884758594097/18841600000000000000) (261716403153229268751/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5490383/1048576) (5553457/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (10785/2048) (31537/1048576) (by norm_num) hx13
  have hc13r : (1250097479/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3446503/6250000) := cos_encl2 _ (10785/2048) (isub (1250097479/2500000000) (3446503/6250000) (imul_nn (5256208171/10000000000) (1051717309/2000000000) pt138.1 hd13.1 (by norm_num)) (imul_nx (-51163651/2000000000) (51163651/2000000000) pt138.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-270746159/312500000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4171857653/5000000000) := sin_encl2 _ (10785/2048) (iadd (-270746159/312500000) (-4171857653/5000000000) (imul_py (-8505719697/10000000000) (-8501872697/10000000000) pt138.2 hd13.1 (by norm_num)) (imul_px (-158157391/10000000000) (158157391/10000000000) pt138.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (1250097479/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3446503/6250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-270746159/312500000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4171857653/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (545217441/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1302884207/10000000000) := imul_nn (545217441/5000000000) (1302884207/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1023503809/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1819513751/10000000000) := imul_px (-1023503809/5000000000) (-1819513751/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (1364573121/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (650547593/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1919971973/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-5110022533/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp125 rp126 h1 h2
  have hx14r : (13449394880696838837/235520000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (336597577459393500783/5888000000000000000) := imul_nn (13449394880696838837/235520000000000000) (336597577459393500783/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (291731/524288) (324205/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (1203/2048) (16237/524288) (by norm_num) hx14
  have hc14r : (4074102743/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8495464921/10000000000) := cos_encl2 _ (1203/2048) (isub (4074102743/5000000000) (8495464921/10000000000) (imul_nn (207995983/250000000) (8323831087/10000000000) pt139.1 hd14.1 (by norm_num)) (imul_px (-85816917/5000000000) (85816917/5000000000) pt139.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (5281562897/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (22655439/39062500) := sin_encl2 _ (1203/2048) (iadd (5281562897/10000000000) (22655439/39062500) (imul_nn (5539348781/10000000000) (11084013/20000000) pt139.2 hd14.1 (by norm_num)) (imul_px (-64446471/2500000000) (64446471/2500000000) pt139.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4074102743/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (8495464921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (5281562897/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (22655439/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1700388193/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (962632349/5000000000) := imul_nn (1700388193/10000000000) (962632349/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (220433989/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (328591067/2500000000) := imul_nn (220433989/2000000000) (328591067/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (885906887/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3564822721/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-6577717947/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-759131653/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-3119219881/10000000000) (-449874591/2500000000) hM hS14 (by norm_num)
  have e2 := imul_px (-14248515097/1000000000) (-82132157651/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (11902717351/5000000000) (6738426443/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-121798936149/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-56977950243/10000000000) := iadd (-121798936149/10000000000) (-56977950243/10000000000) (iadd (-145604370851/10000000000) (-16786331203/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (47924127403/5000000000) (6177635559/400000000) hT hS14 (by norm_num)
  have f2 := imul_nx (154198617/1000000000) (1438875801/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (1543037923/1000000000) (2300137469/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (18642350863/2500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5498740943/400000000) := isub (18642350863/2500000000) (5498740943/400000000) (isub (23242625801/2500000000) (30579780561/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-421151653/5000000000) (-690782703/10000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (2981156013/1250000000) (28471483981/10000000000) hT hi14 (by norm_num)
  have hY := iadd (11503472399/5000000000) (13890350639/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (36793763133/10000000000) (333637451/80000000) hT hr14 (by norm_num)
  have v2 := imul_py (-561557/9765625) (-22387827/500000000) hM hi14 (by norm_num)
  have hYI := isub (37241519673/10000000000) (42279715743/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4694929519507/10000000000) (-4684509891923/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6762015301/2500000000) (10153964499/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-903898206351/10000000000) (-796548531021/10000000000) hw hr14 (by norm_num)
  have g2 := imul_nn (745289003/2500000000) (5338403247/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-900917050339/10000000000) (-395605063887/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4599220391/10000000000) (3909813879/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-308542380061/5000000000) (-516312600993/10000000000) hw hi14 (by norm_num)
  have hZI := isub (65113977673/1250000000) (15622609697/250000000) g3 g4 (by norm_num)
  have hPR2 : (-141051888279/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-14638201347/2000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (56530211183/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (24513486543/2000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14638201347/2000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (14638201347/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (56530211183/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (9/16) (19/32) (1020357/47104) (3802097/16777216) (14638201347/2000000000) (56530211183/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (509079/23552) ≤ t) (h4 : t ≤ (1020357/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (509079/23552) ≤ t ∧ t ≤ (1020357/47104) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (176433336765901144053/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (353628788857755448869/23552000000000000000) := imul_nn (176433336765901144053/11776000000000000000) (353628788857755448869/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2533167/1048576) (2567377/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4981/2048) (17105/1048576) (by norm_num) hx2
  have hc2r : (-7693377823/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7479838999/10000000000) := cos_encl2 _ (4981/2048) (isub (-7693377823/10000000000) (-7479838999/10000000000) (imul_py (-3793556573/5000000000) (-1896525919/2500000000) pt140.1 hd2.1 (by norm_num)) (imul_px (-106264677/10000000000) (106264677/10000000000) pt140.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3194818887/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3319017787/5000000000) := sin_encl2 _ (4981/2048) (iadd (3194818887/5000000000) (3319017787/5000000000) (imul_nn (651340331/1000000000) (3257135019/5000000000) pt140.2 hd2.1 (by norm_num)) (imul_nx (-3867673/312500000) (3867673/312500000) pt140.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7693377823/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7479838999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3194818887/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3319017787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-637221769/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-97001487/200000000) := imul_px (-637221769/1250000000) (-97001487/200000000) hp2 hc2 (by norm_num)
  have hi2 : (517895811/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2199242449/5000000000) := imul_nn (517895811/1250000000) (2199242449/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (612778231/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (102998513/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (517895811/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2199242449/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (279640222651199154531/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1120976739029433812643/47104000000000000000) := imul_nn (279640222651199154531/11776000000000000000) (1120976739029433812643/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5134943/1048576) (5189025/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5041/1024) (27041/1048576) (by norm_num) hx3
  have hc3r : (229529447/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (468263139/2000000000) := cos_encl2 _ (5041/1024) (isub (229529447/1250000000) (468263139/2000000000) (imul_nn (2088428299/10000000000) (522280743/2500000000) pt143.1 hd3.1 (by norm_num)) (imul_nx (-252192723/10000000000) (252192723/10000000000) pt143.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2458304687/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944443409/2000000000) := sin_encl2 _ (5041/1024) (iadd (-2458304687/2500000000) (-1944443409/2000000000) (imul_py (-9779343803/10000000000) (-977609199/1000000000) pt143.2 hd3.1 (by norm_num)) (imul_px (-10774989/2000000000) (10774989/2000000000) pt143.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (229529447/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (468263139/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2458304687/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1944443409/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (57757379/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (304866269/2500000000) := imul_nn (57757379/625000000) (304866269/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-512159333/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-611609733/1250000000) := imul_px (-512159333/1000000000) (-611609733/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (728292989/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3184695363/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-489213421/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-247196483/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (352866673532039009841/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70725757771505785923/2355200000000000000) := imul_nn (352866673532039009841/11776000000000000000) (70725757771505785923/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5066883/1048576) (5135229/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9963/2048) (34173/1048576) (by norm_num) hx4
  have hc4r : (1194753701/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (919903773/5000000000) := cos_encl2 _ (9963/2048) (isub (1194753701/10000000000) (919903773/5000000000) (imul_nn (1516877639/10000000000) (189710451/1250000000) pt146.1 hd4.1 (by norm_num)) (imul_nx (-161061969/5000000000) (161061969/5000000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1986724413/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2457362679/2500000000) := sin_encl2 _ (9963/2048) (iadd (-1986724413/2000000000) (-2457362679/2500000000) (imul_py (-9884160889/10000000000) (-2469727973/2500000000) pt146.2 hd4.1 (by norm_num)) (imul_px (-6182647/1250000000) (6182647/1250000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1194753701/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (919903773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1986724413/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2457362679/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (502331881/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (807791773/10000000000) := imul_nn (502331881/10000000000) (807791773/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4361487807/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4132773531/10000000000) := imul_px (-4361487807/10000000000) (-4132773531/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (6328675793/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7177182499/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5339914649/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4627166497/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5r : (819331043023564223193/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (164220124001842909143/4710400000000000000) := imul_nn (819331043023564223193/23552000000000000000) (164220124001842909143/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (27623/8192) (28241/8192) hx5r (by norm_num)
  have hd5 := dtrig _ (6983/2048) (309/8192) (by norm_num) hx5
  have hc5r : (-2435683837/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-190721091/200000000) := cos_encl2 _ (6983/2048) (isub (-2435683837/2500000000) (-190721091/200000000) (imul_py (-9642824849/10000000000) (-9635965049/10000000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-99910499/10000000000) (99910499/10000000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3012484603/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2283150869/10000000000) := sin_encl2 _ (6983/2048) (iadd (-3012484603/10000000000) (-2283150869/10000000000) (imul_py (-1324379943/5000000000) (-1323437793/5000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-363724717/10000000000) (363724717/10000000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2435683837/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-190721091/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3012484603/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2283150869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1873430659/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1743742349/5000000000) := imul_px (-1873430659/5000000000) (-1743742349/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-579270689/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-417492039/5000000000) := imul_px (-579270689/5000000000) (-417492039/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (103272579/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3689697801/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6498456027/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-218486023/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6r : (912147118834673531559/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (365646863348807726673/9420800000000000000) := imul_nn (912147118834673531559/23552000000000000000) (365646863348807726673/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (539985/524288) (583855/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2195/2048) (21935/524288) (by norm_num) hx6
  have hc6r : (220704929/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1030600147/2000000000) := cos_encl2 _ (2195/2048) (isub (220704929/500000000) (1030600147/2000000000) (imul_nn (1195363867/2500000000) (4785643847/10000000000) pt152.1 hd6.1 (by norm_num)) (imul_px (-45919611/1250000000) (45919611/1250000000) pt152.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8572619663/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8980744937/10000000000) := sin_encl2 _ (2195/2048) (iadd (8572619663/10000000000) (8980744937/10000000000) (imul_nn (4386419979/5000000000) (4390262321/5000000000) pt152.2 hd6.1 (by norm_num)) (imul_px (-40044059/2000000000) (40044059/2000000000) pt152.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (220704929/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1030600147/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8572619663/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8980744937/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (360111757/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (444603761/2500000000) := imul_nn (360111757/2500000000) (444603761/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (559498357/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1549727307/5000000000) := imul_nn (559498357/2000000000) (1549727307/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4022261503/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1093622569/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1850482121/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2362695961/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp156 rp157 h1 h2
  have hx7r : (990621992770454206941/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (496380760490135286207/11776000000000000000) := imul_nn (990621992770454206941/23552000000000000000) (496380760490135286207/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2286765/524288) (2334547/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4513/1024) (23891/524288) (by norm_num) hx7
  have hc7r : (-3439112127/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1283365177/5000000000) := cos_encl2 _ (4513/1024) (isub (-3439112127/10000000000) (-1283365177/5000000000) (imul_py (-3004480931/10000000000) (-60027231/200000000) pt155.1 hd7.1 (by norm_num)) (imul_nx (-108657799/2500000000) (108657799/2500000000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9674891259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9391169343/10000000000) := sin_encl2 _ (4513/1024) (iadd (-9674891259/10000000000) (-9391169343/10000000000) (imul_py (-9537981671/10000000000) (-9528078931/10000000000) pt155.2 hd7.1 (by norm_num)) (imul_nx (-34227397/2500000000) (34227397/2500000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3439112127/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1283365177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9674891259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9391169343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-135387827/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-760665539/10000000000) := imul_px (-135387827/1250000000) (-760665539/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1523489151/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-347890989/1250000000) := imul_px (-1523489151/5000000000) (-347890989/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (2939158887/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2353723653/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-421746409/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5145823873/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp159 rp160 h1 h2
  have hx8r : (1058600020596353242179/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2121772733144721559539/47104000000000000000) := imul_nn (1058600020596353242179/23552000000000000000) (2121772733144721559539/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1011927/1048576) (1113897/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (519/512) (50985/1048576) (by norm_num) hx8
  have hc8r : (4868523921/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2850089693/5000000000) := cos_encl2 _ (519/512) (isub (4868523921/10000000000) (2850089693/5000000000) (imul_nn (1320306621/2500000000) (5287476823/10000000000) pt158.1 hd8.1 (by norm_num)) (imul_px (-412702563/10000000000) (412702563/10000000000) pt158.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (8220663703/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2186221003/2500000000) := sin_encl2 _ (519/512) (iadd (8220663703/10000000000) (2186221003/2500000000) (imul_nn (8477757139/10000000000) (530486911/625000000) pt158.2 hd8.1 (by norm_num)) (imul_px (-64273359/2500000000) (64273359/2500000000) pt158.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (4868523921/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2850089693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (8220663703/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2186221003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (132728989/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (33167217/200000000) := imul_nn (132728989/1000000000) (33167217/200000000) hp8 hc8 (by norm_num)
  have hi8 : (224117289/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (127208043/500000000) := imul_nn (224117289/1000000000) (127208043/500000000) hp8 hs8 (by norm_num)
  have hS8 : (4266448777/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1591452039/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2253384827/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2601663013/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp162 rp163 h1 h2
  have hx9r : (279640222651317260859/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2241953478057962568627/47104000000000000000) := imul_nn (279640222651317260859/5888000000000000000) (2241953478057962568627/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3681017/1048576) (3789063/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7295/2048) (54023/1048576) (by norm_num) hx9
  have hc9r : (-291858017/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8906787093/10000000000) := cos_encl2 _ (7295/2048) (isub (-291858017/312500000) (-8906787093/10000000000) (imul_py (-456458991/500000000) (-9117063817/10000000000) pt161.1 hd9.1 (by norm_num)) (imul_nx (-52569181/2500000000) (52569181/2500000000) pt161.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4551769129/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3605675327/10000000000) := sin_encl2 _ (7295/2048) (iadd (-4551769129/10000000000) (-3605675327/10000000000) (imul_py (-4081430611/10000000000) (-815202769/2000000000) pt161.2 hd9.1 (by norm_num)) (imul_nx (-235169259/5000000000) (235169259/5000000000) pt161.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-291858017/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8906787093/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4551769129/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3605675327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2533613251/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2255897089/10000000000) := imul_px (-2533613251/10000000000) (-2255897089/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-6174033/50000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-913239801/10000000000) := imul_px (-6174033/50000000) (-913239801/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (866417763/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4109911067/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2870788127/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1757451407/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp165 rp166 h1 h2
  have hx10r : (117219771655583944569/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51075191689848607671/1024000000000000000) := imul_nn (117219771655583944569/2355200000000000000) (51075191689848607671/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3034747/524288) (3091333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11965/2048) (28293/524288) (by norm_num) hx10
  have hc10r : (4400107233/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (579623429/625000000) := cos_encl2 _ (11965/2048) (isub (4400107233/5000000000) (579623429/625000000) (imul_nn (451525523/500000000) (904367887/1000000000) pt164.1 hd10.1 (by norm_num)) (imul_nx (-115147997/5000000000) (115147997/5000000000) pt164.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-4755575703/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-471660561/1250000000) := sin_encl2 _ (11965/2048) (iadd (-4755575703/10000000000) (-471660561/1250000000) (imul_py (-853507411/2000000000) (-33291587/78125000) pt164.2 hd10.1 (by norm_num)) (imul_px (-61004831/1250000000) (61004831/1250000000) pt164.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4400107233/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (579623429/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-4755575703/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-471660561/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (521714551/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2363285383/10000000000) := imul_nn (521714551/2500000000) (2363285383/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-30296563/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-13981033/156250000) := imul_px (-30296563/250000000) (-13981033/156250000) hp10 hs10 (by norm_num)
  have hS10 : (381969373/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (129463929/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3476719387/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2204844463/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp168 rp169 h1 h2
  have hx11r : (610359063790222451643/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2446709226867637596891/47104000000000000000) := imul_nn (610359063790222451643/11776000000000000000) (2446709226867637596891/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (410243/262144) (439677/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (415/256) (14717/262144) (by norm_num) hx11
  have hc11r : (-531730599/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (58729131/10000000000) := cos_encl2 _ (415/256) (isub (-531730599/5000000000) (58729131/10000000000) (imul_py (-251381093/5000000000) (-501969881/10000000000) pt167.1 hd11.1 (by norm_num)) (imul_px (-140174753/2500000000) (140174753/2500000000) pt167.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2485847229/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2003115807/2000000000) := sin_encl2 _ (415/256) (iadd (2485847229/2500000000) (2003115807/2000000000) (imul_nn (4985807219/5000000000) (9987353513/10000000000) pt167.2 hd11.1 (by norm_num)) (imul_nx (-14112761/5000000000) (14112761/5000000000) pt167.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-531730599/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (58729131/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2485847229/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2003115807/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-256091433/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (7071263/5000000000) := imul_px (-256091433/10000000000) (7071263/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (444317787/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (602961347/2500000000) := imul_nn (444317787/2000000000) (602961347/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (3563602297/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (202729343/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4731849839/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-998921769/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp170 rp171 h1 h2
  have hx12r : (1265013792366948244977/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2535491894458645494801/47104000000000000000) := imul_nn (1265013792366948244977/23552000000000000000) (2535491894458645494801/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3613137/1048576) (3735087/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (897/256) (60975/1048576) (by norm_num) hx12
  have hc12r : (-4778450029/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9128876277/10000000000) := cos_encl2 _ (897/256) (isub (-4778450029/5000000000) (-9128876277/10000000000) (imul_py (-9350792993/10000000000) (-4667491671/5000000000) pt48.1 hd12.1 (by norm_num)) (imul_nx (-41221413/2000000000) (41221413/2000000000) pt48.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4088137099/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2994641829/10000000000) := sin_encl2 _ (897/256) (iadd (-4088137099/10000000000) (-2994641829/10000000000) (imul_py (-3544385761/10000000000) (-3538393167/10000000000) pt48.2 hd12.1 (by norm_num)) (imul_nx (-271875669/5000000000) (271875669/5000000000) pt48.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4778450029/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9128876277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4088137099/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2994641829/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2185513629/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1931651227/10000000000) := imul_px (-2185513629/10000000000) (-1931651227/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-11686163/125000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-31682999/500000000) := imul_px (-11686163/125000000) (-31682999/500000000) hp12 hs12 (by norm_num)
  have hS12 : (344522167/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4555687749/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5666742879/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1315751759/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp173 rp174 h1 h2
  have hx13r : (1305761853946684278321/23552000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (261716403153229268751/4710400000000000000) := imul_nn (1305761853946684278321/23552000000000000000) (261716403153229268751/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1356793/262144) (1388295/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (10723/2048) (15751/262144) (by norm_num) hx13
  have hc13r : (279331083/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (689889669/1250000000) := cos_encl2 _ (10723/2048) (isub (279331083/625000000) (689889669/1250000000) (imul_nn (1247423923/2500000000) (1249679747/2500000000) pt172.1 hd13.1 (by norm_num)) (imul_nx (-130099591/2500000000) (130099591/2500000000) pt172.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8961343019/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2086252461/2500000000) := sin_encl2 _ (10723/2048) (iadd (-8961343019/10000000000) (-2086252461/2500000000) (imul_py (-1732198701/2000000000) (-4322679679/5000000000) pt172.2 hd13.1 (by norm_num)) (imul_px (-150174757/5000000000) (150174757/5000000000) pt172.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (279331083/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (689889669/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8961343019/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2086252461/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (899547923/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (300888851/2500000000) := imul_nn (899547923/10000000000) (300888851/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-24427531/125000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1679623377/10000000000) := imul_px (-24427531/125000000) (-1679623377/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (2277636591/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (5759243153/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-7620945359/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-862225379/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp176 rp177 h1 h2
  have hx14r : (16793608328784105141/294400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (336597577459393500783/5888000000000000000) := imul_nn (16793608328784105141/294400000000000000) (336597577459393500783/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (518869/1048576) (648491/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (285/512) (64811/1048576) (by norm_num) hx14
  have hc14r : (2036893089/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8816905409/10000000000) := cos_encl2 _ (285/512) (isub (2036893089/2500000000) (8816905409/10000000000) (imul_nn (211853249/250000000) (1698069561/2000000000) pt175.1 hd14.1 (by norm_num)) (imul_px (-81639401/2500000000) (81639401/2500000000) pt175.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (4748501157/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2904072989/5000000000) := sin_encl2 _ (285/512) (iadd (4748501157/10000000000) (2904072989/5000000000) (imul_nn (5273277551/10000000000) (330210599/625000000) pt175.2 hd14.1 (by norm_num)) (imul_px (-262388197/5000000000) (262388197/5000000000) pt175.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2036893089/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (8816905409/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (4748501157/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2904072989/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (195707673/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (919968409/5000000000) := imul_nn (195707673/1250000000) (919968409/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (9124859/100000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (121206037/1000000000) := imul_nn (9124859/100000000) (121206037/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (153731919/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7599179971/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-6708459459/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-123962661/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp179 rp180 h1 h2
  have hx15r : (1378611488326433939409/23552000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (10793663980652187063/184000000000000000) := imul_nn (1378611488326433939409/23552000000000000000) (10793663980652187063/184000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1041273/524288) (1107591/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (4197/2048) (33159/524288) (by norm_num) hx15
  have hc15r : (-322879893/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-806806419/2000000000) := cos_encl2 _ (4197/2048) (isub (-322879893/625000000) (-806806419/2000000000) (imul_py (-1151164971/2500000000) (-4595450499/10000000000) pt178.1 hd15.1 (by norm_num)) (imul_px (-140354601/2500000000) (140354601/2500000000) pt178.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (8567794529/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167998753/10000000000) := sin_encl2 _ (4197/2048) (iadd (8567794529/10000000000) (9167998753/10000000000) (imul_nn (1771803961/2000000000) (8876773477/10000000000) pt178.2 hd15.1 (by norm_num)) (imul_nx (-72806319/2500000000) (72806319/2500000000) pt178.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-322879893/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-806806419/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (8567794529/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9167998753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-129350213/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-742475243/10000000000) := imul_px (-129350213/1250000000) (-742475243/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (1576927297/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (1836414433/10000000000) := imul_nn (1576927297/10000000000) (1836414433/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2808496271/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (857088091/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-2565766081/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-315663023/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp182 rp183 h1 h2
  have hx16r : (705733347064313723259/11776000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (707257577714832360333/11776000000000000000) := imul_nn (705733347064313723259/11776000000000000000) (707257577714832360333/11776000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (443157/131072) (460139/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (7057/2048) (8491/131072) (by norm_num) hx16
  have hc16r : (-4867444297/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9326780787/10000000000) := cos_encl2 _ (7057/2048) (isub (-4867444297/5000000000) (-9326780787/10000000000) (imul_py (-4770422237/5000000000) (-9520824907/10000000000) pt181.1 hd16.1 (by norm_num)) (imul_nx (-4851103/250000000) (4851103/250000000) pt181.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-3613444811/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2371025107/10000000000) := sin_encl2 _ (7057/2048) (iadd (-3613444811/10000000000) (-2371025107/10000000000) (imul_py (-1497688781/5000000000) (-747273089/2500000000) pt181.2 hd16.1 (by norm_num)) (imul_nx (-618067249/10000000000) (618067249/10000000000) pt181.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-4867444297/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9326780787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-3613444811/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2371025107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-1876657763/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-206094491/1250000000) := imul_px (-1876657763/10000000000) (-206094491/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (-43536703/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-419141587/10000000000) := imul_px (-43536703/625000000) (-419141587/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (232959627/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (406871/781250) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-582811941/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-1681793679/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-5289323/25000000) (-4367993/125000000) hM hS16 (by norm_num)
  have e2 := imul_px (-126247504179/10000000000) (-18176075159/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (-1876657763/625000000) (-206094491/78125000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-158389757587/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-31540842303/5000000000) := iadd (-158389757587/10000000000) (-31540842303/5000000000) (iadd (-128363233379/10000000000) (-18350794879/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10070894527/5000000000) (28203374521/2500000000) hT hS16 (by norm_num)
  have f2 := imul_nx (630672629/10000000000) (2367673511/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-43536703/39062500) (-419141587/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (4896076187/2000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (123328221423/10000000000) := isub (4896076187/2000000000) (123328221423/10000000000) (isub (17774115543/10000000000) (22436565091/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (618283473/10000000000) (762392217/10000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-3772331833/2500000000) (-36239161/40000000) hT hi16 (by norm_num)
  have hY := iadd (-14471043859/10000000000) (-8297398033/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-40651768111/10000000000) (-8909508949/2500000000) hT hr16 (by norm_num)
  have v2 := imul_nx (31435619/2000000000) (28298857/1000000000) hM hi16 (by norm_num)
  have hYI := isub (-40934756681/10000000000) (-35795213891/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4694870925757/10000000000) (-4674355067539/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (40528325619/10000000000) (54154477327/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (385343531359/5000000000) (881066596911/10000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-3772331833/10000000000) (-1698710671/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (153382946177/2000000000) (5496049289/62500000) g1 g2 (by norm_num)
  have g3 := imul_px (-2540735507/2500000000) (-6682131711/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (4898041503/250000000) (327038721789/10000000000) hw hi16 (by norm_num)
  have hZI := isub (-337201663817/10000000000) (-202603791831/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-30049342203/2000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-51266121601/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20310864607/5000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (71370185841/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (51266121601/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (51266121601/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (20310864607/5000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (19/32) (5/8) (1020357/47104) (3234253/16777216) (51266121601/10000000000) (20310864607/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (1020357/47104) ≤ t) (h4 : t ≤ (255639/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1020357/47104) ≤ t ∧ t ≤ (255639/11776) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp89 rp90 h1 h2
  have hx2r : (353628788856826923999/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88597726045695521463/5888000000000000000) := imul_nn (353628788856826923999/23552000000000000000) (88597726045695521463/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (641843/262144) (650445/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (631/256) (4301/262144) (by norm_num) hx2
  have hc2r : (-7898879571/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7692328559/10000000000) := cos_encl2 _ (631/256) (isub (-7898879571/10000000000) (-7692328559/10000000000) (imul_py (-3898064363/5000000000) (-1948769851/2500000000) pt184.1 hd2.1 (by norm_num)) (imul_px (-20550169/2000000000) (20550169/2000000000) pt184.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (383366457/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6390528601/10000000000) := sin_encl2 _ (631/256) (iadd (383366457/625000000) (6390528601/10000000000) (imul_nn (6261774497/10000000000) (782827177/1250000000) pt184.2 hd2.1 (by norm_num)) (imul_nx (-25582237/2000000000) (25582237/2000000000) pt184.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7898879571/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7692328559/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (383366457/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6390528601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5348551719/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5097076597/10000000000) := imul_px (-5348551719/10000000000) (-5097076597/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4064409223/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2163602599/5000000000) := imul_nn (4064409223/10000000000) (2163602599/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (4651448281/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4902923403/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4064409223/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2163602599/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp92 rp93 h1 h2
  have hx3r : (560488369513787871273/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280848146863054235361/11776000000000000000) := imul_nn (560488369513787871273/23552000000000000000) (280848146863054235361/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2594361/524288) (2621383/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10187/2048) (13511/524288) (by norm_num) hx3
  have hc3r : (467551209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2836466007/10000000000) := cos_encl2 _ (10187/2048) (isub (467551209/2000000000) (2836466007/10000000000) (imul_nn (2586681427/10000000000) (828013/3200000) pt185.1 hd3.1 (by norm_num)) (imul_nx (-124462691/5000000000) (124462691/5000000000) pt185.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1215764221/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4794771763/5000000000) := sin_encl2 _ (10187/2048) (iadd (-1215764221/1250000000) (-4794771763/5000000000) (imul_py (-9659432361/10000000000) (-9656224933/10000000000) pt185.2 hd3.1 (by norm_num)) (imul_px (-66681407/10000000000) (66681407/10000000000) pt185.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (467551209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2836466007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1215764221/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4794771763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1217610349/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (76448157/500000000) := imul_nn (1217610349/10000000000) (76448157/500000000) hp3 hc3 (by norm_num)
  have hi3 : (-2621372759/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4994673189/10000000000) := imul_px (-2621372759/5000000000) (-4994673189/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (586905863/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6431886543/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-235667259/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-667467991/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp95 rp96 h1 h2
  have hx4r : (707257577714128314003/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (17719545209127753921/588800000000000000) := imul_nn (707257577714128314003/23552000000000000000) (17719545209127753921/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5134665/1048576) (5202615/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10095/2048) (33975/1048576) (by norm_num) hx4
  have hc4r : (1833601907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2467581677/10000000000) := cos_encl2 _ (10095/2048) (isub (1833601907/10000000000) (2467581677/10000000000) (imul_nn (537506801/2500000000) (107557819/500000000) pt186.1 hd4.1 (by norm_num)) (imul_nx (-316425297/10000000000) (316425297/10000000000) pt186.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9835585641/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-151422809/156250000) := sin_encl2 _ (10095/2048) (iadd (-9835585641/10000000000) (-151422809/156250000) (imul_py (-122073573/125000000) (-9760759577/10000000000) pt186.2 hd4.1 (by norm_num)) (imul_px (-69699801/10000000000) (69699801/10000000000) pt186.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1833601907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2467581677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9835585641/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-151422809/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (402533279/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1131391563/10000000000) := imul_nn (402533279/5000000000) (1131391563/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2254818697/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-850996949/2000000000) := imul_px (-2254818697/5000000000) (-850996949/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1668531297/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3781639053/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5687973689/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-19228331/39062500) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp98 rp99 h1 h2
  have hx5r : (1642201240016568980619/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41143509849696840861/1177600000000000000) := imul_nn (1642201240016568980619/47104000000000000000) (41143509849696840861/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3614655/1048576) (3693633/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7137/2048) (39489/1048576) (by norm_num) hx5
  have hc5r : (-954333971/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9283161017/10000000000) := cos_encl2 _ (7137/2048) (isub (-954333971/1000000000) (-9283161017/10000000000) (imul_py (-9416589131/10000000000) (-2352477899/2500000000) pt187.1 hd5.1 (by norm_num)) (imul_nx (-126750579/10000000000) (126750579/10000000000) pt187.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-372031243/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188042183/625000000) := sin_encl2 _ (7137/2048) (iadd (-372031243/1000000000) (-188042183/625000000) (imul_py (-134627481/400000000) (-3363300333/10000000000) pt187.2 hd5.1 (by norm_num)) (imul_nx (-70925081/2000000000) (70925081/2000000000) pt187.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-954333971/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9283161017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-372031243/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-188042183/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3859489747/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3570115447/10000000000) := imul_px (-3859489747/10000000000) (-3570115447/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-300911591/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-231415071/2000000000) := imul_px (-300911591/2000000000) (-231415071/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (2814635441/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3993162659/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1798132911/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6079528091/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp101 rp102 h1 h2
  have hx6r : (1828234316742177502197/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (91608719790843654171/2355200000000000000) := imul_nn (1828234316742177502197/47104000000000000000) (91608719790843654171/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (291841/262144) (313855/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1183/1024) (11007/262144) (by norm_num) hx6
  have hc6r : (3648971533/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4420837677/10000000000) := cos_encl2 _ (1183/1024) (isub (3648971533/10000000000) (4420837677/10000000000) (imul_nn (1008281353/2500000000) (2018341899/5000000000) pt188.1 hd6.1 (by norm_num)) (imul_px (-384153879/10000000000) (384153879/10000000000) pt188.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8971494933/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9318547503/10000000000) := sin_encl2 _ (1183/1024) (iadd (8971494933/10000000000) (9318547503/10000000000) (imul_nn (4570494359/5000000000) (4574526859/5000000000) pt188.2 hd6.1 (by norm_num)) (imul_px (-33898757/2000000000) (33898757/2000000000) pt188.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3648971533/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4420837677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8971494933/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9318547503/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1259340061/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (806797759/5000000000) := imul_nn (1259340061/10000000000) (806797759/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3096259557/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1700624133/5000000000) := imul_nn (3096259557/10000000000) (1700624133/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2036987751/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5606758177/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4096272087/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-107131193/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp104 rp105 h1 h2
  have hx7r : (1985523041958678993303/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (124362631148644733589/2944000000000000000) := imul_nn (1985523041958678993303/47104000000000000000) (124362631148644733589/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2334369/524288) (2382175/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2303/512) (23903/524288) (by norm_num) hx7
  have hc7r : (-2572527013/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167935507/1000000000) := cos_encl2 _ (2303/512) (isub (-2572527013/10000000000) (-167935507/1000000000) (imul_py (-2127046347/10000000000) (-265604467/1250000000) pt189.1 hd7.1 (by norm_num)) (imul_nx (-222740333/5000000000) (222740333/5000000000) pt189.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9868140353/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-966403547/1000000000) := sin_encl2 _ (2303/512) (iadd (-9868140353/10000000000) (-966403547/1000000000) (imul_py (-9771165429/10000000000) (-4880505197/5000000000) pt189.2 hd7.1 (by norm_num)) (imul_nx (-24243731/2500000000) (24243731/2500000000) pt189.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2572527013/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-167935507/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9868140353/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-966403547/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-172195783/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-528890039/10000000000) := imul_px (-172195783/2000000000) (-528890039/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1651345297/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-608711307/2000000000) := imul_px (-1651345297/5000000000) (-608711307/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (3212996587/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2538934069/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7398962681/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-143045909/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (2121772733142858387657/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (531586356273719369553/11776000000000000000) := imul_nn (2121772733142858387657/47104000000000000000) (531586356273719369553/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1113719/1048576) (1215881/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2275/2048) (51081/1048576) (by norm_num) hx8
  have hc8r : (3997305751/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4875609271/10000000000) := cos_encl2 _ (2275/2048) (isub (3997305751/10000000000) (4875609271/10000000000) (imul_nn (4433823891/10000000000) (4439091131/10000000000) pt190.1 hd8.1 (by norm_num)) (imul_px (-21825907/500000000) (21825907/500000000) pt190.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (873383703/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9176966877/10000000000) := sin_encl2 _ (2275/2048) (iadd (873383703/1000000000) (9176966877/10000000000) (imul_nn (8950085747/10000000000) (112008977/125000000) pt190.2 hd8.1 (by norm_num)) (imul_px (-216248717/10000000000) (216248717/10000000000) pt190.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3997305751/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4875609271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (873383703/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9176966877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1162940343/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1513704183/10000000000) := imul_nn (1162940343/10000000000) (1513704183/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1270472171/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (142456177/500000000) := imul_nn (1270472171/5000000000) (142456177/500000000) hp8 hs8 (by norm_num)
  have hS8 : (437593693/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6591572321/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4858018339/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-143635641/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp110 rp111 h1 h2
  have hx9r : (560488369514024594097/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (561696293725881718929/11776000000000000000) := imul_nn (560488369514024594097/11776000000000000000) (561696293725881718929/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3789047/1048576) (3897097/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3753/1024) (54025/1048576) (by norm_num) hx9
  have hc9r : (-4459279529/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2097994241/2500000000) := cos_encl2 _ (3753/1024) (isub (-4459279529/5000000000) (-2097994241/2500000000) (imul_py (-8661015771/10000000000) (-8649520251/10000000000) pt191.1 hd9.1 (by norm_num)) (imul_nx (-257543287/10000000000) (257543287/10000000000) pt191.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5444915471/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2272905369/5000000000) := sin_encl2 _ (3753/1024) (iadd (-5444915471/10000000000) (-2272905369/5000000000) (imul_py (-624835051/1250000000) (-4992045801/10000000000) pt191.2 hd9.1 (by norm_num)) (imul_nx (-446235063/10000000000) (446235063/10000000000) pt191.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4459279529/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2097994241/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5444915471/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2272905369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1295697063/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2276577933/10000000000) := imul_px (-1295697063/5000000000) (-2276577933/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-395521347/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1233188849/10000000000) := imul_px (-395521347/2500000000) (-1233188849/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (446135701/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1078748597/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6440103727/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4105901669/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10r : (234945881773117074027/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (12796316317133325117/256000000000000000) := imul_nn (234945881773117074027/4710400000000000000) (12796316317133325117/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6182209/1048576) (6295231/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12185/2048) (56511/1048576) (by norm_num) hx10
  have hc10r : (2314740923/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9625504263/10000000000) := cos_encl2 _ (12185/2048) (isub (2314740923/2500000000) (9625504263/10000000000) (imul_nn (1887074567/2000000000) (118113689/125000000) pt192.1 hd10.1 (by norm_num)) (imul_nx (-176409143/10000000000) (176409143/10000000000) pt192.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3782557507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2759322033/10000000000) := sin_encl2 _ (12185/2048) (iadd (-3782557507/10000000000) (-2759322033/10000000000) (imul_py (-3273316579/10000000000) (-3268562961/10000000000) pt192.2 hd10.1 (by norm_num)) (imul_px (-15913779/312500000) (15913779/312500000) pt192.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2314740923/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9625504263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3782557507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2759322033/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (147466083/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1317934133/5000000000) := imul_nn (147466083/625000000) (1317934133/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-517911739/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-28126269/400000000) := imul_px (-517911739/5000000000) (-28126269/400000000) hp10 hs10 (by norm_num)
  have hS10 : (1036000033/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3475431327/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1495185441/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2404529197/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp116 rp117 h1 h2
  have hx11r : (1223354613432885681969/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (612995549643130794057/11776000000000000000) := imul_nn (1223354613432885681969/23552000000000000000) (612995549643130794057/11776000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (879345/524288) (938255/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1775/1024) (29455/524288) (by norm_num) hx11
  have hc11r : (-1086632157/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-530955827/5000000000) := cos_encl2 _ (1775/1024) (isub (-1086632157/5000000000) (-530955827/5000000000) (imul_py (-1618865391/10000000000) (-1616310577/10000000000) pt193.1 hd11.1 (by norm_num)) (imul_px (-554398923/10000000000) (554398923/10000000000) pt193.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1952314209/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9959043183/10000000000) := sin_encl2 _ (1775/1024) (iadd (1952314209/2000000000) (9959043183/10000000000) (imul_nn (9621602/9765625) (493404689/500000000) pt193.2 hd11.1 (by norm_num)) (imul_nx (-90949403/10000000000) (90949403/10000000000) pt193.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1086632157/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-530955827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1952314209/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9959043183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-564065389/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-255717971/10000000000) := imul_px (-564065389/10000000000) (-255717971/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2350674971/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (646211269/2500000000) := imul_nn (2350674971/10000000000) (646211269/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (3579934743/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6695144683/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2562626117/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1112106659/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp119 rp120 h1 h2
  have hx12r : (2535491894456778241491/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (635239051045382817627/11776000000000000000) := imul_nn (2535491894456778241491/47104000000000000000) (635239051045382817627/11776000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (1867535/524288) (1928433/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3707/1024) (30449/524288) (by norm_num) hx12
  have hc12r : (-2286044861/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8594356191/10000000000) := cos_encl2 _ (3707/1024) (isub (-2286044861/2500000000) (-8594356191/10000000000) (imul_py (-4438376483/5000000000) (-8861782669/10000000000) pt194.1 hd12.1 (by norm_num)) (imul_nx (-133713239/5000000000) (133713239/5000000000) pt194.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-640029169/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1020349963/2500000000) := sin_encl2 _ (3707/1024) (iadd (-640029169/1250000000) (-1020349963/2500000000) (imul_py (-184187977/400000000) (-4596933779/10000000000) pt194.2 hd12.1 (by norm_num)) (imul_nx (-515533927/10000000000) (515533927/10000000000) pt194.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2286044861/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8594356191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-640029169/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1020349963/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-564996269/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1965392333/10000000000) := imul_px (-564996269/2500000000) (-1965392333/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-19772911/156250000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-11666889/125000000) := imul_px (-19772911/156250000) (-11666889/125000000) hp12 hs12 (by norm_num)
  have hS12 : (1319949667/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (94595047/200000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-3195359269/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1578782219/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp122 rp123 h1 h2
  have hx13r : (2617164031530424413843/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (65570108879233814277/1177600000000000000) := imul_nn (2617164031530424413843/47104000000000000000) (65570108879233814277/1177600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2776581/524288) (2839547/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (10969/2048) (31483/524288) (by norm_num) hx13
  have hc13r : (688668569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (6480903861/10000000000) := cos_encl2 _ (10969/2048) (isub (688668569/1250000000) (6480903861/10000000000) (imul_nn (5989716889/10000000000) (1500133881/2500000000) pt195.1 hd13.1 (by norm_num)) (imul_nx (-480368337/10000000000) (480368337/10000000000) pt195.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-835992483/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1906212249/2500000000) := sin_encl2 _ (10969/2048) (iadd (-835992483/1000000000) (-1906212249/2500000000) (imul_py (-799959833/1000000000) (-998146937/1250000000) pt195.2 hd13.1 (by norm_num)) (imul_px (-720653/20000000) (720653/20000000) pt195.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (688668569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (6480903861/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-835992483/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1906212249/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (300355869/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (765619101/5000000000) := imul_nn (300355869/2500000000) (765619101/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-39503861/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-415687649/2500000000) := imul_px (-39503861/200000000) (-415687649/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (2521373143/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (782623819/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-2091477897/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-2410157517/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp125 rp126 h1 h2
  have hx14r : (33659757745915983903/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (84330747085717935141/1472000000000000000) := imul_nn (33659757745915983903/588800000000000000) (84330747085717935141/1472000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (648055/1048576) (777353/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (87/128) (64649/1048576) (by norm_num) hx14
  have hc14r : (737538261/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8165218577/10000000000) := cos_encl2 _ (87/128) (isub (737538261/1000000000) (8165218577/10000000000) (imul_nn (38814547/50000000) (7777691787/10000000000) pt196.1 hd14.1 (by norm_num)) (imul_px (-38752679/1000000000) (38752679/1000000000) pt196.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1158805439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (845628317/1250000000) := sin_encl2 _ (87/128) (iadd (1158805439/2000000000) (845628317/1250000000) (imul_nn (392097107/625000000) (6285500019/10000000000) pt196.2 hd14.1 (by norm_num)) (imul_px (-479526517/10000000000) (479526517/10000000000) pt196.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (737538261/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (8165218577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1158805439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (845628317/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (769556777/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1850423399/10000000000) := imul_nn (769556777/5000000000) (1850423399/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (604556147/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1533108181/10000000000) := imul_nn (604556147/5000000000) (1533108181/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (4060486697/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (8111413951/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3578399647/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3287206853/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp198 rp199 h1 h2
  have hx15r : (2763177979045089573747/47104000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2704231427186704701/46000000000000000) := imul_nn (2763177979045089573747/47104000000000000000) (2704231427186704701/46000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1107581/524288) (1173891/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (557/256) (33155/524288) (by norm_num) hx15
  have hc15r : (-3103818619/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2577991971/5000000000) := cos_encl2 _ (557/256) (isub (-3103818619/5000000000) (-2577991971/5000000000) (imul_py (-1137499351/2000000000) (-227044977/400000000) pt197.1 hd15.1 (by norm_num)) (imul_px (-520140483/10000000000) (520140483/10000000000) pt197.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (7848993627/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4292386733/5000000000) := sin_encl2 _ (557/256) (iadd (7848993627/10000000000) (4292386733/5000000000) (imul_nn (4104330183/5000000000) (8225106727/10000000000) pt197.2 hd15.1 (by norm_num)) (imul_nx (-359666739/10000000000) (359666739/10000000000) pt197.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-3103818619/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2577991971/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (7848993627/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4292386733/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-169155197/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-516389099/5000000000) := imul_px (-169155197/1250000000) (-516389099/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (786103059/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (935724167/5000000000) := imul_nn (786103059/5000000000) (935724167/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2707245121/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (7078635753/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-698074147/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1415758519/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp201 rp202 h1 h2
  have hx16r : (1414515155428729053297/23552000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (177195452091221042991/2944000000000000000) := imul_nn (1414515155428729053297/23552000000000000000) (177195452091221042991/2944000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3680893/1048576) (3816835/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (3661/1024) (67971/1048576) (by norm_num) hx16
  have hc16r : (-2336731473/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8783169007/10000000000) := cos_encl2 _ (3661/1024) (isub (-2336731473/2500000000) (-8783169007/10000000000) (imul_py (-9074580109/10000000000) (-905551479/1000000000) pt200.1 hd16.1 (by norm_num)) (imul_nx (-272345783/10000000000) (272345783/10000000000) pt200.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-598707757/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3604366589/10000000000) := sin_encl2 _ (3661/1024) (iadd (-598707757/1250000000) (-3604366589/10000000000) (imul_py (-1050356959/2500000000) (-4192600809/10000000000) pt200.2 hd16.1 (by norm_num)) (imul_nx (-29411711/500000000) (29411711/500000000) pt200.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-2336731473/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-8783169007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-598707757/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-3604366589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-1964950681/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-423296493/2500000000) := imul_px (-1964950681/10000000000) (-423296493/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-503451607/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-138967221/2000000000) := imul_px (-503451607/5000000000) (-138967221/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (18557361/250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (5385449781/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-659149639/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-32978041/156250000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp204 rp205 h1 h2
  have hx17r : (722722267025052313383/11776000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (724279826061415798929/11776000000000000000) := imul_nn (722722267025052313383/11776000000000000000) (724279826061415798929/11776000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (2529061/524288) (2598619/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (10015/2048) (34779/524288) (by norm_num) hx17
  have hc17r : (1111337003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2421037689/10000000000) := cos_encl2 _ (10015/2048) (isub (1111337003/10000000000) (2421037689/10000000000) (imul_nn (1764242213/10000000000) (1768132479/10000000000) pt203.1 hd17.1 (by norm_num)) (imul_nx (-65290521/1000000000) (65290521/1000000000) pt203.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (-9959734453/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703498463/10000000000) := sin_encl2 _ (10015/2048) (iadd (-9959734453/10000000000) (-9703498463/10000000000) (imul_py (-4921222093/5000000000) (-982078873/1000000000) pt203.2 hd17.1 (by norm_num)) (imul_px (-117290267/10000000000) (117290267/10000000000) pt203.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1111337003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2421037689/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (-9959734453/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9703498463/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (206664753/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (491897239/10000000000) := imul_nn (206664753/10000000000) (491897239/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-505895251/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-36089343/200000000) := imul_px (-505895251/2500000000) (-36089343/200000000) hp17 hs17 (by norm_num)
  have hS17 : (948959193/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (293867351/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-4307538697/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-1957530887/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1285669661/5000000000) (-24094667/625000000) hM hS17 (by norm_num)
  have e2 := imul_px (-187020191061/10000000000) (-84807249629/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (3513300801/10000000000) (8362253063/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (-93039114791/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (-38415255619/5000000000) := iadd (-93039114791/5000000000) (-38415255619/5000000000) (iadd (-189591530383/10000000000) (-85192764301/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (513903891/250000000) (31897060013/2500000000) hT hS17 (by norm_num)
  have f2 := imul_nx (318098769/2000000000) (94227409/250000000) hM hI17 (by norm_num)
  have f3 := icmul (-8600219267/2500000000) (-613518831/200000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (4746300083/1000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (6415944931/400000000) := isub (4746300083/1000000000) (6415944931/400000000) (isub (209838241/125000000) (125997746207/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-215205043/10000000000) (-16791511/2000000000) hM hr17 (by norm_num)
  have u2 := imul_px (-43928857361/10000000000) (-305374923/78125000) hT hi17 (by norm_num)
  have hY := iadd (-11036015601/2500000000) (-39171947699/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (139897771/312500000) (10678338849/10000000000) hT hr17 (by norm_num)
  have v2 := imul_nx (733064779/10000000000) (88531669/1000000000) hM hi17 (by norm_num)
  have hYI := isub (1795705991/5000000000) (994527407/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1178794116379/2500000000) (-2347308509753/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (27077238663/10000000000) (40703390371/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-231938228479/10000000000) (-24255296669/2500000000) hw hr17 (by norm_num)
  have g2 := imul_px (-2059165189/2500000000) (-305374923/625000000) hwi hi17 (by norm_num)
  have hZ := iadd (-48034977847/2000000000) (-25476796361/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (139897771/2500000000) (400437707/2000000000) hwi hr17 (by norm_num)
  have g4 := imul_nx (105891027419/1250000000) (954154152613/10000000000) hw hi17 (by norm_num)
  have hZI := isub (-953594561529/10000000000) (-845126030817/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-83834791811/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (-27629012531/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (756317613/200000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (4826879457/312500000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (27629012531/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_neg (d := (27629012531/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (756317613/200000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (9/16) (19/32) (255639/11776) (3408731/16777216) (27629012531/5000000000) (756317613/200000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

end RB2_H2_c3
end EM

#print axioms EM.RB2_H2_c3.tile0
#print axioms EM.RB2_H2_c3.tile1
#print axioms EM.RB2_H2_c3.tile2
#print axioms EM.RB2_H2_c3.tile3
#print axioms EM.RB2_H2_c3.tile4
#print axioms EM.RB2_H2_c3.tile5
#print axioms EM.RB2_H2_c3.tile6
#print axioms EM.RB2_H2_c3.tile7
