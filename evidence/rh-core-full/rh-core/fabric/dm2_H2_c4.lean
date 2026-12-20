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
namespace RB2_H2_c4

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

theorem pt0 : ((-3898064363/5000000000) ≤ Real.cos (631/256) ∧ Real.cos (631/256) ≤ (-311845149/400000000)) ∧ ((1252523483/2000000000) ≤ Real.sin (631/256) ∧ Real.sin (631/256) ≤ (782827177/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((161721289/625000000) ≤ Real.cos (10187/2048) ∧ Real.cos (10187/2048) ≤ (828013/3200000)) ∧ ((-9659432361/10000000000) ≤ Real.sin (10187/2048) ∧ Real.sin (10187/2048) ≤ (-241485809/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((2151156379/10000000000) ≤ Real.cos (10095/2048) ∧ Real.cos (10095/2048) ≤ (107557819/500000000)) ∧ ((-122073573/125000000) ≤ Real.sin (10095/2048) ∧ Real.sin (10095/2048) ≤ (-9765885839/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9416589131/10000000000) ≤ Real.cos (7137/2048) ∧ Real.cos (7137/2048) ≤ (-941658913/1000000000)) ∧ ((-134627481/400000000) ≤ Real.sin (7137/2048) ∧ Real.sin (7137/2048) ≤ (-210355439/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4036683797/10000000000) ≤ Real.cos (1183/1024) ∧ Real.cos (1183/1024) ≤ (2018341899/5000000000)) ∧ ((9149053717/10000000000) ≤ Real.sin (1183/1024) ∧ Real.sin (1183/1024) ≤ (4574526859/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2127046347/10000000000) ≤ Real.cos (2303/512) ∧ Real.cos (2303/512) ≤ (-1063523173/5000000000)) ∧ ((-9771165429/10000000000) ≤ Real.sin (2303/512) ∧ Real.sin (2303/512) ≤ (-2442791357/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((443909113/1000000000) ≤ Real.cos (2275/2048) ∧ Real.cos (2275/2048) ≤ (4439091131/10000000000)) ∧ ((8960718159/10000000000) ≤ Real.sin (2275/2048) ∧ Real.sin (2275/2048) ≤ (112008977/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8661015771/10000000000) ≤ Real.cos (3753/1024) ∧ Real.cos (3753/1024) ≤ (-866101577/1000000000)) ∧ ((-624835051/1250000000) ≤ Real.sin (3753/1024) ∧ Real.sin (3753/1024) ≤ (-4998680407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9449095119/10000000000) ≤ Real.cos (12185/2048) ∧ Real.cos (12185/2048) ≤ (118113689/125000000)) ∧ ((-3273316579/10000000000) ≤ Real.sin (12185/2048) ∧ Real.sin (12185/2048) ≤ (-1636658289/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1618865391/10000000000) ≤ Real.cos (1775/1024) ∧ Real.cos (1775/1024) ≤ (-161886539/1000000000)) ∧ ((9868093779/10000000000) ≤ Real.sin (1775/1024) ∧ Real.sin (1775/1024) ≤ (493404689/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 20 32 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 19 32 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4438376483/5000000000) ≤ Real.cos (3707/1024) ∧ Real.cos (3707/1024) ≤ (-1775350593/2000000000)) ∧ ((-184187977/400000000) ≤ Real.sin (3707/1024) ∧ Real.sin (3707/1024) ≤ (-143896857/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 20 32 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 19 32 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((6000535523/10000000000) ≤ Real.cos (10969/2048) ∧ Real.cos (10969/2048) ≤ (1500133881/2500000000)) ∧ ((-799959833/1000000000) ≤ Real.sin (10969/2048) ∧ Real.sin (10969/2048) ≤ (-7999598329/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 20 32 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 19 32 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3888845893/5000000000) ≤ Real.cos (87/128) ∧ Real.cos (87/128) ≤ (7777691787/10000000000)) ∧ ((3142750009/5000000000) ≤ Real.sin (87/128) ∧ Real.sin (87/128) ≤ (6285500019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 20 32 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 19 32 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-7093521611/10000000000) ≤ Real.cos (151/64) ∧ Real.cos (151/64) ≤ (-709352161/1000000000)) ∧ ((1409708497/2000000000) ≤ Real.sin (151/64) ∧ Real.sin (151/64) ≤ (3524271243/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 21 32 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 20 32 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((945982639/10000000000) ≤ Real.cos (9845/2048) ∧ Real.cos (9845/2048) ≤ (11824783/125000000)) ∧ ((-995515529/1000000000) ≤ Real.sin (9845/2048) ∧ Real.sin (9845/2048) ≤ (-9955155289/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 21 32 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 20 32 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((63609767/10000000000) ≤ Real.cos (151/32) ∧ Real.cos (151/32) ≤ (7951221/1250000000)) ∧ ((-1249974711/1250000000) ≤ Real.sin (151/32) ∧ Real.sin (151/32) ≤ (-9999797687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 21 32 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 20 32 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-2487726609/2500000000) ≤ Real.cos (6637/2048) ∧ Real.cos (6637/2048) ≤ (-1990181287/2000000000)) ∧ ((-6185483/62500000) ≤ Real.sin (6637/2048) ∧ Real.sin (6637/2048) ≤ (-989677279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 21 32 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 20 32 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((1585565499/2500000000) ≤ Real.cos (905/1024) ∧ Real.cos (905/1024) ≤ (6342261997/10000000000)) ∧ ((3865737729/5000000000) ≤ Real.sin (905/1024) ∧ Real.sin (905/1024) ≤ (7731475459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 21 32 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 20 32 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4875347577/10000000000) ≤ Real.cos (269/64) ∧ Real.cos (269/64) ≤ (-609418447/1250000000)) ∧ ((-8731035793/10000000000) ≤ Real.sin (269/64) ∧ Real.sin (269/64) ≤ (-545689737/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 21 32 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 20 32 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1399983823/2000000000) ≤ Real.cos (1629/2048) ∧ Real.cos (1629/2048) ≤ (1749979779/2500000000)) ∧ ((714150771/1000000000) ≤ Real.sin (1629/2048) ∧ Real.sin (1629/2048) ≤ (7141507711/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 21 32 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 20 32 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-4910068087/5000000000) ≤ Real.cos (6823/2048) ∧ Real.cos (6823/2048) ≤ (-9820136173/10000000000)) ∧ ((-1888101041/10000000000) ≤ Real.sin (6823/2048) ∧ Real.sin (6823/2048) ≤ (-23601263/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 21 32 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 20 32 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((7756275219/10000000000) ≤ Real.cos (11469/2048) ∧ Real.cos (11469/2048) ≤ (387813761/500000000)) ∧ ((-6311908961/10000000000) ≤ Real.sin (11469/2048) ∧ Real.sin (11469/2048) ≤ (-39449431/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 21 32 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 20 32 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((2002917557/10000000000) ≤ Real.cos (701/512) ∧ Real.cos (701/512) ≤ (1001458779/5000000000)) ∧ ((4898681487/5000000000) ≤ Real.sin (701/512) ∧ Real.sin (701/512) ≤ (391894519/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 21 32 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 20 32 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-4974230289/5000000000) ≤ Real.cos (3321/1024) ∧ Real.cos (3321/1024) ≤ (-9948460577/10000000000)) ∧ ((-7921629/78125000) ≤ Real.sin (3321/1024) ∧ Real.sin (3321/1024) ≤ (-1013968511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (21/32) 21 32 (205299/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 20 32 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((1258362029/5000000000) ≤ Real.cos (2543/512) ∧ Real.cos (2543/512) ≤ (2516724059/10000000000)) ∧ ((-483906241/500000000) ≤ Real.sin (2543/512) ∧ Real.sin (2543/512) ≤ (-9678124819/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (21/32) 21 32 (1558347/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 20 32 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((2403123783/2500000000) ≤ Real.cos (143/512) ∧ Real.cos (143/512) ≤ (9612495133/10000000000)) ∧ ((1378399191/5000000000) ≤ Real.sin (143/512) ∧ Real.sin (143/512) ≤ (2756798383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (21/32) 21 32 (1484373/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 20 32 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-720617099/1000000000) ≤ Real.cos (4865/2048) ∧ Real.cos (4865/2048) ≤ (-7206170989/10000000000)) ∧ ((1733333127/2500000000) ≤ Real.sin (4865/2048) ∧ Real.sin (4865/2048) ≤ (6933332509/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((1203265661/10000000000) ≤ Real.cos (4949/1024) ∧ Real.cos (4949/1024) ≤ (601632831/5000000000)) ∧ ((-9927343641/10000000000) ≤ Real.sin (4949/1024) ∧ Real.sin (4949/1024) ≤ (-248183591/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((195329599/5000000000) ≤ Real.cos (9731/2048) ∧ Real.cos (9731/2048) ≤ (390659199/10000000000)) ∧ ((-2498091589/2500000000) ≤ Real.sin (9731/2048) ∧ Real.sin (9731/2048) ≤ (-1998473271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-619167079/625000000) ≤ Real.cos (3357/1024) ∧ Real.cos (3357/1024) ≤ (-9906673263/10000000000)) ∧ ((-1363020489/10000000000) ≤ Real.sin (3357/1024) ∧ Real.sin (3357/1024) ≤ (-170377561/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((1504001489/2500000000) ≤ Real.cos (1895/2048) ∧ Real.cos (1895/2048) ≤ (6016005957/10000000000)) ∧ ((1996992619/2500000000) ≤ Real.sin (1895/2048) ∧ Real.sin (1895/2048) ≤ (7987970477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-894796061/2000000000) ≤ Real.cos (8701/2048) ∧ Real.cos (8701/2048) ≤ (-279623769/625000000)) ∧ ((-4471674749/5000000000) ≤ Real.sin (8701/2048) ∧ Real.sin (8701/2048) ≤ (-8943349497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((265866291/400000000) ≤ Real.cos (27/32) ∧ Real.cos (27/32) ≤ (1661664319/2500000000)) ∧ ((7471408639/10000000000) ≤ Real.sin (27/32) ∧ Real.sin (27/32) ≤ (2918519/3906250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-2427618229/2500000000) ≤ Real.cos (433/128) ∧ Real.cos (433/128) ≤ (-1942094583/2000000000)) ∧ ((-95554933/400000000) ≤ Real.sin (433/128) ∧ Real.sin (433/128) ≤ (-597218331/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((8083945573/10000000000) ≤ Real.cos (11579/2048) ∧ Real.cos (11579/2048) ≤ (4041972787/5000000000)) ∧ ((-5886410109/10000000000) ≤ Real.sin (11579/2048) ∧ Real.sin (11579/2048) ≤ (-1471602527/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((1449904871/10000000000) ≤ Real.cos (2919/2048) ∧ Real.cos (2919/2048) ≤ (181238109/1250000000)) ∧ ((989433049/1000000000) ≤ Real.sin (2919/2048) ∧ Real.sin (2919/2048) ≤ (9894330491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-1234098389/1250000000) ≤ Real.cos (6761/2048) ∧ Real.cos (6761/2048) ≤ (-9872787111/10000000000)) ∧ ((-49687251/312500000) ≤ Real.sin (6761/2048) ∧ Real.sin (6761/2048) ≤ (-1589992031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((1544223963/5000000000) ≤ Real.cos (5147/1024) ∧ Real.cos (5147/1024) ≤ (3088447927/10000000000)) ∧ ((-2377781127/2500000000) ≤ Real.sin (5147/1024) ∧ Real.sin (5147/1024) ≤ (-9511124507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-7151784967/10000000000) ≤ Real.cos (4849/2048) ∧ Real.cos (4849/2048) ≤ (-3575892483/5000000000)) ∧ ((3494709279/5000000000) ≤ Real.sin (4849/2048) ∧ Real.sin (4849/2048) ≤ (6989418559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 22 32 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 21 32 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((1077141353/10000000000) ≤ Real.cos (617/128) ∧ Real.cos (617/128) ≤ (538570677/5000000000)) ∧ ((-397672763/400000000) ≤ Real.sin (617/128) ∧ Real.sin (617/128) ≤ (-4970909537/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 22 32 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 21 32 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((224724089/10000000000) ≤ Real.cos (9697/2048) ∧ Real.cos (9697/2048) ≤ (22472409/1000000000)) ∧ ((-2499368659/2500000000) ≤ Real.sin (9697/2048) ∧ Real.sin (9697/2048) ≤ (-1999494927/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 22 32 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 21 32 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-2482564241/2500000000) ≤ Real.cos (1669/512) ∧ Real.cos (1669/512) ≤ (-9930256963/10000000000)) ∧ ((-294745297/2500000000) ≤ Real.sin (1669/512) ∧ Real.sin (1669/512) ≤ (-1178981187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 22 32 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 21 32 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((6182383823/10000000000) ≤ Real.cos (463/512) ∧ Real.cos (463/512) ≤ (386398989/625000000)) ∧ ((982488313/1250000000) ≤ Real.sin (463/512) ∧ Real.sin (463/512) ≤ (1571981301/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 22 32 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 21 32 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-4678027077/10000000000) ≤ Real.cos (4327/1024) ∧ Real.cos (4327/1024) ≤ (-1169506769/2500000000)) ∧ ((-8838329179/10000000000) ≤ Real.sin (4327/1024) ∧ Real.sin (4327/1024) ≤ (-4419164589/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 22 32 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 21 32 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((6827065833/10000000000) ≤ Real.cos (839/1024) ∧ Real.cos (839/1024) ≤ (3413532917/5000000000)) ∧ ((730692631/1000000000) ≤ Real.sin (839/1024) ∧ Real.sin (839/1024) ≤ (7306926311/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 22 32 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 21 32 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-2442258997/2500000000) ≤ Real.cos (6875/2048) ∧ Real.cos (6875/2048) ≤ (-9769035987/10000000000)) ∧ ((-267100633/1250000000) ≤ Real.sin (6875/2048) ∧ Real.sin (6875/2048) ≤ (-2136805063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 22 32 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 21 32 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((792296731/1000000000) ≤ Real.cos (2881/512) ∧ Real.cos (2881/512) ≤ (7922967311/10000000000)) ∧ ((-3050679801/5000000000) ≤ Real.sin (2881/512) ∧ Real.sin (2881/512) ≤ (-6101359601/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 22 32 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 21 32 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((1724687107/10000000000) ≤ Real.cos (1431/1024) ∧ Real.cos (1431/1024) ≤ (431171777/2500000000)) ∧ ((9850149967/10000000000) ≤ Real.sin (1431/1024) ∧ Real.sin (1431/1024) ≤ (615634373/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 22 32 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((11:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3477813/16777216) :=
  rpow_hi 11 (by norm_num) (21/32) 21 32 (3477813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-9915125609/10000000000) ≤ Real.cos (6701/2048) ∧ Real.cos (6701/2048) ≤ (-1239390701/1250000000)) ∧ ((-260021859/2000000000) ≤ Real.sin (6701/2048) ∧ Real.sin (6701/2048) ≤ (-650054647/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 22 32 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((12:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3284789/16777216) :=
  rpow_hi 12 (by norm_num) (21/32) 21 32 (3284789/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((175239351/625000000) ≤ Real.cos (10233/2048) ∧ Real.cos (10233/2048) ≤ (2803829617/10000000000)) ∧ ((-47994411/50000000) ≤ Real.sin (10233/2048) ∧ Real.sin (10233/2048) ≤ (-9598882199/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (11/16) 22 32 (1438313/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((13:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3116699/16777216) :=
  rpow_hi 13 (by norm_num) (21/32) 21 32 (3116699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((9523156937/10000000000) ≤ Real.cos (635/2048) ∧ Real.cos (635/2048) ≤ (4761578469/5000000000)) ∧ ((3051144367/10000000000) ≤ Real.sin (635/2048) ∧ Real.sin (635/2048) ≤ (190696523/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (11/16) 22 32 (2733735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((14:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2968751/16777216) :=
  rpow_hi 14 (by norm_num) (21/32) 21 32 (2968751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-2236818339/10000000000) ≤ Real.cos (3679/2048) ∧ Real.cos (3679/2048) ≤ (-1118409169/5000000000)) ∧ ((9746622169/10000000000) ≤ Real.sin (3679/2048) ∧ Real.sin (3679/2048) ≤ (974662217/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (11/16) 22 32 (1303547/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((15:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1418667/8388608) :=
  rpow_hi 15 (by norm_num) (21/32) 21 32 (1418667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-7373277489/10000000000) ≤ Real.cos (4915/2048) ∧ Real.cos (4915/2048) ≤ (-460829843/625000000)) ∧ ((1688837971/2500000000) ≤ Real.sin (4915/2048) ∧ Real.sin (4915/2048) ≤ (1351070377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((792607563/5000000000) ≤ Real.cos (9977/2048) ∧ Real.cos (9977/2048) ≤ (1585215127/10000000000)) ∧ ((-9873555237/10000000000) ≤ Real.sin (9977/2048) ∧ Real.sin (9977/2048) ≤ (-2468388809/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((873044183/10000000000) ≤ Real.cos (4915/1024) ∧ Real.cos (4915/1024) ≤ (109130523/1250000000)) ∧ ((-1992363359/2000000000) ≤ Real.sin (4915/1024) ∧ Real.sin (4915/1024) ≤ (-4980908397/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-2453640623/2500000000) ≤ Real.cos (6829/2048) ∧ Real.cos (6829/2048) ≤ (-9814562491/10000000000)) ∧ ((-1916862827/10000000000) ≤ Real.sin (6829/2048) ∧ Real.sin (6829/2048) ≤ (-958431413/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((550125969/1000000000) ≤ Real.cos (253/256) ∧ Real.cos (253/256) ≤ (5501259691/10000000000)) ∧ ((1670163367/2000000000) ≤ Real.sin (253/256) ∧ Real.sin (253/256) ≤ (2087704209/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-3857150597/10000000000) ≤ Real.cos (1105/256) ∧ Real.cos (1105/256) ≤ (-964287649/2500000000)) ∧ ((-9226179561/10000000000) ≤ Real.sin (1105/256) ∧ Real.sin (1105/256) ≤ (-230654489/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((760747433/1250000000) ≤ Real.cos (1877/2048) ∧ Real.cos (1877/2048) ≤ (1217195893/2000000000)) ∧ ((7934787581/10000000000) ≤ Real.sin (1877/2048) ∧ Real.sin (1877/2048) ≤ (3967393791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-593687603/625000000) ≤ Real.cos (7085/2048) ∧ Real.cos (7085/2048) ≤ (-9499001647/10000000000)) ∧ ((-3125534787/10000000000) ≤ Real.sin (7085/2048) ∧ Real.sin (7085/2048) ≤ (-1562767393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((4265728779/5000000000) ≤ Real.cos (367/64) ∧ Real.cos (367/64) ≤ (8531457559/10000000000)) ∧ ((-521672617/1000000000) ≤ Real.sin (367/64) ∧ Real.sin (367/64) ≤ (-5216726169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((76850233/1250000000) ≤ Real.cos (3091/2048) ∧ Real.cos (3091/2048) ≤ (122960373/2000000000)) ∧ ((62381769/62500000) ≤ Real.sin (3091/2048) ∧ Real.sin (3091/2048) ≤ (9981083041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-303046939/312500000) ≤ Real.cos (6939/2048) ∧ Real.cos (6939/2048) ≤ (-9697502047/10000000000)) ∧ ((-2440994477/10000000000) ≤ Real.sin (6939/2048) ∧ Real.sin (6939/2048) ≤ (-610248619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((3929357451/10000000000) ≤ Real.cos (5239/1024) ∧ Real.cos (5239/1024) ≤ (982339363/2500000000)) ∧ ((-9195659303/10000000000) ≤ Real.sin (5239/1024) ∧ Real.sin (5239/1024) ≤ (-4597829651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((1815333579/2000000000) ≤ Real.cos (887/2048) ∧ Real.cos (887/2048) ≤ (1134583487/1250000000)) ∧ ((1049228881/2500000000) ≤ Real.sin (887/2048) ∧ Real.sin (887/2048) ≤ (167876621/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-3448277143/10000000000) ≤ Real.cos (1969/1024) ∧ Real.cos (1969/1024) ≤ (-1724138571/5000000000)) ∧ ((1877331987/2000000000) ≤ Real.sin (1969/1024) ∧ Real.sin (1969/1024) ≤ (293333123/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (21/32) 21 32 (2837329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 20 32 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 23 32 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 22 32 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 23 32 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 22 32 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 23 32 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 22 32 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 23 32 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 22 32 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 23 32 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 22 32 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 23 32 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 22 32 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 23 32 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 22 32 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (23/32) 23 32 (3458261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 22 32 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (23/32) 23 32 (3206045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 22 32 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (23/32) 23 32 (2993771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 22 32 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (23/32) 23 32 (703069/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((12:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3039367/16777216) :=
  rpow_hi 12 (by norm_num) (11/16) 22 32 (3039367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (23/32) 23 32 (1327525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((13:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2876631/16777216) :=
  rpow_hi 13 (by norm_num) (11/16) 22 32 (2876631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 24 32 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 23 32 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 24 32 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 23 32 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 24 32 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 23 32 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 24 32 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 23 32 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 24 32 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 23 32 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 24 32 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 23 32 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 24 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 23 32 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 24 32 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 23 32 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 24 32 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((10:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1603025/8388608) :=
  rpow_hi 10 (by norm_num) (23/32) 23 32 (1603025/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 24 32 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((11:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (187111/1048576) :=
  rpow_hi 11 (by norm_num) (23/32) 23 32 (187111/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 12 (by norm_num) (3/4) 24 32 (2602157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((12:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2812281/16777216) :=
  rpow_hi 12 (by norm_num) (23/32) 23 32 (2812281/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1020357/47104) ≤ t) (h4 : t ≤ (255639/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1020357/47104) ≤ t ∧ t ≤ (255639/11776) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (353628788856826923999/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88597726045695521463/5888000000000000000) := imul_nn (353628788856826923999/23552000000000000000) (88597726045695521463/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (641843/262144) (650445/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (631/256) (4301/262144) (by norm_num) hx2
  have hc2r : (-7898879571/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7692328559/10000000000) := cos_encl2 _ (631/256) (isub (-7898879571/10000000000) (-7692328559/10000000000) (imul_py (-3898064363/5000000000) (-1948769851/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-20550169/2000000000) (20550169/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (383366457/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6390528601/10000000000) := sin_encl2 _ (631/256) (iadd (383366457/625000000) (6390528601/10000000000) (imul_nn (6261774497/10000000000) (782827177/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-25582237/2000000000) (25582237/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7898879571/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7692328559/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (383366457/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6390528601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1308485851/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-19951427/40000000) := imul_px (-1308485851/2500000000) (-19951427/40000000) hp2 hc2 (by norm_num)
  have hi2 : (3977317309/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (423448221/1000000000) := imul_nn (3977317309/10000000000) (423448221/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (1191514149/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (20048573/40000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3977317309/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (423448221/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (560488369513787871273/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280848146863054235361/11776000000000000000) := imul_nn (560488369513787871273/23552000000000000000) (280848146863054235361/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2594361/524288) (2621383/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10187/2048) (13511/524288) (by norm_num) hx3
  have hc3r : (467551209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2836466007/10000000000) := cos_encl2 _ (10187/2048) (isub (467551209/2000000000) (2836466007/10000000000) (imul_nn (2586681427/10000000000) (828013/3200000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-124462691/5000000000) (124462691/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1215764221/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4794771763/5000000000) := sin_encl2 _ (10187/2048) (iadd (-1215764221/1250000000) (-4794771763/5000000000) (imul_py (-9659432361/10000000000) (-9656224933/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-66681407/10000000000) (66681407/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (467551209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2836466007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1215764221/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4794771763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (459577/3906250) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (147736217/1000000000) := imul_nn (459577/3906250) (147736217/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2532904061/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2413053783/5000000000) := imul_px (-2532904061/5000000000) (-2413053783/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1485643429/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (324475271/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1088490813/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-147906339/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (707257577714128314003/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (17719545209127753921/588800000000000000) := imul_nn (707257577714128314003/23552000000000000000) (17719545209127753921/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5134665/1048576) (5202615/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10095/2048) (33975/1048576) (by norm_num) hx4
  have hc4r : (1833601907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2467581677/10000000000) := cos_encl2 _ (10095/2048) (isub (1833601907/10000000000) (2467581677/10000000000) (imul_nn (537506801/2500000000) (107557819/500000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-316425297/10000000000) (316425297/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9835585641/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-151422809/156250000) := sin_encl2 _ (10095/2048) (iadd (-9835585641/10000000000) (-151422809/156250000) (imul_py (-122073573/125000000) (-9760759577/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-69699801/10000000000) (69699801/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1833601907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2467581677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9835585641/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-151422809/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (770934373/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1083424287/10000000000) := imul_nn (770934373/10000000000) (1083424287/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4318443621/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-63665427/156250000) := imul_px (-4318443621/10000000000) (-63665427/156250000) hp4 hs4 (by norm_num)
  have hS4 : (6713508089/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7572929707/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2703467217/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1166553171/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1642201240016568980619/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41143509849696840861/1177600000000000000) := imul_nn (1642201240016568980619/47104000000000000000) (41143509849696840861/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3614655/1048576) (3693633/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7137/2048) (39489/1048576) (by norm_num) hx5
  have hc5r : (-954333971/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9283161017/10000000000) := cos_encl2 _ (7137/2048) (isub (-954333971/1000000000) (-9283161017/10000000000) (imul_py (-9416589131/10000000000) (-2352477899/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-126750579/10000000000) (126750579/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-372031243/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188042183/625000000) := sin_encl2 _ (7137/2048) (iadd (-372031243/1000000000) (-188042183/625000000) (imul_py (-134627481/400000000) (-3363300333/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-70925081/2000000000) (70925081/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-954333971/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9283161017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-372031243/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-188042183/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-183508887/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3394997567/10000000000) := imul_px (-183508887/500000000) (-3394997567/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-286151563/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-275079901/2500000000) := imul_px (-286151563/2000000000) (-275079901/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (3043330349/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (208896607/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6837692249/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-90102067/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1828234316742177502197/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (91608719790843654171/2355200000000000000) := imul_nn (1828234316742177502197/47104000000000000000) (91608719790843654171/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (291841/262144) (313855/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1183/1024) (11007/262144) (by norm_num) hx6
  have hc6r : (3648971533/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4420837677/10000000000) := cos_encl2 _ (1183/1024) (isub (3648971533/10000000000) (4420837677/10000000000) (imul_nn (1008281353/2500000000) (2018341899/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-384153879/10000000000) (384153879/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8971494933/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9318547503/10000000000) := sin_encl2 _ (1183/1024) (iadd (8971494933/10000000000) (9318547503/10000000000) (imul_nn (4570494359/5000000000) (4574526859/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-33898757/2000000000) (33898757/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3648971533/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4420837677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8971494933/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9318547503/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1190764117/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (762864653/5000000000) := imul_nn (1190764117/10000000000) (762864653/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (365957029/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (643207557/2000000000) := imul_nn (365957029/1250000000) (643207557/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2117047233/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2851830723/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3910036017/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2550494503/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1985523041958678993303/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (124362631148644733589/2944000000000000000) := imul_nn (1985523041958678993303/47104000000000000000) (124362631148644733589/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2334369/524288) (2382175/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2303/512) (23903/524288) (by norm_num) hx7
  have hc7r : (-2572527013/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167935507/1000000000) := cos_encl2 _ (2303/512) (isub (-2572527013/10000000000) (-167935507/1000000000) (imul_py (-2127046347/10000000000) (-265604467/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-222740333/5000000000) (222740333/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9868140353/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-966403547/1000000000) := sin_encl2 _ (2303/512) (iadd (-9868140353/10000000000) (-966403547/1000000000) (imul_py (-9771165429/10000000000) (-4880505197/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-24243731/2500000000) (24243731/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2572527013/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-167935507/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9868140353/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-966403547/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-405091581/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-15552709/312500000) := imul_px (-405091581/5000000000) (-15552709/312500000) hp7 hc7 (by norm_num)
  have hi7 : (-1553919767/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2863993383/10000000000) := imul_px (-1553919767/5000000000) (-2863993383/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (427988913/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2602987379/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7017875551/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2707243943/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2121772733142858387657/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (531586356273719369553/11776000000000000000) := imul_nn (2121772733142858387657/47104000000000000000) (531586356273719369553/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1113719/1048576) (1215881/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2275/2048) (51081/1048576) (by norm_num) hx8
  have hc8r : (3997305751/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4875609271/10000000000) := cos_encl2 _ (2275/2048) (isub (3997305751/10000000000) (4875609271/10000000000) (imul_nn (4433823891/10000000000) (4439091131/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-21825907/500000000) (21825907/500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (873383703/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9176966877/10000000000) := sin_encl2 _ (2275/2048) (iadd (873383703/1000000000) (9176966877/10000000000) (imul_nn (8950085747/10000000000) (112008977/125000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-216248717/10000000000) (216248717/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3997305751/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4875609271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (873383703/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9176966877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (544886253/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1418467559/10000000000) := imul_nn (544886253/5000000000) (1418467559/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2381077671/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (667466827/2500000000) := imul_nn (2381077671/10000000000) (667466827/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (451368381/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6624442317/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-115919947/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1372310289/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (560488369514024594097/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (561696293725881718929/11776000000000000000) := imul_nn (560488369514024594097/11776000000000000000) (561696293725881718929/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3789047/1048576) (3897097/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3753/1024) (54025/1048576) (by norm_num) hx9
  have hc9r : (-4459279529/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2097994241/2500000000) := cos_encl2 _ (3753/1024) (isub (-4459279529/5000000000) (-2097994241/2500000000) (imul_py (-8661015771/10000000000) (-8649520251/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-257543287/10000000000) (257543287/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5444915471/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2272905369/5000000000) := sin_encl2 _ (3753/1024) (iadd (-5444915471/10000000000) (-2272905369/5000000000) (imul_py (-624835051/1250000000) (-4992045801/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-446235063/10000000000) (446235063/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4459279529/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2097994241/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5444915471/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2272905369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1209715967/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-425101357/2000000000) := imul_px (-1209715967/5000000000) (-425101357/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-184637483/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-575677913/5000000000) := imul_px (-184637483/1250000000) (-575677913/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (523562969/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1124733883/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-382118609/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-973994101/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (234945881773117074027/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (12796316317133325117/256000000000000000) := imul_nn (234945881773117074027/4710400000000000000) (12796316317133325117/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6182209/1048576) (6295231/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12185/2048) (56511/1048576) (by norm_num) hx10
  have hc10r : (2314740923/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9625504263/10000000000) := cos_encl2 _ (12185/2048) (isub (2314740923/2500000000) (9625504263/10000000000) (imul_nn (1887074567/2000000000) (118113689/125000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-176409143/10000000000) (176409143/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3782557507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2759322033/10000000000) := sin_encl2 _ (12185/2048) (iadd (-3782557507/10000000000) (-2759322033/10000000000) (imul_py (-3273316579/10000000000) (-3268562961/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-15913779/312500000) (15913779/312500000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2314740923/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9625504263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3782557507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2759322033/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (219564471/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2452865557/10000000000) := imul_nn (219564471/1000000000) (2452865557/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-60244279/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-81792237/1250000000) := imul_px (-60244279/625000000) (-81792237/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2144948293/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6951801089/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-55295361/78125000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-45503143/100000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1223354613432885681969/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (612995549643130794057/11776000000000000000) := imul_nn (1223354613432885681969/23552000000000000000) (612995549643130794057/11776000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (879345/524288) (938255/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1775/1024) (29455/524288) (by norm_num) hx11
  have hc11r : (-1086632157/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-530955827/5000000000) := cos_encl2 _ (1775/1024) (isub (-1086632157/5000000000) (-530955827/5000000000) (imul_py (-1618865391/10000000000) (-1616310577/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-554398923/10000000000) (554398923/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1952314209/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9959043183/10000000000) := sin_encl2 _ (1775/1024) (iadd (1952314209/2000000000) (9959043183/10000000000) (imul_nn (9621602/9765625) (493404689/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-90949403/10000000000) (90949403/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1086632157/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-530955827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1952314209/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9959043183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-104668487/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-237256251/10000000000) := imul_px (-104668487/2000000000) (-237256251/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (218096651/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (95929241/400000000) := imul_nn (218096651/1000000000) (95929241/400000000) hp11 hs11 (by norm_num)
  have hS11 : (3766554151/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3357272419/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2448419849/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-86083331/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (2535491894456778241491/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (635239051045382817627/11776000000000000000) := imul_nn (2535491894456778241491/47104000000000000000) (635239051045382817627/11776000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (1867535/524288) (1928433/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3707/1024) (30449/524288) (by norm_num) hx12
  have hc12r : (-2286044861/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8594356191/10000000000) := cos_encl2 _ (3707/1024) (isub (-2286044861/2500000000) (-8594356191/10000000000) (imul_py (-4438376483/5000000000) (-8861782669/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-133713239/5000000000) (133713239/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-640029169/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1020349963/2500000000) := sin_encl2 _ (3707/1024) (iadd (-640029169/1250000000) (-1020349963/2500000000) (imul_py (-184187977/400000000) (-4596933779/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-515533927/10000000000) (515533927/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2286044861/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8594356191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-640029169/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1020349963/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2091130877/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1818547889/10000000000) := imul_px (-2091130877/10000000000) (-1818547889/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1170917317/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-863615717/10000000000) := imul_px (-1170917317/10000000000) (-863615717/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (837711637/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4895996949/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1213551403/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-188481187/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (2617164031530424413843/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (65570108879233814277/1177600000000000000) := imul_nn (2617164031530424413843/47104000000000000000) (65570108879233814277/1177600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2776581/524288) (2839547/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (10969/2048) (31483/524288) (by norm_num) hx13
  have hc13r : (688668569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (6480903861/10000000000) := cos_encl2 _ (10969/2048) (isub (688668569/1250000000) (6480903861/10000000000) (imul_nn (5989716889/10000000000) (1500133881/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-480368337/10000000000) (480368337/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-835992483/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1906212249/2500000000) := sin_encl2 _ (10969/2048) (iadd (-835992483/1000000000) (-1906212249/2500000000) (imul_py (-799959833/1000000000) (-998146937/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-720653/20000000) (720653/20000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (688668569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (6480903861/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-835992483/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1906212249/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (110888193/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (706646223/5000000000) := imul_nn (110888193/1000000000) (706646223/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-911525527/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1534674597/10000000000) := imul_px (-911525527/5000000000) (-1534674597/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (696076301/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1261857879/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-7890808069/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-4550373589/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (33659757745915983903/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (84330747085717935141/1472000000000000000) := imul_nn (33659757745915983903/588800000000000000) (84330747085717935141/1472000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (648055/1048576) (777353/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (87/128) (64649/1048576) (by norm_num) hx14
  have hc14r : (737538261/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8165218577/10000000000) := cos_encl2 _ (87/128) (isub (737538261/1000000000) (8165218577/10000000000) (imul_nn (38814547/50000000) (7777691787/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-38752679/1000000000) (38752679/1000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1158805439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (845628317/1250000000) := sin_encl2 _ (87/128) (iadd (1158805439/2000000000) (845628317/1250000000) (imul_nn (392097107/625000000) (6285500019/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-479526517/10000000000) (479526517/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (737538261/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (8165218577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1158805439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (845628317/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1417275139/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (851970481/5000000000) := imul_nn (1417275139/10000000000) (851970481/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (1113397247/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (705872459/5000000000) := imul_nn (1113397247/10000000000) (705872459/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (4201580343/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (8013230357/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3388705411/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3138628671/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-3255374833/10000000000) (-393898157/2500000000) hM hS14 (by norm_num)
  have e2 := imul_px (-73563626237/5000000000) (-106231747/15625000) hT hI14 (by norm_num)
  have e3 := icmul (9920925973/5000000000) (5963793367/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-130540775361/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-1142718431/250000000) := iadd (-130540775361/10000000000) (-1142718431/250000000) (iadd (-150382627307/10000000000) (-17390977677/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11376719371/1250000000) (86977504893/5000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (1176985751/10000000000) (2753323147/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (7793780729/5000000000) (4941107213/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (68496002969/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (157190462577/10000000000) := isub (68496002969/10000000000) (157190462577/10000000000) (isub (88260431821/10000000000) (34555604807/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-21632063/312500000) (-531478177/10000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (24118178387/10000000000) (30646829067/10000000000) hT hi14 (by norm_num)
  have hY := iadd (23425952371/10000000000) (3011535089/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3837589719/1250000000) (4623744943/1250000000) hT hr14 (by norm_num)
  have v2 := imul_py (-573521373/10000000000) (-417523967/10000000000) hM hi14 (by norm_num)
  have hYI := isub (31118241719/10000000000) (37563480917/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2357558935883/5000000000) (-1173639606439/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (8123171599/2000000000) (54271187161/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-803428248237/10000000000) (-33267404727/500000000) hw hr14 (by norm_num)
  have g2 := imul_nn (4522158447/10000000000) (7661707267/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-79890608979/1000000000) (-657686387273/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2878192289/5000000000) (4623744943/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-166413592331/2500000000) (-522690842711/10000000000) hw hi14 (by norm_num)
  have hZI := isub (528447227289/10000000000) (67490185921/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-75176922099/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-61336513349/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1321494543/250000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (14564861469/1000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (61336513349/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (61336513349/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (1321494543/250000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (19/32) (5/8) (255639/11776) (3501117/16777216) (61336513349/10000000000) (1321494543/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (495/23) ≤ t) (h4 : t ≤ (2029719/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (2029719/94208) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (703447001090377712823/47104000000000000000) := imul_nn (34310785437671193/2300000000000000) (703447001090377712823/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2465417/1048576) (2482551/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (151/64) (8567/1048576) (by norm_num) hx2
  have hc2r : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3517848683/5000000000) := cos_encl2 _ (151/64) (isub (-1430221821/2000000000) (-3517848683/5000000000) (imul_py (-7093521611/10000000000) (-354664243/500000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-28793747/5000000000) (28793747/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1421299493/2000000000) := sin_encl2 _ (151/64) (iadd (6990352257/10000000000) (1421299493/2000000000) (imul_nn (1762076809/2500000000) (3524271243/5000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-57954979/10000000000) (57954979/10000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3517848683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1421299493/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-463692157/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2232164197/5000000000) := imul_px (-463692157/1000000000) (-2232164197/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4435555773/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2303997247/5000000000) := imul_nn (4435555773/10000000000) (2303997247/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (536307843/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2767835803/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4435555773/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2303997247/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2229874235944951981281/94208000000000000000) := imul_nn (54381308289025311/2300000000000000) (2229874235944951981281/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2513499/524288) (2527141/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (9845/2048) (6821/524288) (by norm_num) hx3
  have hc3r : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53774973/500000000) := cos_encl2 _ (9845/2048) (isub (5102411/62500000) (53774973/500000000) (imul_nn (47295129/500000000) (11824783/125000000) pt42.1 hd3.1 (by norm_num)) (imul_nx (-6475841/500000000) (6475841/500000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4971002761/5000000000) := sin_encl2 _ (9845/2048) (iadd (-2491865637/2500000000) (-4971002761/5000000000) (imul_py (-995515529/1000000000) (-497715639/500000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-6153629/5000000000) (6153629/5000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (53774973/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4971002761/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (396994471/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (270632233/5000000000) := imul_nn (396994471/10000000000) (270632233/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5016304977/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4834627721/10000000000) := imul_px (-5016304977/10000000000) (-4834627721/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (5760072901/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (759617009/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-145187301/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-226633227/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140689400217985423041/4710400000000000000) := imul_nn (68621570875388421/2300000000000000) (140689400217985423041/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4930835/1048576) (4965101/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (151/32) (17133/1048576) (by norm_num) hx4
  have hc4r : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (226999483/10000000000) := cos_encl2 _ (151/32) (isub (-2494711/250000000) (226999483/10000000000) (imul_nn (2544051/400000000) (7951221/1250000000) pt45.1 hd4.1 (by norm_num)) (imul_nx (-32677943/2000000000) (32677943/2000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999742351/1000000000) := sin_encl2 _ (151/32) (iadd (-2500209257/2500000000) (-999742351/1000000000) (imul_py (-1249974711/1250000000) (-199969257/200000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-51967/500000000) (51967/500000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (226999483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-999742351/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-41955887/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (95441561/10000000000) := imul_px (-41955887/10000000000) (95441561/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1051208889/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-201259363/500000000) := imul_px (-1051208889/2500000000) (-201259363/500000000) hp4 hs4 (by norm_num)
  have hS4 : (2859058507/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6172377633/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-119639619/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4251820487/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (326670671018963546781/9420800000000000000) := imul_nn (159334353330883533/4600000000000000) (326670671018963546781/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3378401/1048576) (3417887/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6637/2048) (19743/1048576) (by norm_num) hx5
  have hc5r : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9930508563/10000000000) := cos_encl2 _ (6637/2048) (isub (-2492385117/2500000000) (-9930508563/10000000000) (imul_py (-2487726609/2500000000) (-1989828519/2000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-1164627/625000000) (1164627/625000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401071143/5000000000) := sin_encl2 _ (6637/2048) (iadd (-73564803/625000000) (-401071143/5000000000) (imul_py (-6185483/62500000) (-494750927/5000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-11709973/625000000) (11709973/625000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9930508563/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-401071143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-911505067/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1726800691/5000000000) := imul_px (-911505067/2500000000) (-1726800691/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-86092237/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-278966549/10000000000) := imul_px (-86092237/2000000000) (-278966549/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1036048373/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2718776251/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1043209189/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1132696759/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (727353647624781003291/18841600000000000000) := imul_nn (177384187453484979/4600000000000000) (727353647624781003291/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (113071/131072) (118609/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (905/1024) (2769/131072) (by norm_num) hx6
  have hc6r : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6505595551/10000000000) := cos_encl2 _ (905/1024) (isub (386094573/625000000) (6505595551/10000000000) (imul_nn (3170423361/5000000000) (6342261997/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_px (-81666777/5000000000) (81666777/5000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (983182597/1250000000) := sin_encl2 _ (905/1024) (iadd (1519152973/2000000000) (983182597/1250000000) (imul_nn (3864875091/5000000000) (7731475459/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-133985317/10000000000) (133985317/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6505595551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (983182597/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (238265819/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (424592889/2000000000) := imul_nn (238265819/1250000000) (424592889/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (2343740709/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1283363947/5000000000) := imul_nn (2343740709/10000000000) (1283363947/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1989111649/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (605217587/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-718076309/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-982029571/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (987412700458052331669/23552000000000000000) := imul_nn (192645104756383521/4600000000000000) (987412700458052331669/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2191657/524288) (2215639/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (269/64) (11991/524288) (by norm_num) hx7
  have hc7r : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1168596199/2500000000) := cos_encl2 _ (269/64) (isub (-20300141/40000000) (-1168596199/2500000000) (imul_py (-4875347577/10000000000) (-4874072469/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_nx (-199687673/10000000000) (199687673/10000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8617248101/10000000000) := sin_encl2 _ (269/64) (iadd (-8842539953/10000000000) (-8617248101/10000000000) (imul_py (-8731035793/10000000000) (-8728752261/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-696901/62500000) (696901/62500000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1168596199/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8617248101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-752008933/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1303552869/10000000000) := imul_px (-752008933/5000000000) (-1303552869/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2620541023/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-37548519/156250000) := imul_px (-2620541023/10000000000) (-37548519/156250000) hp7 hs7 (by norm_num)
  have hS7 : (309275679/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3538187827/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5492846259/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2183582179/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4220682006538663525713/94208000000000000000) := imul_nn (205864712626211199/4600000000000000) (4220682006538663525713/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808343/1048576) (859753/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1629/2048) (25705/1048576) (by norm_num) hx8
  have hc8r : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7174987453/10000000000) := cos_encl2 _ (1629/2048) (isub (6822747491/10000000000) (7174987453/10000000000) (imul_nn (1749453957/2500000000) (1749979779/2500000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-175068337/10000000000) (175068337/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7313105117/10000000000) := sin_encl2 _ (1629/2048) (iadd (3483882237/5000000000) (7313105117/10000000000) (imul_nn (178484047/250000000) (7141507711/10000000000) pt57.2 hd8.1 (by norm_num)) (imul_px (-85798703/5000000000) (85798703/5000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7174987453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7313105117/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1743035617/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (244511963/1250000000) := imul_nn (1743035617/10000000000) (244511963/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (1780083707/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (498437579/2500000000) := imul_nn (1780083707/10000000000) (498437579/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (4217241049/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5494283531/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-464095319/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1186707021/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4459748471888103601809/94208000000000000000) := imul_nn (54381308289048279/1150000000000000) (4459748471888103601809/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1733187/524288) (1760189/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (6823/2048) (13501/524288) (by norm_num) hx9
  have hc9r : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-610516219/625000000) := cos_encl2 _ (6823/2048) (isub (-9868756879/10000000000) (-610516219/625000000) (imul_py (-4910068087/5000000000) (-9816880209/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-9724141/2000000000) (9724141/2000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65383823/400000000) := sin_encl2 _ (6823/2048) (iadd (-2140980487/10000000000) (-65383823/400000000) (imul_py (-1888101041/10000000000) (-1887475021/10000000000) pt60.2 hd9.1 (by norm_num)) (imul_nx (-126439723/5000000000) (126439723/5000000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-610516219/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-65383823/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-312443279/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2309911231/10000000000) := imul_px (-312443279/1250000000) (-2309911231/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-67783103/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-4831683/125000000) := imul_px (-67783103/1250000000) (-4831683/125000000) hp9 hs9 (by norm_num)
  have hS9 : (1717694817/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (31843723/100000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-265939211/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1379974341/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (101600015486273751357/2048000000000000000) := imul_nn (22795592420631789/460000000000000) (101600015486273751357/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (5843819/1048576) (5900437/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11469/2048) (28309/1048576) (by norm_num) hx10
  have hc10r : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7926681401/10000000000) := cos_encl2 _ (11469/2048) (isub (1516608477/2000000000) (7926681401/10000000000) (imul_nn (3876724283/5000000000) (387813761/500000000) pt63.1 hd10.1 (by norm_num)) (imul_nx (-170406181/10000000000) (170406181/10000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100208129/10000000000) := sin_encl2 _ (11469/2048) (iadd (-1304261903/2000000000) (-6100208129/10000000000) (imul_py (-6311908961/10000000000) (-6309608683/10000000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-104700277/5000000000) (104700277/5000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7926681401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6100208129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1673374707/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1879713383/10000000000) := imul_nn (1673374707/10000000000) (1879713383/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1546447013/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1346152833/10000000000) := imul_px (-1546447013/10000000000) (-1346152833/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (847767381/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5064085683/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-5801474389/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-821220303/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (118695816003472983/2300000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4867053595210847297097/94208000000000000000) := imul_nn (118695816003472983/2300000000000000) (4867053595210847297097/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (175755/131072) (183157/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (701/512) (3701/131072) (by norm_num) hx11
  have hc11r : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (71236241/312500000) := cos_encl2 _ (701/512) (isub (862738473/5000000000) (71236241/312500000) (imul_nn (20021191/100000000) (1001458779/5000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-138321077/5000000000) (138321077/5000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1970783627/2000000000) := sin_encl2 _ (701/512) (iadd (4868451063/5000000000) (1970783627/2000000000) (imul_nn (4896728643/5000000000) (391894519/400000000) pt66.2 hd11.1 (by norm_num)) (imul_px (-1413879/250000000) (1413879/250000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (71236241/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1970783627/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (357680173/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (509308389/10000000000) := imul_nn (357680173/10000000000) (509308389/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1009198311/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1100800989/5000000000) := imul_nn (1009198311/5000000000) (1100800989/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3748749697/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (696674259/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-3783077767/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1904499537/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (246005758328919237/4600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5043662240302862111067/94208000000000000000) := imul_nn (246005758328919237/4600000000000000) (5043662240302862111067/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3370149/1048576) (3431259/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3321/1024) (30555/1048576) (by norm_num) hx12
  have hc12r : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982938069/2000000000) := cos_encl2 _ (3321/1024) (isub (-9978007133/10000000000) (-1982938069/2000000000) (imul_py (-4974230289/5000000000) (-99442369/100000000) pt69.1 hd12.1 (by norm_num)) (imul_nx (-5909311/2000000000) (5909311/2000000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72364467/1000000000) := sin_encl2 _ (3321/1024) (iadd (-651930933/5000000000) (-72364467/1000000000) (imul_py (-7921629/78125000) (-126692253/1250000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-144946677/5000000000) (144946677/5000000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1982938069/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72364467/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-527832131/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-388236239/2000000000) := imul_px (-527832131/2500000000) (-388236239/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-275894847/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-7084061/500000000) := imul_px (-275894847/10000000000) (-7084061/500000000) hp12 hs12 (by norm_num)
  have hS12 : (1637421173/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3632212877/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2029486307/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2046180757/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (253929986388599301/4600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (520612644487928595717/9420800000000000000) := imul_nn (253929986388599301/4600000000000000) (520612644487928595717/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5176487/1048576) (5239641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2543/512) (31577/1048576) (by norm_num) hx13
  have hc13r : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808172793/10000000000) := cos_encl2 _ (2543/512) (isub (2224134161/10000000000) (2808172793/10000000000) (imul_nn (503116579/2000000000) (2516724059/10000000000) pt72.1 hd13.1 (by norm_num)) (imul_nx (-145724367/5000000000) (145724367/5000000000) pt72.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199743423/1250000000) := sin_encl2 _ (2543/512) (iadd (-4876956943/5000000000) (-1199743423/1250000000) (imul_py (-483906241/500000000) (-193474729/200000000) pt72.2 hd13.1 (by norm_num)) (imul_px (-37894533/5000000000) (37894533/5000000000) pt72.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (2808172793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1199743423/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (206588077/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (282604799/5000000000) := imul_nn (206588077/5000000000) (282604799/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-981600163/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-891502649/5000000000) := imul_px (-981600163/5000000000) (-891502649/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (2050597327/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (167896899/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-301108647/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-765837211/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp76 rp77 h1 h2
  have hx14r : (3265833445397721/57500000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (669568100501395802661/11776000000000000000) := imul_nn (3265833445397721/57500000000000) (669568100501395802661/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (260497/1048576) (325231/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (143/512) (32367/1048576) (by norm_num) hx14
  have hc14r : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9697590819/10000000000) := cos_encl2 _ (143/512) (isub (4761410009/5000000000) (9697590819/10000000000) (imul_nn (1200989463/1250000000) (9612495133/10000000000) pt75.1 hd14.1 (by norm_num)) (imul_px (-42547843/5000000000) (42547843/5000000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3053512813/10000000000) := sin_encl2 _ (143/512) (iadd (2458770603/10000000000) (3053512813/10000000000) (imul_nn (2755485033/10000000000) (2756798383/10000000000) pt75.2 hd14.1 (by norm_num)) (imul_px (-29671443/1000000000) (29671443/1000000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9697590819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3053512813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (105317063/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (931760183/5000000000) := imul_nn (105317063/625000000) (931760183/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (435082041/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (293386441/5000000000) := imul_nn (435082041/10000000000) (293386441/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (747134067/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6060942841/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-5587090899/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3242413173/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-1136426783/5000000000) (-1284136677/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-120374326517/10000000000) (-34891185231/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (737219441/312500000) (6522321281/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-99056157971/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-8995444403/2000000000) := iadd (-99056157971/10000000000) (-8995444403/2000000000) (iadd (-122647180083/10000000000) (-71066507139/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (80398122427/10000000000) (26116701007/2000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (139322441/1250000000) (130947443/625000000) hM hI14 (by norm_num)
  have f3 := icmul (3045574287/5000000000) (2053705087/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (70088142991/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (123377776933/10000000000) := isub (70088142991/10000000000) (123377776933/10000000000) (isub (78302963339/10000000000) (129468925507/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-349410069/5000000000) (-289621923/5000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (4681861093/5000000000) (12642069329/10000000000) hT hi14 (by norm_num)
  have hY := iadd (270778189/312500000) (12062825483/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (36265701693/10000000000) (10037424353/2500000000) hT hr14 (by norm_num)
  have v2 := imul_py (-220039831/10000000000) (-149559451/10000000000) hM hi14 (by norm_num)
  have hYI := isub (4551907643/1250000000) (40369737243/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4644366132327/10000000000) (-1158500247371/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (26902173913/5000000000) (67328378429/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-216371771869/2500000000) (-390431499321/5000000000) hw hr14 (by norm_num)
  have g2 := imul_nn (1170465273/5000000000) (1975323333/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-86314615693/1000000000) (-97114043997/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (9066425423/10000000000) (6273390221/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-272518810053/10000000000) (-4032341217/200000000) hw hi14 (by norm_num)
  have hZI := isub (210683486273/10000000000) (57013118099/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-110225345457/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-13483537831/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (51157342739/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (106866965353/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13483537831/2500000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (13483537831/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (51157342739/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (5/8) (21/32) (2029719/94208) (805991/4194304) (13483537831/2500000000) (51157342739/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (2029719/94208) ≤ t) (h4 : t ≤ (1015959/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2029719/94208) ≤ t ∧ t ≤ (1015959/47104) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (703447001088530668533/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352104558207702174903/23552000000000000000) := imul_nn (703447001088530668533/47104000000000000000) (352104558207702174903/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (620561/262144) (624879/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4865/2048) (2159/262144) (by norm_num) hx2
  have hc2r : (-7263273441/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3574412069/5000000000) := cos_encl2 _ (4865/2048) (isub (-7263273441/10000000000) (-3574412069/5000000000) (imul_py (-720617099/1000000000) (-7205926589/10000000000) pt78.1 hd2.1 (by norm_num)) (imul_px (-57102451/10000000000) (57102451/10000000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (859218479/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6992682039/10000000000) := sin_encl2 _ (4865/2048) (iadd (859218479/1250000000) (6992682039/10000000000) (imul_nn (3466548681/5000000000) (6933332509/10000000000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-5934953/1000000000) (5934953/1000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7263273441/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3574412069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (859218479/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6992682039/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-117741279/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-22680551/50000000) := imul_px (-117741279/250000000) (-22680551/50000000) hp2 hc2 (by norm_num)
  have hi2 : (1090391827/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (906838861/2000000000) := imul_nn (1090391827/2500000000) (906838861/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (132258721/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (27319449/50000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1090391827/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (906838861/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (1114937117970627931491/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116145042183867555041/47104000000000000000) := imul_nn (1114937117970627931491/47104000000000000000) (1116145042183867555041/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5054275/1048576) (5081277/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4949/1024) (13501/1048576) (by norm_num) hx3
  have hc3r : (1075345843/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1331085741/10000000000) := cos_encl2 _ (4949/1024) (isub (1075345843/10000000000) (1331085741/10000000000) (imul_nn (601582961/5000000000) (601632831/5000000000) pt79.1 hd3.1 (by norm_num)) (imul_nx (-127820079/10000000000) (127820079/10000000000) pt79.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9942836357/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4955514023/5000000000) := sin_encl2 _ (4949/1024) (iadd (-9942836357/10000000000) (-4955514023/5000000000) (imul_py (-9927343641/10000000000) (-4963260381/5000000000) pt79.2 hd3.1 (by norm_num)) (imul_px (-3873179/2500000000) (3873179/2500000000) pt79.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1075345843/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1331085741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9942836357/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4955514023/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (522922343/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2616769/39062500) := imul_nn (522922343/10000000000) (2616769/39062500) hp3 hc3 (by norm_num)
  have hi3 : (-5003911403/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4819563903/10000000000) := imul_px (-5003911403/10000000000) (-4819563903/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (5813271183/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (766722833/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-128468819/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-142684799/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (1406894002178005156401/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70420911641495326401/2355200000000000000) := imul_nn (1406894002178005156401/47104000000000000000) (70420911641495326401/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4965091/1048576) (4999453/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9731/2048) (17181/1048576) (by norm_num) hx4
  have hc4r : (4537621/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (277192453/5000000000) := cos_encl2 _ (9731/2048) (isub (4537621/200000000) (277192453/5000000000) (imul_nn (390606757/10000000000) (390659199/10000000000) pt80.1 hd4.1 (by norm_num)) (imul_nx (-163725707/10000000000) (163725707/10000000000) pt80.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4999383669/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9984624043/10000000000) := sin_encl2 _ (9731/2048) (iadd (-4999383669/5000000000) (-9984624043/10000000000) (imul_py (-2498091589/2500000000) (-399641001/400000000) pt80.2 hd4.1 (by norm_num)) (imul_px (-3200491/5000000000) (3200491/5000000000) pt80.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4537621/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (277192453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4999383669/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9984624043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (45673703/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (233090227/10000000000) := imul_nn (45673703/5000000000) (233090227/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2101982679/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4020033907/10000000000) := imul_px (-2101982679/5000000000) (-4020033907/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (5904618589/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6366872891/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4846309453/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-861080701/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (3266706710185935290073/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (163512293207954000541/4710400000000000000) := imul_nn (3266706710185935290073/94208000000000000000) (163512293207954000541/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3417857/1048576) (3457279/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3357/1024) (19711/1048576) (by norm_num) hx5
  have hc5r : (-9932295153/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939650531/5000000000) := cos_encl2 _ (3357/1024) (isub (-9932295153/10000000000) (-4939650531/5000000000) (imul_py (-619167079/625000000) (-9904922951/10000000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-25621889/10000000000) (25621889/10000000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-154924489/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294138817/2500000000) := sin_encl2 _ (3357/1024) (iadd (-154924489/1000000000) (-294138817/2500000000) (imul_py (-1363020489/10000000000) (-1362779669/10000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-186224401/10000000000) (186224401/10000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9932295153/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4939650531/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-154924489/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-294138817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3632399061/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-858948149/2500000000) := imul_px (-3632399061/10000000000) (-858948149/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-113316723/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-409178731/10000000000) := imul_px (-113316723/2000000000) (-409178731/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (284027441/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (586216059/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1353223267/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1178645559/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (3636768238120202808999/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (364070831719673946651/9420800000000000000) := imul_nn (3636768238120202808999/94208000000000000000) (364070831719673946651/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (948189/1048576) (992291/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1895/2048) (22051/1048576) (by norm_num) hx6
  have hc6r : (1169338579/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3091994381/5000000000) := cos_encl2 _ (1895/2048) (isub (1169338579/2000000000) (3091994381/5000000000) (imul_nn (60146757/100000000) (6016005957/10000000000) pt82.1 hd6.1 (by norm_num)) (imul_px (-33596561/2000000000) (33596561/2000000000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (31438763/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2028620977/2500000000) := sin_encl2 _ (1895/2048) (iadd (31438763/40000000) (2028620977/2500000000) (imul_nn (7986204181/10000000000) (7987970477/10000000000) pt82.2 hd6.1 (by norm_num)) (imul_px (-126513431/10000000000) (126513431/10000000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1169338579/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3091994381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (31438763/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2028620977/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (902024509/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (80720593/400000000) := imul_nn (902024509/5000000000) (80720593/400000000) hp6 hc6 (by norm_num)
  have hi6 : (485035477/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1323995681/5000000000) := imul_nn (485035477/2000000000) (1323995681/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2038134273/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (61863689/125000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2987715683/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1033295437/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (3949650801828505089501/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (494241232281247989909/11776000000000000000) := imul_nn (3949650801828505089501/94208000000000000000) (494241232281247989909/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2215471/524288) (2239441/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8701/2048) (11985/524288) (by norm_num) hx7
  have hc7r : (-4678421459/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1067092547/2500000000) := cos_encl2 _ (8701/2048) (isub (-4678421459/10000000000) (-1067092547/2500000000) (imul_py (-894796061/2000000000) (-2236405671/5000000000) pt83.1 hd7.1 (by norm_num)) (imul_nx (-102220577/5000000000) (102220577/5000000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-452281139/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104842437/1250000000) := sin_encl2 _ (8701/2048) (iadd (-452281139/500000000) (-1104842437/1250000000) (imul_py (-4471674749/5000000000) (-4470506389/5000000000) pt83.2 hd7.1 (by norm_num)) (imul_nx (-51136641/5000000000) (51136641/5000000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4678421459/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1067092547/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-452281139/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1104842437/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1386478933/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1190326951/10000000000) := imul_px (-1386478933/10000000000) (-1190326951/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1340362933/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2464872861/10000000000) := imul_px (-1340362933/5000000000) (-2464872861/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2689789613/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3758768169/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5668441549/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-906292747/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (4220682006534957258819/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2112627349244409722193/47104000000000000000) := imul_nn (4220682006534957258819/94208000000000000000) (2112627349244409722193/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (859239/1048576) (910233/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (27/32) (25497/1048576) (by norm_num) hx8
  have hc8r : (6463018791/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6828330809/10000000000) := cos_encl2 _ (27/32) (isub (6463018791/10000000000) (6828330809/10000000000) (imul_nn (1661173081/2500000000) (1661664319/2500000000) pt84.1 hd8.1 (by norm_num)) (imul_px (-181673533/10000000000) (181673533/10000000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (7307580851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (954128457/1250000000) := sin_encl2 _ (27/32) (iadd (7307580851/10000000000) (954128457/1250000000) (imul_nn (7469199867/10000000000) (2918519/3906250) pt84.2 hd8.1 (by norm_num)) (imul_px (-20202377/1250000000) (20202377/1250000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6463018791/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6828330809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (7307580851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (954128457/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1651134233/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (465396931/2500000000) := imul_nn (1651134233/10000000000) (465396931/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1866898007/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (16257577/78125000) := imul_nn (1866898007/10000000000) (16257577/78125000) hp8 hs8 (by norm_num)
  have hS8 : (2170461923/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5620355893/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1900771771/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2450493879/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (1114937117971098826299/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2232290084366833954449/47104000000000000000) := imul_nn (1114937117971098826299/23552000000000000000) (2232290084366833954449/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3520153/1048576) (3574119/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (433/128) (26983/1048576) (by norm_num) hx9
  have hc9r : (-488597289/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602861561/625000000) := cos_encl2 _ (433/128) (isub (-488597289/500000000) (-602861561/625000000) (imul_py (-2427618229/2500000000) (-121340723/125000000) pt85.1 hd9.1 (by norm_num)) (imul_nx (-1921027/312500000) (1921027/312500000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-659688217/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53455071/250000000) := sin_encl2 _ (433/128) (iadd (-659688217/2500000000) (-53455071/250000000) (imul_py (-95554933/400000000) (-2388082383/10000000000) pt85.2 hd9.1 (by norm_num)) (imul_nx (-249879543/10000000000) (249879543/10000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-488597289/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-602861561/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-659688217/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-53455071/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-61875651/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2280949543/10000000000) := imul_px (-61875651/250000000) (-2280949543/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-334169991/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-126405803/2500000000) := imul_px (-334169991/5000000000) (-126405803/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (932948903/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (66788127/200000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1117470881/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2956117091/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (467360071236488223609/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (50855044532479222077/1024000000000000000) := imul_nn (467360071236488223609/9420800000000000000) (50855044532479222077/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2950051/524288) (2978397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11579/2048) (14173/524288) (by norm_num) hx10
  have hc10r : (61889573/78125000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8243072029/10000000000) := cos_encl2 _ (11579/2048) (isub (61889573/78125000) (8243072029/10000000000) (imul_nn (8080991799/10000000000) (4041972787/5000000000) pt86.1 hd10.1 (by norm_num)) (imul_nx (-31825291/2000000000) (31825291/2000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1220988443/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5665727181/10000000000) := sin_encl2 _ (11579/2048) (iadd (-1220988443/2000000000) (-5665727181/10000000000) (imul_py (-5886410109/10000000000) (-5884259287/10000000000) pt86.2 hd10.1 (by norm_num)) (imul_px (-109266053/5000000000) (109266053/5000000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (61889573/78125000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8243072029/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1220988443/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5665727181/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (13985151/80000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (390948293/2000000000) := imul_nn (13985151/80000000) (390948293/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1447710713/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-156284313/1250000000) := imul_px (-1447710713/10000000000) (-156284313/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (3614041681/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1058829563/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-5917594237/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-841278319/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (2433526797603567470523/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2436163283457866438217/47104000000000000000) := imul_nn (2433526797603567470523/47104000000000000000) (2436163283457866438217/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (732555/524288) (761973/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2919/2048) (14709/524288) (by norm_num) hx11
  have hc11r : (292936733/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (345498441/2000000000) := cos_encl2 _ (2919/2048) (isub (292936733/2500000000) (345498441/2000000000) (imul_nn (289866853/2000000000) (181238109/1250000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-277587333/10000000000) (277587333/10000000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (615609953/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (198700157/200000000) := sin_encl2 _ (2919/2048) (iadd (615609953/625000000) (198700157/200000000) (imul_nn (9890436607/10000000000) (9894330491/10000000000) pt87.2 hd11.1 (by norm_num)) (imul_px (-40677359/10000000000) (40677359/10000000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (292936733/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (345498441/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (615609953/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (198700157/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (121447767/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (385963249/10000000000) := imul_nn (121447767/5000000000) (385963249/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2041791171/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (277464921/1250000000) := imul_nn (2041791171/10000000000) (277464921/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (771387443/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (710013883/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1937901533/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1986672227/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (5043662240299147725297/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2524563275012873943387/47104000000000000000) := imul_nn (5043662240299147725297/94208000000000000000) (2524563275012873943387/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3430969/1048576) (3492295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6761/2048) (30663/1048576) (by norm_num) hx12
  have hc12r : (-9919282479/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9822070511/10000000000) := cos_encl2 _ (6761/2048) (isub (-9919282479/10000000000) (-9822070511/10000000000) (imul_py (-1234098389/1250000000) (-4934282939/5000000000) pt88.1 hd12.1 (by norm_num)) (imul_nx (-46495367/10000000000) (46495367/10000000000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1878697163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300607079/10000000000) := sin_encl2 _ (6761/2048) (iadd (-1878697163/10000000000) (-1300607079/10000000000) (imul_py (-49687251/312500000) (-158931221/1000000000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-288705131/10000000000) (288705131/10000000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9919282479/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9822070511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1878697163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1300607079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-524725623/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1923047307/10000000000) := imul_px (-524725623/2500000000) (-1923047307/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-397528971/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-254643757/10000000000) := imul_px (-397528971/10000000000) (-254643757/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1758034723/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3757063757/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-4273332037/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-140082249/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (5206126444875569541681/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (260588338425817292037/4710400000000000000) := imul_nn (5206126444875569541681/94208000000000000000) (260588338425817292037/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5238993/1048576) (5302063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5147/1024) (31535/1048576) (by norm_num) hx13
  have hc13r : (350126569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3374486623/10000000000) := cos_encl2 _ (5147/1024) (isub (350126569/1250000000) (3374486623/10000000000) (imul_nn (192940703/625000000) (3088447927/10000000000) pt89.1 hd13.1 (by norm_num)) (imul_nx (-35754837/1250000000) (35754837/1250000000) pt89.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9604006861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9413940973/10000000000) := sin_encl2 _ (5147/1024) (iadd (-9604006861/10000000000) (-9413940973/10000000000) (imul_py (-2377781127/2500000000) (-4753411663/5000000000) pt89.2 hd13.1 (by norm_num)) (imul_px (-92882353/10000000000) (92882353/10000000000) pt89.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (350126569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3374486623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9604006861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9413940973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (520342529/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (679193329/10000000000) := imul_nn (520342529/10000000000) (679193329/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1933028077/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-174882253/1000000000) := imul_px (-1933028077/10000000000) (-174882253/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (569594313/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2218128543/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-3103180057/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-1995069257/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-207949551/1250000000) (-39159609/500000000) hM hS13 (by norm_num)
  have e2 := imul_px (-66930700313/5000000000) (-5372991117/625000000) hT hI13 (by norm_num)
  have e3 := icmul (6764452877/10000000000) (8829513277/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-128760544157/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-3116861471/400000000) := iadd (-128760544157/10000000000) (-3116861471/400000000) (iadd (-67762498517/5000000000) (-21687762513/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6135977833/1250000000) (95683069651/10000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (685805057/5000000000) (2327385043/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-25129365001/10000000000) (-2273469289/1000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (69495130511/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (59720412269/5000000000) := isub (69495130511/10000000000) (59720412269/5000000000) (isub (46760437621/10000000000) (94311459537/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-254697499/10000000000) (-5589617/312500000) hM hr13 (by norm_num)
  have u2 := imul_px (-16286081/3906250) (-37678523233/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-41947064859/10000000000) (-37857390977/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2242164397/2000000000) (14649129063/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (37572359/625000000) (724885529/10000000000) hM hi13 (by norm_num)
  have hYI := isub (1310742057/1250000000) (14047971319/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1163607418029/2500000000) (-2322026816163/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (26931351371/5000000000) (2696052883/400000000) hT h2s (by norm_num)
  have g1 := imul_py (-316125758361/10000000000) (-48329972237/2000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-16286081/12500000) (-1177453851/1250000000) hwi hi13 (by norm_num)
  have hZ := iadd (-329154623161/10000000000) (-251069491993/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (350338187/1250000000) (143057901/312500000) hwi hr13 (by norm_num)
  have g4 := imul_nx (406081281137/5000000000) (899714323863/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-896911618367/10000000000) (-403792354721/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-111941814203/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-11711484833/2000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (56721711399/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (3488673/320000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11711484833/2000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (11711484833/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (56721711399/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (5/8) (21/32) (1015959/47104) (1688401/8388608) (11711484833/2000000000) (56721711399/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (495/23) ≤ t) (h4 : t ≤ (1015959/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (1015959/47104) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp91 rp92 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352104558207702174903/23552000000000000000) := imul_nn (34310785437671193/2300000000000000) (352104558207702174903/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (616395/262144) (624949/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4849/2048) (4277/262144) (by norm_num) hx2
  have hc2r : (-1816455137/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7036797503/10000000000) := cos_encl2 _ (4849/2048) (isub (-1816455137/2500000000) (-7036797503/10000000000) (imul_py (-7151784967/10000000000) (-1787708271/2500000000) pt90.1 hd2.1 (by norm_num)) (imul_px (-114035581/10000000000) (114035581/10000000000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3435901811/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7106103223/10000000000) := sin_encl2 _ (4849/2048) (iadd (3435901811/5000000000) (7106103223/10000000000) (imul_nn (3494244143/5000000000) (6989418559/10000000000) pt90.2 hd2.1 (by norm_num)) (imul_nx (-14585583/1250000000) (14585583/1250000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1816455137/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7036797503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3435901811/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7106103223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-922069911/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2184674989/5000000000) := imul_px (-922069911/2000000000) (-2184674989/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4266900531/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (901800963/2000000000) := imul_nn (4266900531/10000000000) (901800963/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1077930089/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2815325011/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4266900531/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (901800963/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp94 rp95 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116145042183867555041/47104000000000000000) := imul_nn (54381308289025311/2300000000000000) (1116145042183867555041/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2513693/524288) (2540771/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (617/128) (13539/524288) (by norm_num) hx3
  have hc3r : (820048711/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (266774969/2000000000) := cos_encl2 _ (617/128) (isub (820048711/10000000000) (266774969/2000000000) (imul_nn (538391101/5000000000) (538570677/5000000000) pt93.1 hd3.1 (by norm_num)) (imul_nx (-256733491/10000000000) (256733491/10000000000) pt93.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-623102171/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4955344261/5000000000) := sin_encl2 _ (617/128) (iadd (-623102171/625000000) (-4955344261/5000000000) (imul_py (-397672763/400000000) (-9938504183/10000000000) pt93.2 hd3.1 (by norm_num)) (imul_px (-27815661/10000000000) (27815661/10000000000) pt93.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (820048711/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (266774969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-623102171/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4955344261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (385317437/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (129728197/2000000000) := imul_nn (385317437/10000000000) (129728197/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1212016577/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1164187277/2500000000) := imul_px (-1212016577/2500000000) (-1164187277/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (2887483941/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6279291007/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-581165777/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-147744293/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp97 rp98 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70420911641495326401/2355200000000000000) := imul_nn (68621570875388421/2300000000000000) (70420911641495326401/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4930697/1048576) (4999031/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9697/2048) (34167/1048576) (by norm_num) hx4
  have hc4r : (-101154827/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (550483707/10000000000) := cos_encl2 _ (9697/2048) (isub (-101154827/10000000000) (550483707/10000000000) (imul_nn (22460479/1000000000) (22472409/1000000000) pt96.1 hd4.1 (by norm_num)) (imul_nx (-325759617/10000000000) (325759617/10000000000) pt96.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-10004797089/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-79878759/80000000) := sin_encl2 _ (9697/2048) (iadd (-10004797089/10000000000) (-79878759/80000000) (imul_py (-2499368659/2500000000) (-312255229/312500000) pt96.2 hd4.1 (by norm_num)) (imul_px (-7322453/10000000000) (7322453/10000000000) pt96.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-101154827/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550483707/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-10004797089/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-79878759/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-10181809/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (22163727/1000000000) := imul_px (-10181809/2500000000) (22163727/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4028159011/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3849682753/10000000000) := imul_px (-4028159011/10000000000) (-3849682753/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2867120323/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6500928277/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1152331197/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1998713523/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp100 rp101 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (163512293207954000541/4710400000000000000) := imul_nn (159334353330883533/4600000000000000) (163512293207954000541/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3378483/1048576) (3457741/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1669/512) (39629/1048576) (by norm_num) hx5
  have hc5r : (-9974814389/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9878607731/10000000000) := cos_encl2 _ (1669/512) (isub (-9974814389/10000000000) (-9878607731/10000000000) (imul_py (-2482564241/2500000000) (-2480791289/2500000000) pt99.1 hd5.1 (by norm_num)) (imul_nx (-1782297/400000000) (1782297/400000000) pt99.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-777138487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401421709/5000000000) := sin_encl2 _ (1669/512) (iadd (-777138487/5000000000) (-401421709/5000000000) (imul_py (-294745297/2500000000) (-294534801/2500000000) pt99.2 hd5.1 (by norm_num)) (imul_nx (-187647893/5000000000) (187647893/5000000000) pt99.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9974814389/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9878607731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-777138487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-401421709/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1734506449/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-163351719/500000000) := imul_px (-1734506449/5000000000) (-163351719/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-135135519/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-265514849/10000000000) := imul_px (-135135519/2500000000) (-265514849/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (566306937/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3233893897/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-321866679/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-852588379/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp103 rp104 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (364070831719673946651/9420800000000000000) := imul_nn (177384187453484979/4600000000000000) (364070831719673946651/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (904157/1048576) (992291/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (463/512) (44067/1048576) (by norm_num) hx6
  have hc6r : (2923303649/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1302540169/2000000000) := cos_encl2 _ (463/512) (isub (2923303649/5000000000) (1302540169/2000000000) (imul_nn (6176924319/10000000000) (386398989/625000000) pt102.1 hd6.1 (by norm_num)) (imul_px (-330317021/10000000000) (330317021/10000000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (7593147443/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4059862343/5000000000) := sin_encl2 _ (463/512) (iadd (7593147443/10000000000) (4059862343/5000000000) (imul_nn (981620703/1250000000) (1571981301/2000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-259818181/10000000000) (259818181/10000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2923303649/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1302540169/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (7593147443/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4059862343/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (170578679/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (502388407/2500000000) := imul_nn (170578679/1000000000) (502388407/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (2215351561/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1252707793/5000000000) := imul_nn (2215351561/10000000000) (1252707793/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1985507269/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (209737901/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2934515303/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1757526309/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp106 rp107 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (494241232281247989909/11776000000000000000) := imul_nn (192645104756383521/4600000000000000) (494241232281247989909/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4383113/1048576) (4478583/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4327/1024) (47735/1048576) (by norm_num) hx7
  have hc7r : (-635047503/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16682917/39062500) := cos_encl2 _ (4327/1024) (isub (-635047503/1250000000) (-16682917/39062500) (imul_py (-4678027077/10000000000) (-4673179699/10000000000) pt105.1 hd7.1 (by norm_num)) (imul_nx (-402352947/10000000000) (402352947/10000000000) pt105.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-282852813/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4308105027/5000000000) := sin_encl2 _ (4327/1024) (iadd (-282852813/312500000) (-4308105027/5000000000) (imul_py (-8838329179/10000000000) (-8829170891/10000000000) pt105.2 hd7.1 (by norm_num)) (imul_nx (-212960837/10000000000) (212960837/10000000000) pt105.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-635047503/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-16682917/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-282852813/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4308105027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1416774897/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-280186251/2500000000) := imul_px (-1416774897/10000000000) (-280186251/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (-50482997/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-452211009/2000000000) := imul_px (-50482997/200000000) (-452211009/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2554239641/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4122702521/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5458665153/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2009290677/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp109 rp110 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2112627349244409722193/47104000000000000000) := imul_nn (205864712626211199/4600000000000000) (2112627349244409722193/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808121/1048576) (910151/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (839/1024) (51015/1048576) (by norm_num) hx8
  have hc8r : (646349169/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7182560187/10000000000) := cos_encl2 _ (839/1024) (isub (646349169/1000000000) (7182560187/10000000000) (imul_nn (6818986043/10000000000) (3413532917/5000000000) pt108.1 hd8.1 (by norm_num)) (imul_px (-355494353/10000000000) (355494353/10000000000) pt108.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (6966130281/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3819537319/5000000000) := sin_encl2 _ (839/1024) (iadd (6966130281/10000000000) (3819537319/5000000000) (imul_nn (456142413/625000000) (7306926311/10000000000) pt108.2 hd8.1 (by norm_num)) (imul_px (-332148327/10000000000) (332148327/10000000000) pt108.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (646349169/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7182560187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (6966130281/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3819537319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1547364337/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1834960601/10000000000) := imul_nn (1547364337/10000000000) (1834960601/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1667696359/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (975794189/5000000000) := imul_nn (1667696359/10000000000) (975794189/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (2050801989/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2978831561/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1895484397/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-129187061/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp112 rp113 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2232290084366833954449/47104000000000000000) := imul_nn (54381308289048279/1150000000000000) (2232290084366833954449/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3466053/1048576) (3573947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (6875/2048) (53947/1048576) (by norm_num) hx9
  have hc9r : (-4939485027/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2411543293/2500000000) := cos_encl2 _ (6875/2048) (isub (-4939485027/5000000000) (-2411543293/2500000000) (imul_py (-2442258997/2500000000) (-4878053619/5000000000) pt111.1 hd9.1 (by norm_num)) (imul_nx (-54967033/5000000000) (54967033/5000000000) pt111.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1319700571/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-203922631/1250000000) := sin_encl2 _ (6875/2048) (iadd (-1319700571/5000000000) (-203922631/1250000000) (imul_py (-267100633/1250000000) (-1066988563/5000000000) pt111.2 hd9.1 (by norm_num)) (imul_nx (-251298039/5000000000) (251298039/5000000000) pt111.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4939485027/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2411543293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1319700571/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-203922631/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-292011753/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2129673633/10000000000) := imul_px (-292011753/1250000000) (-2129673633/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-312071461/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-360174873/10000000000) := imul_px (-312071461/5000000000) (-360174873/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (882754977/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3827989489/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1103777929/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2427167849/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp115 rp116 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (50855044532479222077/1024000000000000000) := imul_nn (22795592420631789/460000000000000) (50855044532479222077/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2921891/524288) (2978397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (2881/512) (28253/524288) (by norm_num) hx10
  have hc10r : (758267133/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1031469917/1250000000) := cos_encl2 _ (2881/512) (isub (758267133/1000000000) (1031469917/1250000000) (imul_nn (1582292671/2000000000) (7922967311/10000000000) pt114.1 hd10.1 (by norm_num)) (imul_nx (-13151681/400000000) (13151681/400000000) pt114.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-51002461/78125000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5665545169/10000000000) := sin_encl2 _ (2881/512) (iadd (-51002461/78125000) (-5665545169/10000000000) (imul_py (-3050679801/5000000000) (-243700023/400000000) pt114.2 hd10.1 (by norm_num)) (imul_px (-213477703/5000000000) (213477703/5000000000) pt114.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (758267133/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1031469917/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-51002461/78125000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5665545169/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1557119497/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (910472559/5000000000) := imul_nn (1557119497/10000000000) (910472559/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1440626521/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-72714569/625000000) := imul_px (-1440626521/10000000000) (-72714569/625000000) hp10 hs10 (by norm_num)
  have hS10 : (3322629451/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5648934607/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-5855738237/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-3590600953/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp118 rp119 h1 h2
  have hx11r : (118695816003472983/2300000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2436163283457866438217/47104000000000000000) := imul_nn (118695816003472983/2300000000000000) (2436163283457866438217/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1406547/1048576) (1524141/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1431/1024) (58797/1048576) (by norm_num) hx11
  have hc11r : (233929281/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2277016427/10000000000) := cos_encl2 _ (1431/1024) (isub (233929281/2000000000) (2277016427/10000000000) (imul_nn (430493931/2500000000) (431171777/2500000000) pt117.1 hd11.1 (by norm_num)) (imul_px (-552329319/10000000000) (552329319/10000000000) pt117.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9737955827/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4973429337/5000000000) := sin_encl2 _ (1431/1024) (iadd (9737955827/10000000000) (4973429337/5000000000) (imul_nn (9834664533/10000000000) (615634373/625000000) pt117.2 hd11.1 (by norm_num)) (imul_px (-48354353/5000000000) (48354353/5000000000) pt117.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (233929281/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2277016427/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9737955827/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4973429337/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (112477793/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (29500713/625000000) := imul_nn (112477793/5000000000) (29500713/625000000) hp11 hc11 (by norm_num)
  have hi11 : (74915207/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2061922217/10000000000) := imul_nn (74915207/400000000) (2061922217/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3547585037/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1224189203/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1991429031/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-95542421/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp121 rp122 h1 h2
  have hx12r : (246005758328919237/4600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2524563275012873943387/47104000000000000000) := imul_nn (246005758328919237/4600000000000000) (2524563275012873943387/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3370017/1048576) (3491807/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6701/2048) (60895/1048576) (by norm_num) hx12
  have hc12r : (-9990628153/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9822903241/10000000000) := cos_encl2 _ (6701/2048) (isub (-9990628153/10000000000) (-9822903241/10000000000) (imul_py (-9915125609/10000000000) (-1979681157/2000000000) pt120.1 hd12.1 (by norm_num)) (imul_nx (-4718909/625000000) (4718909/625000000) pt120.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-75036811/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-361052973/5000000000) := sin_encl2 _ (6701/2048) (iadd (-75036811/400000000) (-361052973/5000000000) (imul_py (-260021859/2000000000) (-648958463/5000000000) pt120.2 hd12.1 (by norm_num)) (imul_nx (-28790549/500000000) (28790549/500000000) pt120.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9990628153/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9822903241/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-75036811/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-361052973/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-978025957/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-889759029/5000000000) := imul_px (-978025957/5000000000) (-889759029/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-183641979/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-130816779/10000000000) := imul_px (-183641979/5000000000) (-130816779/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1591533123/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4341427957/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-217507101/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-331899103/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp124 rp125 h1 h2
  have hx13r : (253929986388599301/4600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (260588338425817292037/4710400000000000000) := imul_nn (253929986388599301/4600000000000000) (260588338425817292037/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5176487/1048576) (5302105/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (10233/2048) (62809/1048576) (by norm_num) hx13
  have hc13r : (222383303/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3378796231/10000000000) := cos_encl2 _ (10233/2048) (isub (222383303/1000000000) (3378796231/10000000000) (imul_nn (699699911/2500000000) (2803829617/10000000000) pt123.1 hd13.1 (by norm_num)) (imul_nx (-287483307/5000000000) (287483307/5000000000) pt123.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2441707429/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-75309717/80000000) := sin_encl2 _ (10233/2048) (iadd (-2441707429/2500000000) (-75309717/80000000) (imul_py (-47994411/50000000) (-9581662141/10000000000) pt123.2 hd13.1 (by norm_num)) (imul_px (-41986879/2500000000) (41986879/2500000000) pt123.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (222383303/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3378796231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2441707429/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-75309717/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (381299013/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (627678087/10000000000) := imul_nn (381299013/10000000000) (627678087/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-907190693/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1614078059/10000000000) := imul_px (-907190693/5000000000) (-1614078059/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (246604017/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1242276511/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-3082261703/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-1636786787/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2968751/16777216) := rpow_mid 14 (by norm_num) rp127 rp128 h1 h2
  have hx14r : (3265833445397721/57500000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (335146755692437021221/5888000000000000000) := imul_nn (3265833445397721/57500000000000) (335146755692437021221/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (260497/1048576) (389743/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (635/2048) (64623/1048576) (by norm_num) hx14
  have hc14r : (4658515887/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (606949801/625000000) := cos_encl2 _ (635/2048) (isub (4658515887/5000000000) (606949801/625000000) (imul_nn (2376267913/2500000000) (4761578469/5000000000) pt126.1 hd14.1 (by norm_num)) (imul_px (-94019939/5000000000) (94019939/5000000000) pt126.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (614611133/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (181902491/500000000) := sin_encl2 _ (635/2048) (iadd (614611133/2500000000) (181902491/500000000) (imul_nn (95167187/312500000) (190696523/625000000) pt126.2 hd14.1 (by norm_num)) (imul_px (-146726363/2500000000) (146726363/2500000000) pt126.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4658515887/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (606949801/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (614611133/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (181902491/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (47442123/312500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (549891/3200000) := imul_nn (47442123/312500000) (549891/3200000) hp14 hc14 (by norm_num)
  have hi14 : (400587073/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (643757823/10000000000) := imul_nn (400587073/10000000000) (643757823/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (436372509/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6687515419/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-5763936333/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-2629815751/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1418667/8388608) := rpow_mid 15 (by norm_num) rp130 rp131 h1 h2
  have hx15r : (268096969909025829/4600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (10747140524462923581/184000000000000000) := imul_nn (268096969909025829/4600000000000000) (10747140524462923581/184000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1817241/1048576) (1950055/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3679/2048) (66407/1048576) (by norm_num) hx15
  have hc15r : (-142703913/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1615072733/10000000000) := cos_encl2 _ (3679/2048) (isub (-142703913/500000000) (-1615072733/10000000000) (imul_py (-2236818339/10000000000) (-1116166327/5000000000) pt129.1 hd15.1 (by norm_num)) (imul_px (-617259921/10000000000) (617259921/10000000000) pt129.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (9585417271/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9888281331/10000000000) := sin_encl2 _ (3679/2048) (iadd (9585417271/10000000000) (9888281331/10000000000) (imul_nn (607942277/625000000) (974662217/1000000000) pt129.2 hd15.1 (by norm_num)) (imul_nx (-141659161/10000000000) (141659161/10000000000) pt129.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-142703913/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1615072733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (9585417271/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9888281331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-241338411/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-62743521/2500000000) := imul_px (-241338411/5000000000) (-62743521/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (1489525071/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (1672289183/10000000000) := imul_nn (1489525071/10000000000) (1672289183/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (12033213/40000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1287308267/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-2137205631/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-119690821/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-553140271/2500000000) (-188018953/2000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-5762019403/625000000) (-10303818503/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-724015233/1000000000) (-188230563/500000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-50822511931/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-25312343031/10000000000) := iadd (-50822511931/5000000000) (-25312343031/10000000000) (iadd (-23601217883/2500000000) (-21547731771/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (64743917771/10000000000) (69413023291/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (74806763/2500000000) (183666109/1250000000) hM hI15 (by norm_num)
  have f3 := icmul (4468575213/2000000000) (5016867549/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (19095125577/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (23236788693/2000000000) := isub (19095125577/5000000000) (23236788693/2000000000) (isub (63274588899/10000000000) (13852681953/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (78429401/10000000000) (82960079/5000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (16028585003/5000000000) (7213728117/2000000000) hT hi15 (by norm_num)
  have hY := iadd (32135599407/10000000000) (36234560743/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10410577901/10000000000) (-1350349691/2500000000) hT hr15 (by norm_num)
  have v2 := imul_py (-574849407/10000000000) (-58184573/1250000000) hM hi15 (by norm_num)
  have hYI := isub (-9945101317/10000000000) (-4826549357/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2327166007933/5000000000) (-2316951666617/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (33627717391/5000000000) (8088158649/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (2907474111/250000000) (56163454649/2500000000) hw hr15 (by norm_num)
  have g2 := imul_nn (5008932813/5000000000) (676287011/500000000) hwi hi15 (by norm_num)
  have hZ := iadd (63158415033/5000000000) (7443111213/312500000) g1 g2 (by norm_num)
  have g3 := imul_px (-3903966713/10000000000) (-1687937113/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-778338908423/10000000000) (-86278939893/1250000000) hw hi15 (by norm_num)
  have hZI := isub (686327552431/10000000000) (77665097131/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-119060544067/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-20028461481/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (22208228339/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (125471221743/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20028461481/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (20028461481/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (22208228339/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (21/32) (11/16) (1015959/47104) (1418667/8388608) (20028461481/5000000000) (22208228339/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (1015959/47104) ≤ t) (h4 : t ≤ (509079/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1015959/47104) ≤ t ∧ t ≤ (509079/23552) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (352104558206777652213/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (176433336766364405943/11776000000000000000) := imul_nn (352104558206777652213/23552000000000000000) (176433336766364405943/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2499511/1048576) (2533449/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4915/2048) (16969/1048576) (by norm_num) hx2
  have hc2r : (-748259867/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7262990827/10000000000) := cos_encl2 _ (4915/2048) (isub (-748259867/1000000000) (-7262990827/10000000000) (imul_py (-7373277489/10000000000) (-921539001/1250000000) pt132.1 hd2.1 (by norm_num)) (imul_px (-109321181/10000000000) (109321181/10000000000) pt132.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1658786577/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3437336447/5000000000) := sin_encl2 _ (4915/2048) (iadd (1658786577/2500000000) (3437336447/5000000000) (imul_nn (6754467317/10000000000) (1351070377/2000000000) pt132.2 hd2.1 (by norm_num)) (imul_nx (-119321009/10000000000) (119321009/10000000000) pt132.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-748259867/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7262990827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1658786577/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3437336447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2425933003/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4608551859/10000000000) := imul_px (-2425933003/5000000000) (-4608551859/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (421016859/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (178306993/400000000) := imul_nn (421016859/1000000000) (178306993/400000000) hp2 hs2 (by norm_num)
  have hS2 : (2574066997/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5391448141/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (421016859/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (178306993/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (558072521091008746851/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (559280445303325341921/23552000000000000000) := imul_nn (558072521091008746851/23552000000000000000) (559280445303325341921/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5081165/1048576) (5135283/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (9977/2048) (27059/1048576) (by norm_num) hx3
  have hc3r : (1329895543/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (920003447/5000000000) := cos_encl2 _ (9977/2048) (isub (1329895543/10000000000) (920003447/5000000000) (imul_nn (158468731/1000000000) (1585215127/10000000000) pt133.1 hd3.1 (by norm_num)) (imul_nx (-254791767/10000000000) (254791767/10000000000) pt133.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-38728369/39062500) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9829360497/10000000000) := sin_encl2 _ (9977/2048) (iadd (-38728369/39062500) (-9829360497/10000000000) (imul_py (-9873555237/10000000000) (-2467566931/2500000000) pt133.2 hd3.1 (by norm_num)) (imul_px (-40907227/10000000000) (40907227/10000000000) pt133.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1329895543/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (920003447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-38728369/39062500) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9829360497/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (8083819/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (231504149/2500000000) := imul_nn (8083819/125000000) (231504149/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-498963173/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2389925183/5000000000) := imul_px (-498963173/1000000000) (-2389925183/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2897419757/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6317464737/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-38973157/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-322175541/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (704209116414027725361/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35286667353250278081/1177600000000000000) := imul_nn (704209116414027725361/23552000000000000000) (35286667353250278081/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2499511/524288) (2533449/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (4915/1024) (16969/524288) (by norm_num) hx4
  have hc4r : (275082373/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (149433293/1250000000) := cos_encl2 _ (4915/1024) (isub (275082373/5000000000) (149433293/1250000000) (imul_nn (436293453/5000000000) (109130523/1250000000) pt134.1 hd4.1 (by norm_num)) (imul_nx (-4030277/125000000) (4030277/125000000) pt134.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-312189799/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1985668459/2000000000) := sin_encl2 _ (4915/1024) (iadd (-312189799/312500000) (-1985668459/2000000000) (imul_py (-1992363359/2000000000) (-2489149767/2500000000) pt134.2 hd4.1 (by norm_num)) (imul_px (-28256773/10000000000) (28256773/10000000000) pt134.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (275082373/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (149433293/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-312189799/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1985668459/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (55377171/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (125657967/2500000000) := imul_nn (55377171/2500000000) (125657967/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-4200310077/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3997373611/10000000000) := imul_px (-4200310077/10000000000) (-3997373611/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3008174099/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1364019321/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4979773217/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-134985911/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (1635122932077687912153/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (81933104302449227421/2355200000000000000) := imul_nn (1635122932077687912153/47104000000000000000) (81933104302449227421/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (54013/16384) (55251/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (6829/2048) (619/16384) (by norm_num) hx5
  have hc5r : (-988698303/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1216892171/1250000000) := cos_encl2 _ (6829/2048) (isub (-988698303/1000000000) (-1216892171/1250000000) (imul_py (-2453640623/2500000000) (-4903778953/5000000000) pt135.1 hd5.1 (by norm_num)) (imul_nx (-36210269/5000000000) (36210269/5000000000) pt135.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1143832237/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544693127/10000000000) := sin_encl2 _ (6829/2048) (iadd (-1143832237/5000000000) (-1544693127/10000000000) (imul_py (-1916862827/10000000000) (-957747387/5000000000) pt135.2 hd5.1 (by norm_num)) (imul_nx (-370801647/10000000000) (370801647/10000000000) pt135.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-988698303/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1216892171/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1143832237/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1544693127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1807913847/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-677131159/2000000000) := imul_px (-1807913847/5000000000) (-677131159/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-836635457/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-537208571/10000000000) := imul_px (-836635457/10000000000) (-537208571/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (300065063/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (343444081/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2908204337/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4856757723/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (1820354158596516624039/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (182429423767120418331/4710400000000000000) := imul_nn (1820354158596516624039/47104000000000000000) (182429423767120418331/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (496139/524288) (540149/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (253/256) (22005/524288) (by norm_num) hx6
  have hc6r : (5145920369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5851753551/10000000000) := cos_encl2 _ (253/256) (isub (5145920369/10000000000) (5851753551/10000000000) (imul_nn (5496414229/10000000000) (5501259691/10000000000) pt136.1 hd6.1 (by norm_num)) (imul_px (-17524693/500000000) (17524693/500000000) pt136.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8112567001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (536356959/625000000) := sin_encl2 _ (253/256) (iadd (8112567001/10000000000) (536356959/625000000) (imul_nn (8343461509/10000000000) (2087704209/2500000000) pt136.2 hd6.1 (by norm_num)) (imul_px (-57723627/2500000000) (57723627/2500000000) pt136.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5145920369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5851753551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8112567001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (536356959/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (198477429/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1909596843/10000000000) := imul_nn (198477429/1250000000) (1909596843/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1251602299/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (140023061/500000000) := imul_nn (1251602299/5000000000) (140023061/500000000) hp6 hs6 (by norm_num)
  have hS6 : (124635623/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5344037653/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-828301019/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2056296503/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (1976964929123137834461/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (247655498192845819029/5888000000000000000) := imul_nn (1976964929123137834461/47104000000000000000) (247655498192845819029/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4478321/1048576) (4573839/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1105/256) (47759/1048576) (by norm_num) hx7
  have hc7r : (-4277371077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107279041/312500000) := cos_encl2 _ (1105/256) (isub (-4277371077/10000000000) (-107279041/312500000) (imul_py (-3857150597/10000000000) (-120410931/312500000) pt137.1 hd7.1 (by norm_num)) (imul_nx (-1313189/31250000) (1313189/31250000) pt137.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9401859393/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1808185987/2000000000) := sin_encl2 _ (1105/256) (iadd (-9401859393/10000000000) (-1808185987/2000000000) (imul_py (-9226179561/10000000000) (-9216609767/10000000000) pt137.2 hd7.1 (by norm_num)) (imul_nx (-21959979/1250000000) (21959979/1250000000) pt137.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4277371077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-107279041/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9401859393/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1808185987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1267625189/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-957346271/10000000000) := imul_px (-1267625189/10000000000) (-957346271/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1393149387/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-126062901/500000000) := imul_px (-1393149387/5000000000) (-126062901/500000000) hp7 hs7 (by norm_num)
  have hS7 : (2720714747/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2193345691/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-121990057/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4577554523/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (2112627349242554581059/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1058600020597282820433/23552000000000000000) := imul_nn (2112627349242554581059/47104000000000000000) (1058600020597282820433/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (910105/1048576) (1011943/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1877/2048) (50919/1048576) (by norm_num) hx8
  have hc8r : (1423372353/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6471293881/10000000000) := cos_encl2 _ (1877/2048) (isub (1423372353/2500000000) (6471293881/10000000000) (imul_nn (1519700957/2500000000) (1217195893/2000000000) pt138.1 hd8.1 (by norm_num)) (imul_px (-24082151/625000000) (24082151/625000000) pt138.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (953737011/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8230323613/10000000000) := sin_encl2 _ (1877/2048) (iadd (953737011/1250000000) (8230323613/10000000000) (imul_nn (7925432119/10000000000) (3967393791/5000000000) pt138.2 hd8.1 (by norm_num)) (imul_px (-295536031/10000000000) (295536031/10000000000) pt138.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1423372353/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6471293881/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (953737011/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8230323613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1454539369/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1764249797/10000000000) := imul_nn (1454539369/10000000000) (1764249797/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1949241219/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1121904447/5000000000) := imul_nn (1949241219/10000000000) (1121904447/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1043813529/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6150941179/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4150261631/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2333745629/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (558072521091244449339/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1118560890606199130769/23552000000000000000) := imul_nn (558072521091244449339/11776000000000000000) (1118560890606199130769/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3573535/1048576) (3681505/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7085/2048) (53985/1048576) (by norm_num) hx9
  have hc9r : (-9659917019/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1865099437/2000000000) := cos_encl2 _ (7085/2048) (isub (-9659917019/10000000000) (-1865099437/2000000000) (imul_py (-593687603/625000000) (-2371603139/2500000000) pt139.1 hd9.1 (by norm_num)) (imul_nx (-160915371/10000000000) (160915371/10000000000) pt139.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1807291207/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1316172433/5000000000) := sin_encl2 _ (7085/2048) (iadd (-1807291207/5000000000) (-1316172433/5000000000) (imul_py (-3125534787/10000000000) (-3121392493/10000000000) pt139.2 hd9.1 (by norm_num)) (imul_nx (-489047627/10000000000) (489047627/10000000000) pt139.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9659917019/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1865099437/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1807291207/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1316172433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2446651537/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2205210731/10000000000) := imul_px (-2446651537/10000000000) (-2205210731/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-228874213/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-622473529/10000000000) := imul_px (-228874213/2500000000) (-622473529/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1728602579/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (246608153/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5065758483/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1478109579/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (233933204849218704249/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25482559055581957437/512000000000000000) := imul_nn (233933204849218704249/4710400000000000000) (25482559055581957437/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2978173/524288) (3034755/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (367/64) (28291/524288) (by norm_num) hx10
  have hc10r : (4118769013/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4406478139/5000000000) := cos_encl2 _ (367/64) (isub (4118769013/5000000000) (4406478139/5000000000) (imul_nn (1703807349/2000000000) (8531457559/10000000000) pt140.1 hd10.1 (by norm_num)) (imul_nx (-281498719/10000000000) (281498719/10000000000) pt140.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5677090447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4748766943/10000000000) := sin_encl2 _ (367/64) (iadd (-5677090447/10000000000) (-4748766943/10000000000) (imul_py (-521672617/1000000000) (-260456561/500000000) pt140.2 hd10.1 (by norm_num)) (imul_px (-460364277/10000000000) (460364277/10000000000) pt140.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4118769013/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4406478139/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5677090447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4748766943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (363560879/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2089882389/10000000000) := imul_nn (363560879/2000000000) (2089882389/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-168281377/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-130990737/1250000000) := imul_px (-168281377/1250000000) (-130990737/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1773203487/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6035612837/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6412009499/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2002072527/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (1218081641728004124603/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1220718127581376008777/23552000000000000000) := imul_nn (1218081641728004124603/23552000000000000000) (1220718127581376008777/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1523857/1048576) (1641327/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3091/2048) (58735/1048576) (by norm_num) hx11
  have hc11r : (438051/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (58694143/500000000) := cos_encl2 _ (3091/2048) (isub (438051/80000000) (58694143/500000000) (imul_nn (61383737/1000000000) (122960373/2000000000) pt141.1 hd11.1 (by norm_num)) (imul_px (-111816199/2000000000) (111816199/2000000000) pt141.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9930987291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10015520591/10000000000) := sin_encl2 _ (3091/2048) (iadd (9930987291/10000000000) (10015520591/10000000000) (imul_nn (9965424841/10000000000) (9981083041/10000000000) pt141.2 hd11.1 (by norm_num)) (imul_px (-688751/200000000) (688751/200000000) pt141.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (438051/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (58694143/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9930987291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10015520591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (11350641/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (2098189/80000000) := imul_nn (11350641/10000000000) (2098189/80000000) hp11 hc11 (by norm_num)
  have hi11 : (2058629217/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (279713481/1250000000) := imul_nn (2058629217/10000000000) (279713481/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (711551523/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3148943231/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2176690141/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-883218603/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (2524563275011014738417/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1265013792367879859547/23552000000000000000) := imul_nn (2524563275011014738417/47104000000000000000) (1265013792367879859547/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3491789/1048576) (3613747/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6939/2048) (60979/1048576) (by norm_num) hx12
  have hc12r : (-98394559/100000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9539150203/10000000000) := cos_encl2 _ (6939/2048) (isub (-98394559/100000000) (-9539150203/10000000000) (imul_py (-303046939/312500000) (-1936220811/2000000000) pt142.1 hd12.1 (by norm_num)) (imul_nx (-35488463/2500000000) (35488463/2500000000) pt142.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-3004944041/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29264333/156250000) := sin_encl2 _ (6939/2048) (iadd (-3004944041/10000000000) (-29264333/156250000) (imul_py (-2440994477/10000000000) (-609216719/2500000000) pt142.2 hd12.1 (by norm_num)) (imul_nx (-140987391/2500000000) (140987391/2500000000) pt142.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-98394559/100000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9539150203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-3004944041/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-29264333/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-208201133/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-933827399/5000000000) := imul_px (-208201133/1000000000) (-933827399/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-635840803/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-91673863/2500000000) := imul_px (-635840803/10000000000) (-91673863/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (295149257/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (276889479/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-997844217/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1066566329/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (2605883384256312699441/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (130576185394761640197/2355200000000000000) := imul_nn (2605883384256312699441/47104000000000000000) (130576185394761640197/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2650925/524288) (2713811/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (5239/1024) (31443/524288) (by norm_num) hx13
  have hc13r : (337080193/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4480846549/10000000000) := cos_encl2 _ (5239/1024) (isub (337080193/1000000000) (4480846549/10000000000) (imul_nn (3922291027/10000000000) (982339363/2500000000) pt143.1 hd13.1 (by norm_num)) (imul_nx (-551489097/10000000000) (551489097/10000000000) pt143.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9431313727/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1788693543/2000000000) := sin_encl2 _ (5239/1024) (iadd (-9431313727/10000000000) (-1788693543/2000000000) (imul_py (-9195659303/10000000000) (-9179122139/10000000000) pt143.2 hd13.1 (by norm_num)) (imul_px (-29456803/1250000000) (29456803/1250000000) pt143.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (337080193/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (4480846549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9431313727/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1788693543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (313095991/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (901873803/10000000000) := imul_nn (313095991/5000000000) (901873803/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-949134799/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1661422977/10000000000) := imul_px (-949134799/5000000000) (-1661422977/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (2101938267/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (5332105467/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-6887490683/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-758911127/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp76 rp77 h1 h2
  have hx14r : (33514675569220436661/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (167936083287957630501/2944000000000000000) := imul_nn (33514675569220436661/588800000000000000) (167936083287957630501/2944000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (389399/1048576) (518889/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (887/2048) (64745/1048576) (by norm_num) hx14
  have hc14r : (4400112067/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9335809147/10000000000) := cos_encl2 _ (887/2048) (isub (4400112067/5000000000) (9335809147/10000000000) (imul_nn (1811873077/2000000000) (1134583487/1250000000) pt144.1 hd14.1 (by norm_num)) (imul_px (-259141251/10000000000) (259141251/10000000000) pt144.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1133897/3125000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4757360227/10000000000) := sin_encl2 _ (887/2048) (iadd (1133897/3125000) (4757360227/10000000000) (imul_nn (2094457551/5000000000) (167876621/400000000) pt144.2 hd14.1 (by norm_num)) (imul_px (-280222351/5000000000) (280222351/5000000000) pt144.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4400112067/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9335809147/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1133897/3125000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (4757360227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1557208907/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1793999231/10000000000) := imul_nn (1557208907/10000000000) (1793999231/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (642061649/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (914189703/10000000000) := imul_nn (642061649/10000000000) (914189703/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (1829573587/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3563052349/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3122714517/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-720091483/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp146 rp147 h1 h2
  have hx15r : (2751267974260646183889/47104000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (5385201126278777661/92000000000000000) := imul_nn (2751267974260646183889/47104000000000000000) (5385201126278777661/92000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (974947/524288) (1041309/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (1969/1024) (33181/524288) (by norm_num) hx15
  have hc15r : (-404233759/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1423655469/5000000000) := cos_encl2 _ (1969/1024) (isub (-404233759/1000000000) (-1423655469/5000000000) (imul_py (-3448277143/10000000000) (-688274277/2000000000) pt145.1 hd15.1 (by norm_num)) (imul_px (-594060447/10000000000) (594060447/10000000000) pt145.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4574813957/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4802446793/5000000000) := sin_encl2 _ (1969/1024) (iadd (4574813957/5000000000) (4802446793/5000000000) (imul_nn (2341965391/2500000000) (293333123/312500000) pt145.2 hd15.1 (by norm_num)) (imul_nx (-4364673/200000000) (4364673/200000000) pt145.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-404233759/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1423655469/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4574813957/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4802446793/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-744005099/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-240765747/5000000000) := imul_px (-744005099/10000000000) (-240765747/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (6044401/39062500) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (883905617/5000000000) := imul_nn (6044401/39062500) (883905617/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (116605683/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1661143301/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-2349031189/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-556277349/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-311464369/1250000000) (-125260011/1250000000) hM hS15 (by norm_num)
  have e2 := imul_px (-101549120981/10000000000) (-2999506301/1250000000) hT hI15 (by norm_num)
  have e3 := icmul (-2232015297/2000000000) (-722297241/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-57600456209/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-16110551453/5000000000) := iadd (-57600456209/5000000000) (-16110551453/5000000000) (iadd (-104040835933/10000000000) (-390595789/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15718754391/2500000000) (35905790189/2500000000) hT hS15 (by norm_num)
  have f2 := imul_nx (382440677/10000000000) (110110837/625000000) hM hI15 (by norm_num)
  have f3 := icmul (18133203/7812500) (2651716851/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (17298037831/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (120030220239/10000000000) := isub (17298037831/5000000000) (120030220239/10000000000) (isub (15278311043/2500000000) (143240720079/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (165526451/10000000000) (279001913/10000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (33374258671/10000000000) (19105714487/5000000000) hT hi15 (by norm_num)
  have hY := iadd (16769892561/5000000000) (38490430887/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-8040874911/5000000000) (-10385874981/10000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-662929213/10000000000) (-66488411/1250000000) hM hi15 (by norm_num)
  have hYI := isub (-7774921267/5000000000) (-1215368221/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-233729472127/500000000) (-930823434423/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (53921057659/10000000000) (67547209367/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (224110399513/10000000000) (347791838099/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (8343564667/10000000000) (2388214311/2000000000) hwi hi15 (by norm_num)
  have hZ := iadd (11622698209/500000000) (179866454827/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-251277341/500000000) (-519293749/2000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-826379173087/10000000000) (-180040643131/2500000000) hw hi15 (by norm_num)
  have hZI := isub (89392128213/1250000000) (411891352171/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-2663094339/200000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-23496239651/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (21715266011/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (66190856043/5000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23496239651/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (23496239651/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (21715266011/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (5/8) (21/32) (509079/23552) (771975/4194304) (23496239651/5000000000) (21715266011/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (1015959/47104) ≤ t) (h4 : t ≤ (509079/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1015959/47104) ≤ t ∧ t ≤ (509079/23552) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp91 rp92 h1 h2
  have hx2r : (352104558206777652213/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (176433336766364405943/11776000000000000000) := imul_nn (352104558206777652213/23552000000000000000) (176433336766364405943/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2499511/1048576) (2533449/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4915/2048) (16969/1048576) (by norm_num) hx2
  have hc2r : (-748259867/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7262990827/10000000000) := cos_encl2 _ (4915/2048) (isub (-748259867/1000000000) (-7262990827/10000000000) (imul_py (-7373277489/10000000000) (-921539001/1250000000) pt132.1 hd2.1 (by norm_num)) (imul_px (-109321181/10000000000) (109321181/10000000000) pt132.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1658786577/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3437336447/5000000000) := sin_encl2 _ (4915/2048) (iadd (1658786577/2500000000) (3437336447/5000000000) (imul_nn (6754467317/10000000000) (1351070377/2000000000) pt132.2 hd2.1 (by norm_num)) (imul_nx (-119321009/10000000000) (119321009/10000000000) pt132.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-748259867/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7262990827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1658786577/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3437336447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-949580167/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4509799919/10000000000) := imul_px (-949580167/2000000000) (-4509799919/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2059976599/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4362156333/10000000000) := imul_nn (2059976599/5000000000) (4362156333/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1050419833/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5490200081/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2059976599/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4362156333/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp94 rp95 h1 h2
  have hx3r : (558072521091008746851/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (559280445303325341921/23552000000000000000) := imul_nn (558072521091008746851/23552000000000000000) (559280445303325341921/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5081165/1048576) (5135283/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (9977/2048) (27059/1048576) (by norm_num) hx3
  have hc3r : (1329895543/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (920003447/5000000000) := cos_encl2 _ (9977/2048) (isub (1329895543/10000000000) (920003447/5000000000) (imul_nn (158468731/1000000000) (1585215127/10000000000) pt133.1 hd3.1 (by norm_num)) (imul_nx (-254791767/10000000000) (254791767/10000000000) pt133.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-38728369/39062500) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9829360497/10000000000) := sin_encl2 _ (9977/2048) (iadd (-38728369/39062500) (-9829360497/10000000000) (imul_py (-9873555237/10000000000) (-2467566931/2500000000) pt133.2 hd3.1 (by norm_num)) (imul_px (-40907227/10000000000) (40907227/10000000000) pt133.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1329895543/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (920003447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-38728369/39062500) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9829360497/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (624879883/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (22369113/250000000) := imul_nn (624879883/10000000000) (22369113/250000000) hp3 hc3 (by norm_num)
  have hi3 : (-4821236957/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-923707079/2000000000) := imul_px (-4821236957/10000000000) (-923707079/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (734622381/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6384964601/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-701283759/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-128189531/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp97 rp98 h1 h2
  have hx4r : (704209116414027725361/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35286667353250278081/1177600000000000000) := imul_nn (704209116414027725361/23552000000000000000) (35286667353250278081/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2499511/524288) (2533449/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (4915/1024) (16969/524288) (by norm_num) hx4
  have hc4r : (275082373/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (149433293/1250000000) := cos_encl2 _ (4915/1024) (isub (275082373/5000000000) (149433293/1250000000) (imul_nn (436293453/5000000000) (109130523/1250000000) pt134.1 hd4.1 (by norm_num)) (imul_nx (-4030277/125000000) (4030277/125000000) pt134.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-312189799/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1985668459/2000000000) := sin_encl2 _ (4915/1024) (iadd (-312189799/312500000) (-1985668459/2000000000) (imul_py (-1992363359/2000000000) (-2489149767/2500000000) pt134.2 hd4.1 (by norm_num)) (imul_px (-28256773/10000000000) (28256773/10000000000) pt134.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (275082373/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (149433293/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-312189799/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1985668459/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (662867/31250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (481321959/10000000000) := imul_nn (662867/31250000) (481321959/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2011115493/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3827898037/10000000000) := imul_px (-2011115493/5000000000) (-3827898037/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (761137061/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (42914291/62500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-944702949/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4084277099/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp100 rp101 h1 h2
  have hx5r : (1635122932077687912153/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (81933104302449227421/2355200000000000000) := imul_nn (1635122932077687912153/47104000000000000000) (81933104302449227421/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (54013/16384) (55251/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (6829/2048) (619/16384) (by norm_num) hx5
  have hc5r : (-988698303/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1216892171/1250000000) := cos_encl2 _ (6829/2048) (isub (-988698303/1000000000) (-1216892171/1250000000) (imul_py (-2453640623/2500000000) (-4903778953/5000000000) pt135.1 hd5.1 (by norm_num)) (imul_nx (-36210269/5000000000) (36210269/5000000000) pt135.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1143832237/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544693127/10000000000) := sin_encl2 _ (6829/2048) (iadd (-1143832237/5000000000) (-1544693127/10000000000) (imul_py (-1916862827/10000000000) (-957747387/5000000000) pt135.2 hd5.1 (by norm_num)) (imul_nx (-370801647/10000000000) (370801647/10000000000) pt135.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-988698303/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1216892171/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1143832237/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1544693127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-687693431/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1609793067/5000000000) := imul_px (-687693431/2000000000) (-1609793067/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-397798759/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-63857247/1250000000) := imul_px (-397798759/5000000000) (-63857247/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (2650629333/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1823350213/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-5519112263/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-183805403/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp103 rp104 h1 h2
  have hx6r : (1820354158596516624039/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (182429423767120418331/4710400000000000000) := imul_nn (1820354158596516624039/47104000000000000000) (182429423767120418331/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (496139/524288) (540149/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (253/256) (22005/524288) (by norm_num) hx6
  have hc6r : (5145920369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5851753551/10000000000) := cos_encl2 _ (253/256) (isub (5145920369/10000000000) (5851753551/10000000000) (imul_nn (5496414229/10000000000) (5501259691/10000000000) pt136.1 hd6.1 (by norm_num)) (imul_px (-17524693/500000000) (17524693/500000000) pt136.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8112567001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (536356959/625000000) := sin_encl2 _ (253/256) (iadd (8112567001/10000000000) (536356959/625000000) (imul_nn (8343461509/10000000000) (2087704209/2500000000) pt136.2 hd6.1 (by norm_num)) (imul_px (-57723627/2500000000) (57723627/2500000000) pt136.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5145920369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5851753551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8112567001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (536356959/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1501356691/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (902806137/5000000000) := imul_nn (1501356691/10000000000) (902806137/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2366895691/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (264796581/1000000000) := imul_nn (2366895691/10000000000) (264796581/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (518998253/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (54523127/100000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-788054143/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-389433853/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp106 rp107 h1 h2
  have hx7r : (1976964929123137834461/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (247655498192845819029/5888000000000000000) := imul_nn (1976964929123137834461/47104000000000000000) (247655498192845819029/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4478321/1048576) (4573839/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1105/256) (47759/1048576) (by norm_num) hx7
  have hc7r : (-4277371077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107279041/312500000) := cos_encl2 _ (1105/256) (isub (-4277371077/10000000000) (-107279041/312500000) (imul_py (-3857150597/10000000000) (-120410931/312500000) pt137.1 hd7.1 (by norm_num)) (imul_nx (-1313189/31250000) (1313189/31250000) pt137.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9401859393/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1808185987/2000000000) := sin_encl2 _ (1105/256) (iadd (-9401859393/10000000000) (-1808185987/2000000000) (imul_py (-9226179561/10000000000) (-9216609767/10000000000) pt137.2 hd7.1 (by norm_num)) (imul_nx (-21959979/1250000000) (21959979/1250000000) pt137.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4277371077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-107279041/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9401859393/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1808185987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1192838319/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-56304063/625000000) := imul_px (-1192838319/10000000000) (-56304063/625000000) hp7 hc7 (by norm_num)
  have hi7 : (-104876551/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-37070461/156250000) := imul_px (-104876551/400000000) (-37070461/156250000) hp7 hs7 (by norm_num)
  have hS7 : (591829541/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1137861923/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5774130347/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4319678769/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp109 rp110 h1 h2
  have hx8r : (2112627349242554581059/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1058600020597282820433/23552000000000000000) := imul_nn (2112627349242554581059/47104000000000000000) (1058600020597282820433/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (910105/1048576) (1011943/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1877/2048) (50919/1048576) (by norm_num) hx8
  have hc8r : (1423372353/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6471293881/10000000000) := cos_encl2 _ (1877/2048) (isub (1423372353/2500000000) (6471293881/10000000000) (imul_nn (1519700957/2500000000) (1217195893/2000000000) pt138.1 hd8.1 (by norm_num)) (imul_px (-24082151/625000000) (24082151/625000000) pt138.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (953737011/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8230323613/10000000000) := sin_encl2 _ (1877/2048) (iadd (953737011/1250000000) (8230323613/10000000000) (imul_nn (7925432119/10000000000) (3967393791/5000000000) pt138.2 hd8.1 (by norm_num)) (imul_px (-295536031/10000000000) (295536031/10000000000) pt138.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1423372353/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6471293881/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (953737011/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8230323613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (85189079/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (826625117/5000000000) := imul_nn (85189079/625000000) (826625117/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (456650587/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (262829673/1250000000) := imul_nn (456650587/2500000000) (262829673/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (4322172969/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3102348963/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-3947527999/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-443408277/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp112 rp113 h1 h2
  have hx9r : (558072521091244449339/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1118560890606199130769/23552000000000000000) := imul_nn (558072521091244449339/11776000000000000000) (1118560890606199130769/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3573535/1048576) (3681505/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7085/2048) (53985/1048576) (by norm_num) hx9
  have hc9r : (-9659917019/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1865099437/2000000000) := cos_encl2 _ (7085/2048) (isub (-9659917019/10000000000) (-1865099437/2000000000) (imul_py (-593687603/625000000) (-2371603139/2500000000) pt139.1 hd9.1 (by norm_num)) (imul_nx (-160915371/10000000000) (160915371/10000000000) pt139.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1807291207/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1316172433/5000000000) := sin_encl2 _ (7085/2048) (iadd (-1807291207/5000000000) (-1316172433/5000000000) (imul_py (-3125534787/10000000000) (-3121392493/10000000000) pt139.2 hd9.1 (by norm_num)) (imul_nx (-489047627/10000000000) (489047627/10000000000) pt139.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9659917019/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1865099437/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1807291207/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1316172433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2284294243/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-205887507/1000000000) := imul_px (-2284294243/10000000000) (-205887507/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-854745417/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-116233357/2000000000) := imul_px (-854745417/10000000000) (-116233357/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1018939363/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (518227857/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-600284177/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-279820817/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp115 rp116 h1 h2
  have hx10r : (233933204849218704249/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25482559055581957437/512000000000000000) := imul_nn (233933204849218704249/4710400000000000000) (25482559055581957437/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2978173/524288) (3034755/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (367/64) (28291/524288) (by norm_num) hx10
  have hc10r : (4118769013/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4406478139/5000000000) := cos_encl2 _ (367/64) (isub (4118769013/5000000000) (4406478139/5000000000) (imul_nn (1703807349/2000000000) (8531457559/10000000000) pt140.1 hd10.1 (by norm_num)) (imul_nx (-281498719/10000000000) (281498719/10000000000) pt140.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5677090447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4748766943/10000000000) := sin_encl2 _ (367/64) (iadd (-5677090447/10000000000) (-4748766943/10000000000) (imul_py (-521672617/1000000000) (-260456561/500000000) pt140.2 hd10.1 (by norm_num)) (imul_px (-460364277/10000000000) (460364277/10000000000) pt140.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4118769013/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4406478139/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5677090447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4748766943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1691597923/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (972393223/5000000000) := imul_nn (1691597923/10000000000) (972393223/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-626391883/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-975170527/10000000000) := imul_px (-626391883/5000000000) (-975170527/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3729476649/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3045304651/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3027528591/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-3773378697/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp118 rp119 h1 h2
  have hx11r : (1218081641728004124603/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1220718127581376008777/23552000000000000000) := imul_nn (1218081641728004124603/23552000000000000000) (1220718127581376008777/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1523857/1048576) (1641327/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3091/2048) (58735/1048576) (by norm_num) hx11
  have hc11r : (438051/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (58694143/500000000) := cos_encl2 _ (3091/2048) (isub (438051/80000000) (58694143/500000000) (imul_nn (61383737/1000000000) (122960373/2000000000) pt141.1 hd11.1 (by norm_num)) (imul_px (-111816199/2000000000) (111816199/2000000000) pt141.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9930987291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10015520591/10000000000) := sin_encl2 _ (3091/2048) (iadd (9930987291/10000000000) (10015520591/10000000000) (imul_nn (9965424841/10000000000) (9981083041/10000000000) pt141.2 hd11.1 (by norm_num)) (imul_px (-688751/200000000) (688751/200000000) pt141.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (438051/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (58694143/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9930987291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10015520591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (1316397/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (243338649/10000000000) := imul_nn (1316397/1250000000) (243338649/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1910005503/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (129759713/625000000) := imul_nn (1910005503/10000000000) (129759713/625000000) hp11 hs11 (by norm_num)
  have hS11 : (149600313/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6333947951/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4145051679/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1697223289/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp121 rp122 h1 h2
  have hx12r : (2524563275011014738417/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1265013792367879859547/23552000000000000000) := imul_nn (2524563275011014738417/47104000000000000000) (1265013792367879859547/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3491789/1048576) (3613747/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6939/2048) (60979/1048576) (by norm_num) hx12
  have hc12r : (-98394559/100000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9539150203/10000000000) := cos_encl2 _ (6939/2048) (isub (-98394559/100000000) (-9539150203/10000000000) (imul_py (-303046939/312500000) (-1936220811/2000000000) pt142.1 hd12.1 (by norm_num)) (imul_nx (-35488463/2500000000) (35488463/2500000000) pt142.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-3004944041/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29264333/156250000) := sin_encl2 _ (6939/2048) (iadd (-3004944041/10000000000) (-29264333/156250000) (imul_py (-2440994477/10000000000) (-609216719/2500000000) pt142.2 hd12.1 (by norm_num)) (imul_nx (-140987391/2500000000) (140987391/2500000000) pt142.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-98394559/100000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9539150203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-3004944041/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-29264333/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-963227049/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1728113331/10000000000) := imul_px (-963227049/5000000000) (-1728113331/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-36770877/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-339297873/10000000000) := imul_px (-36770877/625000000) (-339297873/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1813553727/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (230291731/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-4733385711/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1018260581/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp124 rp125 h1 h2
  have hx13r : (2605883384256312699441/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (130576185394761640197/2355200000000000000) := imul_nn (2605883384256312699441/47104000000000000000) (130576185394761640197/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2650925/524288) (2713811/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (5239/1024) (31443/524288) (by norm_num) hx13
  have hc13r : (337080193/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4480846549/10000000000) := cos_encl2 _ (5239/1024) (isub (337080193/1000000000) (4480846549/10000000000) (imul_nn (3922291027/10000000000) (982339363/2500000000) pt143.1 hd13.1 (by norm_num)) (imul_nx (-551489097/10000000000) (551489097/10000000000) pt143.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9431313727/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1788693543/2000000000) := sin_encl2 _ (5239/1024) (iadd (-9431313727/10000000000) (-1788693543/2000000000) (imul_py (-9195659303/10000000000) (-9179122139/10000000000) pt143.2 hd13.1 (by norm_num)) (imul_px (-29456803/1250000000) (29456803/1250000000) pt143.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (337080193/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (4480846549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9431313727/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1788693543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (144489653/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (208101421/2500000000) := imul_nn (144489653/2500000000) (208101421/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1752052669/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1533449397/10000000000) := imul_px (-1752052669/10000000000) (-1533449397/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (2391512339/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (339890019/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-324271919/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-3569970559/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-373879021/2000000000) (-149469521/2000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-35045861127/2500000000) (-38499317671/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (1878365489/2500000000) (2705318473/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-134539377657/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-13384941811/2000000000) := iadd (-134539377657/10000000000) (-13384941811/2000000000) (iadd (-142052839613/10000000000) (-77745982947/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (51581149889/10000000000) (918344891/78125000) hT hS13 (by norm_num)
  have f2 := imul_nx (1115615799/10000000000) (557342361/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (-22776684697/10000000000) (-19934842161/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (34643311303/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (69604607473/5000000000) := isub (34643311303/5000000000) (69604607473/5000000000) (isub (9870356089/2000000000) (116432530249/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-143069727/5000000000) (-90306033/5000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-18935402953/5000000000) (-33074085341/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-476961817/125000000) (-33254697407/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12465655857/10000000000) (719701517/400000000) hT hr13 (by norm_num)
  have v2 := imul_nx (59900367/1250000000) (120453621/2000000000) hM hi13 (by norm_num)
  have hYI := isub (1482923469/1250000000) (17513334989/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-467449178629/1000000000) (-930803903173/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (33700661037/5000000000) (2026416281/250000000) hT h2s (by norm_num)
  have g1 := imul_py (-48638419159/1250000000) (-268983065961/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-2840310443/2000000000) (-10335651669/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (-403308905487/10000000000) (-27931871763/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (779103491/2000000000) (3373600861/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (356835171011/5000000000) (818995581039/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-25471876987/312500000) (-7069231403/100000000) g3 g4 (by norm_num)
  have hPR2 : (-120497342451/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-1985469639/400000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (55304954703/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (128745962479/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1985469639/400000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (1985469639/400000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (55304954703/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (21/32) (11/16) (509079/23552) (3116699/16777216) (1985469639/400000000) (55304954703/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (495/23) ≤ t) (h4 : t ≤ (1015959/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (1015959/47104) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp148 rp149 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352104558207702174903/23552000000000000000) := imul_nn (34310785437671193/2300000000000000) (352104558207702174903/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (616395/262144) (624949/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4849/2048) (4277/262144) (by norm_num) hx2
  have hc2r : (-1816455137/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7036797503/10000000000) := cos_encl2 _ (4849/2048) (isub (-1816455137/2500000000) (-7036797503/10000000000) (imul_py (-7151784967/10000000000) (-1787708271/2500000000) pt90.1 hd2.1 (by norm_num)) (imul_px (-114035581/10000000000) (114035581/10000000000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3435901811/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7106103223/10000000000) := sin_encl2 _ (4849/2048) (iadd (3435901811/5000000000) (7106103223/10000000000) (imul_nn (3494244143/5000000000) (6989418559/10000000000) pt90.2 hd2.1 (by norm_num)) (imul_nx (-14585583/1250000000) (14585583/1250000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1816455137/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7036797503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3435901811/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7106103223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4511559141/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-85514473/200000000) := imul_px (-4511559141/10000000000) (-85514473/200000000) hp2 hc2 (by norm_num)
  have hi2 : (260966843/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1103096503/2500000000) := imul_nn (260966843/625000000) (1103096503/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (5488440859/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (114485527/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (260966843/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1103096503/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp150 rp151 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116145042183867555041/47104000000000000000) := imul_nn (54381308289025311/2300000000000000) (1116145042183867555041/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2513693/524288) (2540771/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (617/128) (13539/524288) (by norm_num) hx3
  have hc3r : (820048711/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (266774969/2000000000) := cos_encl2 _ (617/128) (isub (820048711/10000000000) (266774969/2000000000) (imul_nn (538391101/5000000000) (538570677/5000000000) pt93.1 hd3.1 (by norm_num)) (imul_nx (-256733491/10000000000) (256733491/10000000000) pt93.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-623102171/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4955344261/5000000000) := sin_encl2 _ (617/128) (iadd (-623102171/625000000) (-4955344261/5000000000) (imul_py (-397672763/400000000) (-9938504183/10000000000) pt93.2 hd3.1 (by norm_num)) (imul_px (-27815661/10000000000) (27815661/10000000000) pt93.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (820048711/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (266774969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-623102171/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4955344261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (372313353/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (626750041/10000000000) := imul_nn (372313353/10000000000) (626750041/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-234222461/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4499588417/10000000000) := imul_px (-234222461/500000000) (-4499588417/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1465188553/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6351026391/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-127244933/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-17440481/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp152 rp153 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70420911641495326401/2355200000000000000) := imul_nn (68621570875388421/2300000000000000) (70420911641495326401/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4930697/1048576) (4999031/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9697/2048) (34167/1048576) (by norm_num) hx4
  have hc4r : (-101154827/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (550483707/10000000000) := cos_encl2 _ (9697/2048) (isub (-101154827/10000000000) (550483707/10000000000) (imul_nn (22460479/1000000000) (22472409/1000000000) pt96.1 hd4.1 (by norm_num)) (imul_nx (-325759617/10000000000) (325759617/10000000000) pt96.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-10004797089/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-79878759/80000000) := sin_encl2 _ (9697/2048) (iadd (-10004797089/10000000000) (-79878759/80000000) (imul_py (-2499368659/2500000000) (-312255229/312500000) pt96.2 hd4.1 (by norm_num)) (imul_px (-7322453/10000000000) (7322453/10000000000) pt96.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-101154827/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550483707/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-10004797089/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-79878759/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-4875067/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (212240581/10000000000) := imul_px (-4875067/1250000000) (212240581/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3857378363/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-23040427/62500000) := imul_px (-3857378363/10000000000) (-23040427/62500000) hp4 hs4 (by norm_num)
  have hS4 : (1455438419/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1640816743/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-873271619/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-150946829/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp154 rp155 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (163512293207954000541/4710400000000000000) := imul_nn (159334353330883533/4600000000000000) (163512293207954000541/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3378483/1048576) (3457741/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1669/512) (39629/1048576) (by norm_num) hx5
  have hc5r : (-9974814389/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9878607731/10000000000) := cos_encl2 _ (1669/512) (isub (-9974814389/10000000000) (-9878607731/10000000000) (imul_py (-2482564241/2500000000) (-2480791289/2500000000) pt99.1 hd5.1 (by norm_num)) (imul_nx (-1782297/400000000) (1782297/400000000) pt99.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-777138487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401421709/5000000000) := sin_encl2 _ (1669/512) (iadd (-777138487/5000000000) (-401421709/5000000000) (imul_py (-294745297/2500000000) (-294534801/2500000000) pt99.2 hd5.1 (by norm_num)) (imul_nx (-187647893/5000000000) (187647893/5000000000) pt99.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9974814389/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9878607731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-777138487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-401421709/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3298854637/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1553391213/5000000000) := imul_px (-3298854637/10000000000) (-1553391213/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-64253499/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-63122757/2500000000) := imul_px (-64253499/1250000000) (-63122757/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (2522899039/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1728242273/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4880386087/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4026161753/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp156 rp157 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (364070831719673946651/9420800000000000000) := imul_nn (177384187453484979/4600000000000000) (364070831719673946651/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (904157/1048576) (992291/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (463/512) (44067/1048576) (by norm_num) hx6
  have hc6r : (2923303649/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1302540169/2000000000) := cos_encl2 _ (463/512) (isub (2923303649/5000000000) (1302540169/2000000000) (imul_nn (6176924319/10000000000) (386398989/625000000) pt102.1 hd6.1 (by norm_num)) (imul_px (-330317021/10000000000) (330317021/10000000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (7593147443/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4059862343/5000000000) := sin_encl2 _ (463/512) (iadd (7593147443/10000000000) (4059862343/5000000000) (imul_nn (981620703/1250000000) (1571981301/2000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-259818181/10000000000) (259818181/10000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2923303649/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1302540169/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (7593147443/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4059862343/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1612900217/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (95006299/500000000) := imul_nn (1612900217/10000000000) (95006299/500000000) hp6 hc6 (by norm_num)
  have hi6 : (8378869/40000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (473797283/2000000000) := imul_nn (8378869/40000000) (473797283/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (516974907/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2678305263/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2785668837/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-828587669/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp158 rp159 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (494241232281247989909/11776000000000000000) := imul_nn (192645104756383521/4600000000000000) (494241232281247989909/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4383113/1048576) (4478583/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4327/1024) (47735/1048576) (by norm_num) hx7
  have hc7r : (-635047503/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16682917/39062500) := cos_encl2 _ (4327/1024) (isub (-635047503/1250000000) (-16682917/39062500) (imul_py (-4678027077/10000000000) (-4673179699/10000000000) pt105.1 hd7.1 (by norm_num)) (imul_nx (-402352947/10000000000) (402352947/10000000000) pt105.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-282852813/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4308105027/5000000000) := sin_encl2 _ (4327/1024) (iadd (-282852813/312500000) (-4308105027/5000000000) (imul_py (-8838329179/10000000000) (-8829170891/10000000000) pt105.2 hd7.1 (by norm_num)) (imul_nx (-212960837/10000000000) (212960837/10000000000) pt105.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-635047503/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-16682917/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-282852813/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4308105027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-666594237/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1054623519/10000000000) := imul_px (-666594237/5000000000) (-1054623519/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1187615441/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2127657781/10000000000) := imul_px (-1187615441/5000000000) (-2127657781/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1401305391/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4301987007/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5160899719/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3784833119/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp160 rp161 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2112627349244409722193/47104000000000000000) := imul_nn (205864712626211199/4600000000000000) (2112627349244409722193/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808121/1048576) (910151/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (839/1024) (51015/1048576) (by norm_num) hx8
  have hc8r : (646349169/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7182560187/10000000000) := cos_encl2 _ (839/1024) (isub (646349169/1000000000) (7182560187/10000000000) (imul_nn (6818986043/10000000000) (3413532917/5000000000) pt108.1 hd8.1 (by norm_num)) (imul_px (-355494353/10000000000) (355494353/10000000000) pt108.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (6966130281/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3819537319/5000000000) := sin_encl2 _ (839/1024) (iadd (6966130281/10000000000) (3819537319/5000000000) (imul_nn (456142413/625000000) (7306926311/10000000000) pt108.2 hd8.1 (by norm_num)) (imul_px (-332148327/10000000000) (332148327/10000000000) pt108.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (646349169/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7182560187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (6966130281/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3819537319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (181251231/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1719511969/10000000000) := imul_nn (181251231/1250000000) (1719511969/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (781385511/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1828801977/10000000000) := imul_nn (781385511/5000000000) (1828801977/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (425262063/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (188171843/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-3598128697/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-978015571/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp162 rp163 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2232290084366833954449/47104000000000000000) := imul_nn (54381308289048279/1150000000000000) (2232290084366833954449/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3466053/1048576) (3573947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (6875/2048) (53947/1048576) (by norm_num) hx9
  have hc9r : (-4939485027/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2411543293/2500000000) := cos_encl2 _ (6875/2048) (isub (-4939485027/5000000000) (-2411543293/2500000000) (imul_py (-2442258997/2500000000) (-4878053619/5000000000) pt111.1 hd9.1 (by norm_num)) (imul_nx (-54967033/5000000000) (54967033/5000000000) pt111.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1319700571/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-203922631/1250000000) := sin_encl2 _ (6875/2048) (iadd (-1319700571/5000000000) (-203922631/1250000000) (imul_py (-267100633/1250000000) (-1066988563/5000000000) pt111.2 hd9.1 (by norm_num)) (imul_nx (-251298039/5000000000) (251298039/5000000000) pt111.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4939485027/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2411543293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1319700571/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-203922631/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2181073269/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1988350419/10000000000) := imul_px (-2181073269/10000000000) (-1988350419/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-582725451/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-67254799/2000000000) := imul_px (-582725451/10000000000) (-67254799/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (2071547361/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4033148557/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1045213537/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2292305137/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp164 rp165 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (50855044532479222077/1024000000000000000) := imul_nn (22795592420631789/460000000000000) (50855044532479222077/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2921891/524288) (2978397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (2881/512) (28253/524288) (by norm_num) hx10
  have hc10r : (758267133/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1031469917/1250000000) := cos_encl2 _ (2881/512) (isub (758267133/1000000000) (1031469917/1250000000) (imul_nn (1582292671/2000000000) (7922967311/10000000000) pt114.1 hd10.1 (by norm_num)) (imul_nx (-13151681/400000000) (13151681/400000000) pt114.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-51002461/78125000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5665545169/10000000000) := sin_encl2 _ (2881/512) (iadd (-51002461/78125000) (-5665545169/10000000000) (imul_py (-3050679801/5000000000) (-243700023/400000000) pt114.2 hd10.1 (by norm_num)) (imul_px (-213477703/5000000000) (213477703/5000000000) pt114.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (758267133/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1031469917/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-51002461/78125000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5665545169/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (362252973/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1694520763/10000000000) := imul_nn (362252973/2500000000) (1694520763/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1340606879/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-33833073/312500000) := imul_px (-1340606879/10000000000) (-33833073/312500000) hp10 hs10 (by norm_num)
  have hS10 : (3520559253/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (143191733/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-5521461027/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-3374963473/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp166 rp167 h1 h2
  have hx11r : (118695816003472983/2300000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2436163283457866438217/47104000000000000000) := imul_nn (118695816003472983/2300000000000000) (2436163283457866438217/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1406547/1048576) (1524141/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1431/1024) (58797/1048576) (by norm_num) hx11
  have hc11r : (233929281/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2277016427/10000000000) := cos_encl2 _ (1431/1024) (isub (233929281/2000000000) (2277016427/10000000000) (imul_nn (430493931/2500000000) (431171777/2500000000) pt117.1 hd11.1 (by norm_num)) (imul_px (-552329319/10000000000) (552329319/10000000000) pt117.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9737955827/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4973429337/5000000000) := sin_encl2 _ (1431/1024) (iadd (9737955827/10000000000) (4973429337/5000000000) (imul_nn (9834664533/10000000000) (615634373/625000000) pt117.2 hd11.1 (by norm_num)) (imul_px (-48354353/5000000000) (48354353/5000000000) pt117.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (233929281/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2277016427/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9737955827/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4973429337/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (52178703/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (437934369/10000000000) := imul_nn (52178703/2500000000) (437934369/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1737666711/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (956530489/5000000000) := imul_nn (1737666711/10000000000) (956530489/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (745854813/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6165603689/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-945948579/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-292380499/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp168 rp169 h1 h2
  have hx12r : (246005758328919237/4600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2524563275012873943387/47104000000000000000) := imul_nn (246005758328919237/4600000000000000) (2524563275012873943387/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3370017/1048576) (3491807/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6701/2048) (60895/1048576) (by norm_num) hx12
  have hc12r : (-9990628153/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9822903241/10000000000) := cos_encl2 _ (6701/2048) (isub (-9990628153/10000000000) (-9822903241/10000000000) (imul_py (-9915125609/10000000000) (-1979681157/2000000000) pt120.1 hd12.1 (by norm_num)) (imul_nx (-4718909/625000000) (4718909/625000000) pt120.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-75036811/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-361052973/5000000000) := sin_encl2 _ (6701/2048) (iadd (-75036811/400000000) (-361052973/5000000000) (imul_py (-260021859/2000000000) (-648958463/5000000000) pt120.2 hd12.1 (by norm_num)) (imul_nx (-28790549/500000000) (28790549/500000000) pt120.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9990628153/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9822903241/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-75036811/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-361052973/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1809906097/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-823280663/5000000000) := imul_px (-1809906097/10000000000) (-823280663/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-6796849/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-121042801/10000000000) := imul_px (-6796849/200000000) (-121042801/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (59980249/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4519042363/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2061818383/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-98934081/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp170 rp171 h1 h2
  have hx13r : (253929986388599301/4600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (260588338425817292037/4710400000000000000) := imul_nn (253929986388599301/4600000000000000) (260588338425817292037/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5176487/1048576) (5302105/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (10233/2048) (62809/1048576) (by norm_num) hx13
  have hc13r : (222383303/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3378796231/10000000000) := cos_encl2 _ (10233/2048) (isub (222383303/1000000000) (3378796231/10000000000) (imul_nn (699699911/2500000000) (2803829617/10000000000) pt123.1 hd13.1 (by norm_num)) (imul_nx (-287483307/5000000000) (287483307/5000000000) pt123.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2441707429/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-75309717/80000000) := sin_encl2 _ (10233/2048) (iadd (-2441707429/2500000000) (-75309717/80000000) (imul_py (-47994411/50000000) (-9581662141/10000000000) pt123.2 hd13.1 (by norm_num)) (imul_px (-41986879/2500000000) (41986879/2500000000) pt123.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (222383303/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3378796231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2441707429/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-75309717/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (175964471/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (144832581/2500000000) := imul_nn (175964471/5000000000) (144832581/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-83731309/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-744875759/5000000000) := imul_px (-83731309/500000000) (-744875759/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (227129691/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (5098372687/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-2899131473/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-1536348407/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-318648293/2000000000) (-127760451/2000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-25011877651/2000000000) (-66129779257/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (2287538123/5000000000) (1882823553/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-61038776737/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-592372873/100000000) := iadd (-61038776737/5000000000) (-592372873/100000000) (iadd (-3166315743/250000000) (-8346072689/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (381892653/78125000) (109963859051/10000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (432097989/5000000000) (1811957171/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-1088507017/500000000) (-9683384867/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (66437072147/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (130869803413/10000000000) := isub (66437072147/10000000000) (130869803413/10000000000) (isub (47070302413/10000000000) (109099663073/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-181040727/10000000000) (-49490007/5000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-1444761837/400000000) (-32062043539/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-9075021663/2500000000) (-32161023553/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3787061441/5000000000) (6247620761/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (209496307/5000000000) (261660341/5000000000) hM hi13 (by norm_num)
  have hYI := isub (35254011/50000000) (3019062227/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2327107414183/5000000000) (-2316893072867/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (80706521739/10000000000) (18872370181/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-269632778449/10000000000) (-40769086393/2500000000) hw hr13 (by norm_num)
  have g2 := imul_px (-493815081/312500000) (-12023266327/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (-285434861041/10000000000) (-175099611899/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (35503701/125000000) (2733334083/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (690318994469/10000000000) (779406999893/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-776566703813/10000000000) (-684852326303/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-53913376173/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-42209677383/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (55420956001/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (122954323299/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (42209677383/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (42209677383/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (55420956001/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (11/16) (23/32) (1015959/47104) (2876631/16777216) (42209677383/10000000000) (55420956001/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (495/23) ≤ t) (h4 : t ≤ (1015959/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (1015959/47104) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp172 rp173 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352104558207702174903/23552000000000000000) := imul_nn (34310785437671193/2300000000000000) (352104558207702174903/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (616395/262144) (624949/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4849/2048) (4277/262144) (by norm_num) hx2
  have hc2r : (-1816455137/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7036797503/10000000000) := cos_encl2 _ (4849/2048) (isub (-1816455137/2500000000) (-7036797503/10000000000) (imul_py (-7151784967/10000000000) (-1787708271/2500000000) pt90.1 hd2.1 (by norm_num)) (imul_px (-114035581/10000000000) (114035581/10000000000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3435901811/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7106103223/10000000000) := sin_encl2 _ (4849/2048) (iadd (3435901811/5000000000) (7106103223/10000000000) (imul_nn (3494244143/5000000000) (6989418559/10000000000) pt90.2 hd2.1 (by norm_num)) (imul_nx (-14585583/1250000000) (14585583/1250000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1816455137/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7036797503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3435901811/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7106103223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-882977121/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-261506491/625000000) := imul_px (-882977121/2000000000) (-261506491/625000000) hp2 hc2 (by norm_num)
  have hi2 : (408599793/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2158918777/5000000000) := imul_nn (408599793/1000000000) (2158918777/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1117022879/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (363493509/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (408599793/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2158918777/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp174 rp175 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116145042183867555041/47104000000000000000) := imul_nn (54381308289025311/2300000000000000) (1116145042183867555041/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2513693/524288) (2540771/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (617/128) (13539/524288) (by norm_num) hx3
  have hc3r : (820048711/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (266774969/2000000000) := cos_encl2 _ (617/128) (isub (820048711/10000000000) (266774969/2000000000) (imul_nn (538391101/5000000000) (538570677/5000000000) pt93.1 hd3.1 (by norm_num)) (imul_nx (-256733491/10000000000) (256733491/10000000000) pt93.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-623102171/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4955344261/5000000000) := sin_encl2 _ (617/128) (iadd (-623102171/625000000) (-4955344261/5000000000) (imul_py (-397672763/400000000) (-9938504183/10000000000) pt93.2 hd3.1 (by norm_num)) (imul_px (-27815661/10000000000) (27815661/10000000000) pt93.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (820048711/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (266774969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-623102171/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4955344261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (44968519/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (605597859/10000000000) := imul_nn (44968519/1250000000) (605597859/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2263176889/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1086932957/2500000000) := imul_px (-2263176889/5000000000) (-1086932957/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (5944862547/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6421494003/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-55044481/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-14947137/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp176 rp177 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70420911641495326401/2355200000000000000) := imul_nn (68621570875388421/2300000000000000) (70420911641495326401/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4930697/1048576) (4999031/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9697/2048) (34167/1048576) (by norm_num) hx4
  have hc4r : (-101154827/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (550483707/10000000000) := cos_encl2 _ (9697/2048) (isub (-101154827/10000000000) (550483707/10000000000) (imul_nn (22460479/1000000000) (22472409/1000000000) pt96.1 hd4.1 (by norm_num)) (imul_nx (-325759617/10000000000) (325759617/10000000000) pt96.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-10004797089/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-79878759/80000000) := sin_encl2 _ (9697/2048) (iadd (-10004797089/10000000000) (-79878759/80000000) (imul_py (-2499368659/2500000000) (-312255229/312500000) pt96.2 hd4.1 (by norm_num)) (imul_px (-7322453/10000000000) (7322453/10000000000) pt96.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-101154827/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550483707/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-10004797089/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-79878759/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-37347037/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (40648451/2000000000) := imul_px (-37347037/10000000000) (40648451/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3693837787/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3530174211/10000000000) := imul_px (-3693837787/10000000000) (-3530174211/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (590751551/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3312368129/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-826838727/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-712013697/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp178 rp179 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (163512293207954000541/4710400000000000000) := imul_nn (159334353330883533/4600000000000000) (163512293207954000541/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3378483/1048576) (3457741/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1669/512) (39629/1048576) (by norm_num) hx5
  have hc5r : (-9974814389/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9878607731/10000000000) := cos_encl2 _ (1669/512) (isub (-9974814389/10000000000) (-9878607731/10000000000) (imul_py (-2482564241/2500000000) (-2480791289/2500000000) pt99.1 hd5.1 (by norm_num)) (imul_nx (-1782297/400000000) (1782297/400000000) pt99.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-777138487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401421709/5000000000) := sin_encl2 _ (1669/512) (iadd (-777138487/5000000000) (-401421709/5000000000) (imul_py (-294745297/2500000000) (-294534801/2500000000) pt99.2 hd5.1 (by norm_num)) (imul_nx (-187647893/5000000000) (187647893/5000000000) pt99.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9974814389/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9878607731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-777138487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-401421709/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3137042007/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1477195549/5000000000) := imul_px (-3137042007/10000000000) (-1477195549/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-19552573/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-120053023/5000000000) := imul_px (-19552573/400000000) (-120053023/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2770473503/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (91758629/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-115575199/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3800174531/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp180 rp181 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (364070831719673946651/9420800000000000000) := imul_nn (177384187453484979/4600000000000000) (364070831719673946651/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (904157/1048576) (992291/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (463/512) (44067/1048576) (by norm_num) hx6
  have hc6r : (2923303649/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1302540169/2000000000) := cos_encl2 _ (463/512) (isub (2923303649/5000000000) (1302540169/2000000000) (imul_nn (6176924319/10000000000) (386398989/625000000) pt102.1 hd6.1 (by norm_num)) (imul_px (-330317021/10000000000) (330317021/10000000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (7593147443/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4059862343/5000000000) := sin_encl2 _ (463/512) (iadd (7593147443/10000000000) (4059862343/5000000000) (imul_nn (981620703/1250000000) (1571981301/2000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-259818181/10000000000) (259818181/10000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2923303649/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1302540169/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (7593147443/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4059862343/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (305014311/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (898328503/5000000000) := imul_nn (305014311/2000000000) (898328503/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (247581473/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1119993117/5000000000) := imul_nn (247581473/1250000000) (1119993117/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2147772529/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2733501083/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-165147261/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1560188297/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp182 rp183 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (494241232281247989909/11776000000000000000) := imul_nn (192645104756383521/4600000000000000) (494241232281247989909/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4383113/1048576) (4478583/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4327/1024) (47735/1048576) (by norm_num) hx7
  have hc7r : (-635047503/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16682917/39062500) := cos_encl2 _ (4327/1024) (isub (-635047503/1250000000) (-16682917/39062500) (imul_py (-4678027077/10000000000) (-4673179699/10000000000) pt105.1 hd7.1 (by norm_num)) (imul_nx (-402352947/10000000000) (402352947/10000000000) pt105.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-282852813/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4308105027/5000000000) := sin_encl2 _ (4327/1024) (iadd (-282852813/312500000) (-4308105027/5000000000) (imul_py (-8838329179/10000000000) (-8829170891/10000000000) pt105.2 hd7.1 (by norm_num)) (imul_nx (-212960837/10000000000) (212960837/10000000000) pt105.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-635047503/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-16682917/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-282852813/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4308105027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-627266691/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-992403183/10000000000) := imul_px (-627266691/5000000000) (-992403183/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-447019531/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1001065459/5000000000) := imul_px (-447019531/2000000000) (-1001065459/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (760252919/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4474598983/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4877453831/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-712463843/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp184 rp185 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2112627349244409722193/47104000000000000000) := imul_nn (205864712626211199/4600000000000000) (2112627349244409722193/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808121/1048576) (910151/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (839/1024) (51015/1048576) (by norm_num) hx8
  have hc8r : (646349169/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7182560187/10000000000) := cos_encl2 _ (839/1024) (isub (646349169/1000000000) (7182560187/10000000000) (imul_nn (6818986043/10000000000) (3413532917/5000000000) pt108.1 hd8.1 (by norm_num)) (imul_px (-355494353/10000000000) (355494353/10000000000) pt108.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (6966130281/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3819537319/5000000000) := sin_encl2 _ (839/1024) (iadd (6966130281/10000000000) (3819537319/5000000000) (imul_nn (456142413/625000000) (7306926311/10000000000) pt108.2 hd8.1 (by norm_num)) (imul_px (-332148327/10000000000) (332148327/10000000000) pt108.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (646349169/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7182560187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (6966130281/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3819537319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1358780901/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (805663359/5000000000) := imul_nn (1358780901/10000000000) (805663359/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (732223791/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (26777197/156250000) := imul_nn (732223791/5000000000) (26777197/156250000) hp8 hs8 (by norm_num)
  have hS8 : (4399792577/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6085925701/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-3413006249/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1848578607/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp186 rp187 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2232290084366833954449/47104000000000000000) := imul_nn (54381308289048279/1150000000000000) (2232290084366833954449/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3466053/1048576) (3573947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (6875/2048) (53947/1048576) (by norm_num) hx9
  have hc9r : (-4939485027/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2411543293/2500000000) := cos_encl2 _ (6875/2048) (isub (-4939485027/5000000000) (-2411543293/2500000000) (imul_py (-2442258997/2500000000) (-4878053619/5000000000) pt111.1 hd9.1 (by norm_num)) (imul_nx (-54967033/5000000000) (54967033/5000000000) pt111.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1319700571/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-203922631/1250000000) := sin_encl2 _ (6875/2048) (iadd (-1319700571/5000000000) (-203922631/1250000000) (imul_py (-267100633/1250000000) (-1066988563/5000000000) pt111.2 hd9.1 (by norm_num)) (imul_nx (-251298039/5000000000) (251298039/5000000000) pt111.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4939485027/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2411543293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1319700571/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-203922631/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1018169709/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-74256213/400000000) := imul_px (-1018169709/5000000000) (-74256213/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-54405637/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-78489791/2500000000) := imul_px (-54405637/1000000000) (-78489791/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (2363453159/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (528690047/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3957062619/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2162537771/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp188 rp189 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (50855044532479222077/1024000000000000000) := imul_nn (22795592420631789/460000000000000) (50855044532479222077/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2921891/524288) (2978397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (2881/512) (28253/524288) (by norm_num) hx10
  have hc10r : (758267133/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1031469917/1250000000) := cos_encl2 _ (2881/512) (isub (758267133/1000000000) (1031469917/1250000000) (imul_nn (1582292671/2000000000) (7922967311/10000000000) pt114.1 hd10.1 (by norm_num)) (imul_nx (-13151681/400000000) (13151681/400000000) pt114.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-51002461/78125000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5665545169/10000000000) := sin_encl2 _ (2881/512) (iadd (-51002461/78125000) (-5665545169/10000000000) (imul_py (-3050679801/5000000000) (-243700023/400000000) pt114.2 hd10.1 (by norm_num)) (imul_px (-213477703/5000000000) (213477703/5000000000) pt114.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (758267133/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1031469917/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-51002461/78125000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5665545169/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (674204787/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1576873841/10000000000) := imul_nn (674204787/5000000000) (1576873841/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-623765717/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-503745647/5000000000) := imul_px (-623765717/5000000000) (-503745647/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3711862733/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5806394217/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-5204594053/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-634005813/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp190 rp191 h1 h2
  have hx11r : (118695816003472983/2300000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2436163283457866438217/47104000000000000000) := imul_nn (118695816003472983/2300000000000000) (2436163283457866438217/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1406547/1048576) (1524141/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1431/1024) (58797/1048576) (by norm_num) hx11
  have hc11r : (233929281/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2277016427/10000000000) := cos_encl2 _ (1431/1024) (isub (233929281/2000000000) (2277016427/10000000000) (imul_nn (430493931/2500000000) (431171777/2500000000) pt117.1 hd11.1 (by norm_num)) (imul_px (-552329319/10000000000) (552329319/10000000000) pt117.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9737955827/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4973429337/5000000000) := sin_encl2 _ (1431/1024) (iadd (9737955827/10000000000) (4973429337/5000000000) (imul_nn (9834664533/10000000000) (615634373/625000000) pt117.2 hd11.1 (by norm_num)) (imul_px (-48354353/5000000000) (48354353/5000000000) pt117.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (233929281/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2277016427/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9737955827/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4973429337/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (193646527/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (20315877/500000000) := imul_nn (193646527/10000000000) (20315877/500000000) hp11 hc11 (by norm_num)
  have hi11 : (806107437/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (354989371/2000000000) := imul_nn (806107437/5000000000) (354989371/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (195275463/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6212711757/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-3592379179/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-139508221/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2812281/16777216) := rpow_mid 12 (by norm_num) rp192 rp193 h1 h2
  have hx12r : (246005758328919237/4600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2524563275012873943387/47104000000000000000) := imul_nn (246005758328919237/4600000000000000) (2524563275012873943387/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3370017/1048576) (3491807/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6701/2048) (60895/1048576) (by norm_num) hx12
  have hc12r : (-9990628153/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9822903241/10000000000) := cos_encl2 _ (6701/2048) (isub (-9990628153/10000000000) (-9822903241/10000000000) (imul_py (-9915125609/10000000000) (-1979681157/2000000000) pt120.1 hd12.1 (by norm_num)) (imul_nx (-4718909/625000000) (4718909/625000000) pt120.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-75036811/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-361052973/5000000000) := sin_encl2 _ (6701/2048) (iadd (-75036811/400000000) (-361052973/5000000000) (imul_py (-260021859/2000000000) (-648958463/5000000000) pt120.2 hd12.1 (by norm_num)) (imul_nx (-28790549/500000000) (28790549/500000000) pt120.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9990628153/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9822903241/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-75036811/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-361052973/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-334935829/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-304707723/2000000000) := imul_px (-334935829/2000000000) (-304707723/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-62890231/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-13999887/1250000000) := imul_px (-62890231/2000000000) (-13999887/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (446166023/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2344586571/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1953415167/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-753540653/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1318829947/10000000000) (-69713441/1250000000) hM hS12 (by norm_num)
  have e2 := imul_px (-84264169483/10000000000) (-8108752679/2500000000) hT hI12 (by norm_num)
  have e3 := icmul (-1004807487/500000000) (-914123169/500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-10567914917/1000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-6409397703/1250000000) := iadd (-10567914917/1000000000) (-6409397703/1250000000) (iadd (-8558299943/1000000000) (-8248179561/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (48011343779/10000000000) (101138070147/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (188385163/5000000000) (1073043/9765625) hM hI12 (by norm_num)
  have f3 := icmul (-188670693/500000000) (-41999661/312500000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (48256536899/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (104534713681/10000000000) := isub (48256536899/10000000000) (104534713681/10000000000) (isub (46912547747/10000000000) (100761299821/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (380884653/10000000000) (47100351/1000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-847776943/1250000000) (-1205207663/5000000000) hT hi12 (by norm_num)
  have hY := iadd (-6401330891/10000000000) (-242426477/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4515023537/1250000000) (-32789200627/10000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (13999887/5000000000) (22109847/2500000000) hM hi12 (by norm_num)
  have hYI := isub (-9052156921/2500000000) (-32817200401/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-290879881851/625000000) (-579206178373/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (18831521739/2000000000) (2696052883/250000000) hT h2s (by norm_num)
  have g1 := imul_nx (352977191519/5000000000) (389704377469/5000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-3391107773/10000000000) (-210911341/2000000000) hwi hi12 (by norm_num)
  have hZ := iadd (140512655053/2000000000) (778354198233/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4515023537/2500000000) (-7172637637/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (518964547/100000000) (146348023703/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-164408117851/10000000000) (-33120864987/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-99830531629/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-4266927869/1000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (31761707029/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (12217901551/1000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4266927869/1000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (4266927869/1000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (31761707029/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (23/32) (3/4) (1015959/47104) (2812281/16777216) (4266927869/1000000000) (31761707029/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

end RB2_H2_c4
end EM

#print axioms EM.RB2_H2_c4.tile0
#print axioms EM.RB2_H2_c4.tile1
#print axioms EM.RB2_H2_c4.tile2
#print axioms EM.RB2_H2_c4.tile3
#print axioms EM.RB2_H2_c4.tile4
#print axioms EM.RB2_H2_c4.tile5
#print axioms EM.RB2_H2_c4.tile6
#print axioms EM.RB2_H2_c4.tile7
