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
namespace RB2_H2_c5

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

theorem pt0 : ((-7373277489/10000000000) ≤ Real.cos (4915/2048) ∧ Real.cos (4915/2048) ≤ (-460829843/625000000)) ∧ ((1688837971/2500000000) ≤ Real.sin (4915/2048) ∧ Real.sin (4915/2048) ≤ (1351070377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((792607563/5000000000) ≤ Real.cos (9977/2048) ∧ Real.cos (9977/2048) ≤ (1585215127/10000000000)) ∧ ((-9873555237/10000000000) ≤ Real.sin (9977/2048) ∧ Real.sin (9977/2048) ≤ (-2468388809/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((873044183/10000000000) ≤ Real.cos (4915/1024) ∧ Real.cos (4915/1024) ≤ (109130523/1250000000)) ∧ ((-1992363359/2000000000) ≤ Real.sin (4915/1024) ∧ Real.sin (4915/1024) ≤ (-4980908397/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2453640623/2500000000) ≤ Real.cos (6829/2048) ∧ Real.cos (6829/2048) ≤ (-9814562491/10000000000)) ∧ ((-1916862827/10000000000) ≤ Real.sin (6829/2048) ∧ Real.sin (6829/2048) ≤ (-958431413/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 12 16 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 11 16 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((550125969/1000000000) ≤ Real.cos (253/256) ∧ Real.cos (253/256) ≤ (5501259691/10000000000)) ∧ ((1670163367/2000000000) ≤ Real.sin (253/256) ∧ Real.sin (253/256) ≤ (2087704209/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 12 16 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 11 16 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3857150597/10000000000) ≤ Real.cos (1105/256) ∧ Real.cos (1105/256) ≤ (-964287649/2500000000)) ∧ ((-9226179561/10000000000) ≤ Real.sin (1105/256) ∧ Real.sin (1105/256) ≤ (-230654489/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 12 16 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 11 16 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((760747433/1250000000) ≤ Real.cos (1877/2048) ∧ Real.cos (1877/2048) ≤ (1217195893/2000000000)) ∧ ((7934787581/10000000000) ≤ Real.sin (1877/2048) ∧ Real.sin (1877/2048) ≤ (3967393791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 12 16 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 11 16 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-593687603/625000000) ≤ Real.cos (7085/2048) ∧ Real.cos (7085/2048) ≤ (-9499001647/10000000000)) ∧ ((-3125534787/10000000000) ≤ Real.sin (7085/2048) ∧ Real.sin (7085/2048) ≤ (-1562767393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 12 16 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 11 16 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4265728779/5000000000) ≤ Real.cos (367/64) ∧ Real.cos (367/64) ≤ (8531457559/10000000000)) ∧ ((-521672617/1000000000) ≤ Real.sin (367/64) ∧ Real.sin (367/64) ≤ (-5216726169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 12 16 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 11 16 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((76850233/1250000000) ≤ Real.cos (3091/2048) ∧ Real.cos (3091/2048) ≤ (122960373/2000000000)) ∧ ((62381769/62500000) ≤ Real.sin (3091/2048) ∧ Real.sin (3091/2048) ≤ (9981083041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 12 16 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 11 16 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-303046939/312500000) ≤ Real.cos (6939/2048) ∧ Real.cos (6939/2048) ≤ (-9697502047/10000000000)) ∧ ((-2440994477/10000000000) ≤ Real.sin (6939/2048) ∧ Real.sin (6939/2048) ≤ (-610248619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 12 (by norm_num) (3/4) 12 16 (2602157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3039367/16777216) :=
  rpow_hi 12 (by norm_num) (11/16) 11 16 (3039367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((3929357451/10000000000) ≤ Real.cos (5239/1024) ∧ Real.cos (5239/1024) ≤ (982339363/2500000000)) ∧ ((-9195659303/10000000000) ≤ Real.sin (5239/1024) ∧ Real.sin (5239/1024) ≤ (-4597829651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 13 (by norm_num) (3/4) 12 16 (2450541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2876631/16777216) :=
  rpow_hi 13 (by norm_num) (11/16) 11 16 (2876631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1815333579/2000000000) ≤ Real.cos (887/2048) ∧ Real.cos (887/2048) ≤ (1134583487/1250000000)) ∧ ((1049228881/2500000000) ≤ Real.sin (887/2048) ∧ Real.sin (887/2048) ≤ (167876621/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2318053/16777216) ≤ (((14:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 14 (by norm_num) (3/4) 12 16 (2318053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (683435/4194304) :=
  rpow_hi 14 (by norm_num) (11/16) 11 16 (683435/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-3448277143/10000000000) ≤ Real.cos (1969/1024) ∧ Real.cos (1969/1024) ≤ (-1724138571/5000000000)) ∧ ((1877331987/2000000000) ≤ Real.sin (1969/1024) ∧ Real.sin (1969/1024) ≤ (293333123/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2201157/16777216) ≤ (((15:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 15 (by norm_num) (3/4) 12 16 (2201157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2607099/16777216) :=
  rpow_hi 15 (by norm_num) (11/16) 11 16 (2607099/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-3793556573/5000000000) ≤ Real.cos (4981/2048) ∧ Real.cos (4981/2048) ≤ (-1517422629/2000000000)) ∧ ((6514270037/10000000000) ≤ Real.sin (4981/2048) ∧ Real.sin (4981/2048) ≤ (3257135019/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 21 32 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 20 32 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((2089122971/10000000000) ≤ Real.cos (5041/1024) ∧ Real.cos (5041/1024) ≤ (522280743/2500000000)) ∧ ((-9779343803/10000000000) ≤ Real.sin (5041/1024) ∧ Real.sin (5041/1024) ≤ (-4889671901/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 21 32 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 20 32 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((1517683607/10000000000) ≤ Real.cos (9963/2048) ∧ Real.cos (9963/2048) ≤ (189710451/1250000000)) ∧ ((-9884160889/10000000000) ≤ Real.sin (9963/2048) ∧ Real.sin (9963/2048) ≤ (-1235520111/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 21 32 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 20 32 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9642824849/10000000000) ≤ Real.cos (6983/2048) ∧ Real.cos (6983/2048) ≤ (-602676553/625000000)) ∧ ((-1324379943/5000000000) ≤ Real.sin (6983/2048) ∧ Real.sin (6983/2048) ≤ (-529751977/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 21 32 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 20 32 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((2392821923/5000000000) ≤ Real.cos (2195/2048) ∧ Real.cos (2195/2048) ≤ (4785643847/10000000000)) ∧ ((8780524641/10000000000) ≤ Real.sin (2195/2048) ∧ Real.sin (2195/2048) ≤ (4390262321/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 21 32 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 20 32 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-3004480931/10000000000) ≤ Real.cos (4513/1024) ∧ Real.cos (4513/1024) ≤ (-300448093/1000000000)) ∧ ((-9537981671/10000000000) ≤ Real.sin (4513/1024) ∧ Real.sin (4513/1024) ≤ (-953798167/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 21 32 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 20 32 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((2643738411/5000000000) ≤ Real.cos (519/512) ∧ Real.cos (519/512) ≤ (5287476823/10000000000)) ∧ ((339511623/400000000) ≤ Real.sin (519/512) ∧ Real.sin (519/512) ≤ (530486911/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 21 32 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 20 32 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-456458991/500000000) ≤ Real.cos (7295/2048) ∧ Real.cos (7295/2048) ≤ (-9129179819/10000000000)) ∧ ((-4081430611/10000000000) ≤ Real.sin (7295/2048) ∧ Real.sin (7295/2048) ≤ (-408143061/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 21 32 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 20 32 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((9043678869/10000000000) ≤ Real.cos (11965/2048) ∧ Real.cos (11965/2048) ≤ (904367887/1000000000)) ∧ ((-853507411/2000000000) ≤ Real.sin (11965/2048) ∧ Real.sin (11965/2048) ≤ (-2133768527/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 21 32 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 20 32 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-251381093/5000000000) ≤ Real.cos (415/256) ∧ Real.cos (415/256) ≤ (-100552437/2000000000)) ∧ ((1248419189/1250000000) ≤ Real.sin (415/256) ∧ Real.sin (415/256) ≤ (9987353513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 21 32 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 20 32 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-9350792993/10000000000) ≤ Real.cos (897/256) ∧ Real.cos (897/256) ≤ (-292212281/312500000)) ∧ ((-3544385761/10000000000) ≤ Real.sin (897/256) ∧ Real.sin (897/256) ≤ (-22152411/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (21/32) 21 32 (205299/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 20 32 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((4998718987/10000000000) ≤ Real.cos (10723/2048) ∧ Real.cos (10723/2048) ≤ (1249679747/2500000000)) ∧ ((-1732198701/2000000000) ≤ Real.sin (10723/2048) ∧ Real.sin (10723/2048) ≤ (-270656047/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (21/32) 21 32 (1558347/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 20 32 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((2122586951/2500000000) ≤ Real.cos (285/512) ∧ Real.cos (285/512) ≤ (1698069561/2000000000)) ∧ ((5283369583/10000000000) ≤ Real.sin (285/512) ∧ Real.sin (285/512) ≤ (330210599/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (21/32) 21 32 (1484373/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 20 32 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 22 32 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 21 32 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 22 32 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 21 32 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 22 32 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 21 32 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 22 32 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 21 32 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 22 32 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 21 32 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 22 32 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 21 32 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 22 32 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 21 32 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 22 32 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 21 32 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 22 32 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 21 32 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 22 32 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((11:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3477813/16777216) :=
  rpow_hi 11 (by norm_num) (21/32) 21 32 (3477813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 22 32 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((12:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3284789/16777216) :=
  rpow_hi 12 (by norm_num) (21/32) 21 32 (3284789/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((-3898064363/5000000000) ≤ Real.cos (631/256) ∧ Real.cos (631/256) ≤ (-311845149/400000000)) ∧ ((1252523483/2000000000) ≤ Real.sin (631/256) ∧ Real.sin (631/256) ≤ (782827177/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((161721289/625000000) ≤ Real.cos (10187/2048) ∧ Real.cos (10187/2048) ≤ (828013/3200000)) ∧ ((-9659432361/10000000000) ≤ Real.sin (10187/2048) ∧ Real.sin (10187/2048) ≤ (-241485809/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((2151156379/10000000000) ≤ Real.cos (10095/2048) ∧ Real.cos (10095/2048) ≤ (107557819/500000000)) ∧ ((-122073573/125000000) ≤ Real.sin (10095/2048) ∧ Real.sin (10095/2048) ≤ (-9765885839/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-9416589131/10000000000) ≤ Real.cos (7137/2048) ∧ Real.cos (7137/2048) ≤ (-941658913/1000000000)) ∧ ((-134627481/400000000) ≤ Real.sin (7137/2048) ∧ Real.sin (7137/2048) ≤ (-210355439/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((4036683797/10000000000) ≤ Real.cos (1183/1024) ∧ Real.cos (1183/1024) ≤ (2018341899/5000000000)) ∧ ((9149053717/10000000000) ≤ Real.sin (1183/1024) ∧ Real.sin (1183/1024) ≤ (4574526859/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-2127046347/10000000000) ≤ Real.cos (2303/512) ∧ Real.cos (2303/512) ≤ (-1063523173/5000000000)) ∧ ((-9771165429/10000000000) ≤ Real.sin (2303/512) ∧ Real.sin (2303/512) ≤ (-2442791357/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((443909113/1000000000) ≤ Real.cos (2275/2048) ∧ Real.cos (2275/2048) ≤ (4439091131/10000000000)) ∧ ((8960718159/10000000000) ≤ Real.sin (2275/2048) ∧ Real.sin (2275/2048) ≤ (112008977/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-8661015771/10000000000) ≤ Real.cos (3753/1024) ∧ Real.cos (3753/1024) ≤ (-866101577/1000000000)) ∧ ((-624835051/1250000000) ≤ Real.sin (3753/1024) ∧ Real.sin (3753/1024) ≤ (-4998680407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((9449095119/10000000000) ≤ Real.cos (12185/2048) ∧ Real.cos (12185/2048) ≤ (118113689/125000000)) ∧ ((-3273316579/10000000000) ≤ Real.sin (12185/2048) ∧ Real.sin (12185/2048) ≤ (-1636658289/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-1618865391/10000000000) ≤ Real.cos (1775/1024) ∧ Real.cos (1775/1024) ≤ (-161886539/1000000000)) ∧ ((9868093779/10000000000) ≤ Real.sin (1775/1024) ∧ Real.sin (1775/1024) ≤ (493404689/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-4438376483/5000000000) ≤ Real.cos (3707/1024) ∧ Real.cos (3707/1024) ≤ (-1775350593/2000000000)) ∧ ((-184187977/400000000) ≤ Real.sin (3707/1024) ∧ Real.sin (3707/1024) ≤ (-143896857/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((6000535523/10000000000) ≤ Real.cos (10969/2048) ∧ Real.cos (10969/2048) ≤ (1500133881/2500000000)) ∧ ((-799959833/1000000000) ≤ Real.sin (10969/2048) ∧ Real.sin (10969/2048) ≤ (-7999598329/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-1985930283/2500000000) ≤ Real.cos (5097/2048) ∧ Real.cos (5097/2048) ≤ (-7943721131/10000000000)) ∧ ((607431433/1000000000) ≤ Real.sin (5097/2048) ∧ Real.sin (5097/2048) ≤ (6074314331/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((295812843/1000000000) ≤ Real.cos (5133/1024) ∧ Real.cos (5133/1024) ≤ (2958128431/10000000000)) ∧ ((-955245917/1000000000) ≤ Real.sin (5133/1024) ∧ Real.sin (5133/1024) ≤ (-9552459169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((2620541083/10000000000) ≤ Real.cos (5097/1024) ∧ Real.cos (5097/1024) ≤ (655135271/2500000000)) ∧ ((-4825265911/5000000000) ≤ Real.sin (5097/1024) ∧ Real.sin (5097/1024) ≤ (-9650531821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp122 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((-9210955503/10000000000) ≤ Real.cos (7253/2048) ∧ Real.cos (7253/2048) ≤ (-4605477751/5000000000)) ∧ ((-3893365991/10000000000) ≤ Real.sin (7253/2048) ∧ Real.sin (7253/2048) ≤ (-389336599/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((3452776451/10000000000) ≤ Real.cos (2495/2048) ∧ Real.cos (2495/2048) ≤ (863194113/2500000000)) ∧ ((1173125731/1250000000) ≤ Real.sin (2495/2048) ∧ Real.sin (2495/2048) ≤ (9385005849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((-727323887/5000000000) ≤ Real.cos (1169/256) ∧ Real.cos (1169/256) ≤ (-1454647773/10000000000)) ∧ ((-989363431/1000000000) ≤ Real.sin (1169/256) ∧ Real.sin (1169/256) ≤ (-9893634309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((471999461/1250000000) ≤ Real.cos (303/256) ∧ Real.cos (303/256) ≤ (3775995689/10000000000)) ∧ ((9259689873/10000000000) ≤ Real.sin (303/256) ∧ Real.sin (303/256) ≤ (4629844937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((-8252754391/10000000000) ≤ Real.cos (7663/2048) ∧ Real.cos (7663/2048) ≤ (-825275439/1000000000)) ∧ ((-5647304223/10000000000) ≤ Real.sin (7663/2048) ∧ Real.sin (7663/2048) ≤ (-2823652111/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((9681879069/10000000000) ≤ Real.cos (6175/1024) ∧ Real.cos (6175/1024) ≤ (968187907/1000000000)) ∧ ((-625560633/2500000000) ≤ Real.sin (6175/1024) ∧ Real.sin (6175/1024) ≤ (-2502242531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt142 : ((-2440951279/10000000000) ≤ Real.cos (1861/1024) ∧ Real.cos (1861/1024) ≤ (-1220475639/5000000000)) ∧ ((9697512921/10000000000) ≤ Real.sin (1861/1024) ∧ Real.sin (1861/1024) ≤ (4848756461/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp143 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt145 : ((-4221768439/5000000000) ≤ Real.cos (949/256) ∧ Real.cos (949/256) ≤ (-8443536877/10000000000)) ∧ ((-5357861981/10000000000) ≤ Real.sin (949/256) ∧ Real.sin (949/256) ≤ (-267893099/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt148 : ((3347040677/5000000000) ≤ Real.cos (11153/2048) ∧ Real.cos (11153/2048) ≤ (1338816271/2000000000)) ∧ ((-3714474217/5000000000) ≤ Real.sin (11153/2048) ∧ Real.sin (11153/2048) ≤ (-7428948433/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 17 32 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 16 32 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((7165360381/10000000000) ≤ Real.cos (1581/2048) ∧ Real.cos (1581/2048) ≤ (3582680191/5000000000)) ∧ ((3487750371/5000000000) ≤ Real.sin (1581/2048) ∧ Real.sin (1581/2048) ≤ (6975500743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 17 32 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 16 32 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt154 : ((-3219984963/5000000000) ≤ Real.cos (2325/1024) ∧ Real.cos (2325/1024) ≤ (-257598797/400000000)) ∧ ((3825140107/5000000000) ≤ Real.sin (2325/1024) ∧ Real.sin (2325/1024) ≤ (1530056043/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp155 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 17 32 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 16 32 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1015959/47104) ≤ t) (h4 : t ≤ (509079/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1015959/47104) ≤ t ∧ t ≤ (509079/23552) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (352104558206777652213/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (176433336766364405943/11776000000000000000) := imul_nn (352104558206777652213/23552000000000000000) (176433336766364405943/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2499511/1048576) (2533449/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4915/2048) (16969/1048576) (by norm_num) hx2
  have hc2r : (-748259867/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7262990827/10000000000) := cos_encl2 _ (4915/2048) (isub (-748259867/1000000000) (-7262990827/10000000000) (imul_py (-7373277489/10000000000) (-921539001/1250000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-109321181/10000000000) (109321181/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1658786577/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3437336447/5000000000) := sin_encl2 _ (4915/2048) (iadd (1658786577/2500000000) (3437336447/5000000000) (imul_nn (6754467317/10000000000) (1351070377/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-119321009/10000000000) (119321009/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-748259867/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7262990827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1658786577/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3437336447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4646162977/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-215929959/500000000) := imul_px (-4646162977/10000000000) (-215929959/500000000) hp2 hc2 (by norm_num)
  have hi2 : (1972640341/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (853736839/2000000000) := imul_nn (1972640341/5000000000) (853736839/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (5353837023/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (284070041/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1972640341/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (853736839/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (558072521091008746851/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (559280445303325341921/23552000000000000000) := imul_nn (558072521091008746851/23552000000000000000) (559280445303325341921/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5081165/1048576) (5135283/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (9977/2048) (27059/1048576) (by norm_num) hx3
  have hc3r : (1329895543/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (920003447/5000000000) := cos_encl2 _ (9977/2048) (isub (1329895543/10000000000) (920003447/5000000000) (imul_nn (158468731/1000000000) (1585215127/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-254791767/10000000000) (254791767/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-38728369/39062500) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9829360497/10000000000) := sin_encl2 _ (9977/2048) (iadd (-38728369/39062500) (-9829360497/10000000000) (imul_py (-9873555237/10000000000) (-2467566931/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-40907227/10000000000) (40907227/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1329895543/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (920003447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-38728369/39062500) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9829360497/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (58341347/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (864567167/10000000000) := imul_nn (58341347/1000000000) (864567167/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4658525331/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-215602697/500000000) := imul_px (-4658525331/10000000000) (-215602697/500000000) hp3 hs3 (by norm_num)
  have hS3 : (5937250493/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6545967987/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-713244649/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-8673949/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (704209116414027725361/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35286667353250278081/1177600000000000000) := imul_nn (704209116414027725361/23552000000000000000) (35286667353250278081/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2499511/524288) (2533449/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (4915/1024) (16969/524288) (by norm_num) hx4
  have hc4r : (275082373/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (149433293/1250000000) := cos_encl2 _ (4915/1024) (isub (275082373/5000000000) (149433293/1250000000) (imul_nn (436293453/5000000000) (109130523/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-4030277/125000000) (4030277/125000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-312189799/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1985668459/2000000000) := sin_encl2 _ (4915/1024) (iadd (-312189799/312500000) (-1985668459/2000000000) (imul_py (-1992363359/2000000000) (-2489149767/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-28256773/10000000000) (28256773/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (275082373/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (149433293/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-312189799/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1985668459/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (97256263/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (57614437/1250000000) := imul_nn (97256263/5000000000) (57614437/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-962925417/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3510197541/10000000000) := imul_px (-962925417/2500000000) (-3510197541/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (6131763019/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7006883483/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4564946317/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1776783643/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1635122932077687912153/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (81933104302449227421/2355200000000000000) := imul_nn (1635122932077687912153/47104000000000000000) (81933104302449227421/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (54013/16384) (55251/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (6829/2048) (619/16384) (by norm_num) hx5
  have hc5r : (-988698303/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1216892171/1250000000) := cos_encl2 _ (6829/2048) (isub (-988698303/1000000000) (-1216892171/1250000000) (imul_py (-2453640623/2500000000) (-4903778953/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-36210269/5000000000) (36210269/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1143832237/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544693127/10000000000) := sin_encl2 _ (6829/2048) (iadd (-1143832237/5000000000) (-1544693127/10000000000) (imul_py (-1916862827/10000000000) (-957747387/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-370801647/10000000000) (370801647/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-988698303/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1216892171/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1143832237/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1544693127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-326980719/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2911483477/10000000000) := imul_px (-326980719/1000000000) (-2911483477/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-756572731/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-461970729/10000000000) := imul_px (-756572731/10000000000) (-461970729/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2861955829/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2047700003/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-665189881/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-803107603/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1820354158596516624039/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (182429423767120418331/4710400000000000000) := imul_nn (1820354158596516624039/47104000000000000000) (182429423767120418331/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (496139/524288) (540149/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (253/256) (22005/524288) (by norm_num) hx6
  have hc6r : (5145920369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5851753551/10000000000) := cos_encl2 _ (253/256) (isub (5145920369/10000000000) (5851753551/10000000000) (imul_nn (5496414229/10000000000) (5501259691/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-17524693/500000000) (17524693/500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8112567001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (536356959/625000000) := sin_encl2 _ (253/256) (iadd (8112567001/10000000000) (536356959/625000000) (imul_nn (8343461509/10000000000) (2087704209/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57723627/2500000000) (57723627/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5145920369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5851753551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8112567001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (536356959/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (671149641/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1707289989/10000000000) := imul_nn (671149641/5000000000) (1707289989/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1058070479/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (10015097/40000000) := imul_nn (1058070479/5000000000) (10015097/40000000) hp6 hs6 (by norm_num)
  have hS6 : (4204255111/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1160537999/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-320537809/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-302352753/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1976964929123137834461/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (247655498192845819029/5888000000000000000) := imul_nn (1976964929123137834461/47104000000000000000) (247655498192845819029/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4478321/1048576) (4573839/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1105/256) (47759/1048576) (by norm_num) hx7
  have hc7r : (-4277371077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107279041/312500000) := cos_encl2 _ (1105/256) (isub (-4277371077/10000000000) (-107279041/312500000) (imul_py (-3857150597/10000000000) (-120410931/312500000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-1313189/31250000) (1313189/31250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9401859393/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1808185987/2000000000) := sin_encl2 _ (1105/256) (iadd (-9401859393/10000000000) (-1808185987/2000000000) (imul_py (-9226179561/10000000000) (-9216609767/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-21959979/1250000000) (21959979/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4277371077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-107279041/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9401859393/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1808185987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-561231817/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-797702687/10000000000) := imul_px (-561231817/5000000000) (-797702687/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2467226963/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2100822199/10000000000) := imul_px (-2467226963/10000000000) (-2100822199/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3081791477/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1251246827/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5672605053/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-903146491/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2112627349242554581059/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1058600020597282820433/23552000000000000000) := imul_nn (2112627349242554581059/47104000000000000000) (1058600020597282820433/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (910105/1048576) (1011943/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1877/2048) (50919/1048576) (by norm_num) hx8
  have hc8r : (1423372353/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6471293881/10000000000) := cos_encl2 _ (1877/2048) (isub (1423372353/2500000000) (6471293881/10000000000) (imul_nn (1519700957/2500000000) (1217195893/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-24082151/625000000) (24082151/625000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (953737011/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8230323613/10000000000) := sin_encl2 _ (1877/2048) (iadd (953737011/1250000000) (8230323613/10000000000) (imul_nn (7925432119/10000000000) (3967393791/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-295536031/10000000000) (295536031/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1423372353/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6471293881/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (953737011/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8230323613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1196907963/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (387308529/2500000000) := imul_nn (1196907963/10000000000) (387308529/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1603987067/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1970347563/10000000000) := imul_nn (1603987067/10000000000) (1970347563/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (53483743/125000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (409638839/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2034308993/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1642238401/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (558072521091244449339/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1118560890606199130769/23552000000000000000) := imul_nn (558072521091244449339/11776000000000000000) (1118560890606199130769/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3573535/1048576) (3681505/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7085/2048) (53985/1048576) (by norm_num) hx9
  have hc9r : (-9659917019/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1865099437/2000000000) := cos_encl2 _ (7085/2048) (isub (-9659917019/10000000000) (-1865099437/2000000000) (imul_py (-593687603/625000000) (-2371603139/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-160915371/10000000000) (160915371/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1807291207/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1316172433/5000000000) := sin_encl2 _ (7085/2048) (iadd (-1807291207/5000000000) (-1316172433/5000000000) (imul_py (-3125534787/10000000000) (-3121392493/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-489047627/10000000000) (489047627/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9659917019/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1865099437/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1807291207/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1316172433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2132710867/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-358938251/2000000000) := imul_px (-2132710867/10000000000) (-358938251/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-399012703/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-253297289/5000000000) := imul_px (-399012703/5000000000) (-253297289/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2145988573/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4759530169/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-76041303/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2148832979/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (233933204849218704249/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25482559055581957437/512000000000000000) := imul_nn (233933204849218704249/4710400000000000000) (25482559055581957437/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2978173/524288) (3034755/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (367/64) (28291/524288) (by norm_num) hx10
  have hc10r : (4118769013/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4406478139/5000000000) := cos_encl2 _ (367/64) (isub (4118769013/5000000000) (4406478139/5000000000) (imul_nn (1703807349/2000000000) (8531457559/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-281498719/10000000000) (281498719/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5677090447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4748766943/10000000000) := sin_encl2 _ (367/64) (iadd (-5677090447/10000000000) (-4748766943/10000000000) (imul_py (-521672617/1000000000) (-260456561/500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-460364277/10000000000) (460364277/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4118769013/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4406478139/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5677090447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4748766943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (732431531/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (36195281/200000000) := imul_nn (732431531/5000000000) (36195281/200000000) hp10 hc10 (by norm_num)
  have hi10 : (-72862853/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-844462661/10000000000) := imul_px (-72862853/625000000) (-844462661/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (722170327/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6569294219/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-75405613/125000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-74832391/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1218081641728004124603/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1220718127581376008777/23552000000000000000) := imul_nn (1218081641728004124603/23552000000000000000) (1220718127581376008777/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1523857/1048576) (1641327/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3091/2048) (58735/1048576) (by norm_num) hx11
  have hc11r : (438051/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (58694143/500000000) := cos_encl2 _ (3091/2048) (isub (438051/80000000) (58694143/500000000) (imul_nn (61383737/1000000000) (122960373/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-111816199/2000000000) (111816199/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9930987291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10015520591/10000000000) := sin_encl2 _ (3091/2048) (iadd (9930987291/10000000000) (10015520591/10000000000) (imul_nn (9965424841/10000000000) (9981083041/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-688751/200000000) (688751/200000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (438051/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (58694143/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9930987291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10015520591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (9065459/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (9030829/400000000) := imul_nn (9065459/10000000000) (9030829/400000000) hp11 hc11 (by norm_num)
  have hi11 : (822086571/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (963133299/5000000000) := imul_nn (822086571/5000000000) (963133299/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1809958547/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (424691559/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2194137949/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-533514521/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (2524563275011014738417/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1265013792367879859547/23552000000000000000) := imul_nn (2524563275011014738417/47104000000000000000) (1265013792367879859547/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3491789/1048576) (3613747/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6939/2048) (60979/1048576) (by norm_num) hx12
  have hc12r : (-98394559/100000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9539150203/10000000000) := cos_encl2 _ (6939/2048) (isub (-98394559/100000000) (-9539150203/10000000000) (imul_py (-303046939/312500000) (-1936220811/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-35488463/2500000000) (35488463/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-3004944041/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29264333/156250000) := sin_encl2 _ (6939/2048) (iadd (-3004944041/10000000000) (-29264333/156250000) (imul_py (-2440994477/10000000000) (-609216719/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-140987391/2500000000) (140987391/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-98394559/100000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9539150203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-3004944041/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-29264333/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-222814959/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-92470521/625000000) := imul_px (-222814959/1250000000) (-92470521/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-136094209/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-7262267/250000000) := imul_px (-136094209/2500000000) (-7262267/250000000) hp12 hs12 (by norm_num)
  have hS12 : (918698711/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (166110519/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2466326367/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-678759861/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (2605883384256312699441/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (130576185394761640197/2355200000000000000) := imul_nn (2605883384256312699441/47104000000000000000) (130576185394761640197/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2650925/524288) (2713811/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (5239/1024) (31443/524288) (by norm_num) hx13
  have hc13r : (337080193/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4480846549/10000000000) := cos_encl2 _ (5239/1024) (isub (337080193/1000000000) (4480846549/10000000000) (imul_nn (3922291027/10000000000) (982339363/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-551489097/10000000000) (551489097/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9431313727/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1788693543/2000000000) := sin_encl2 _ (5239/1024) (iadd (-9431313727/10000000000) (-1788693543/2000000000) (imul_py (-9195659303/10000000000) (-9179122139/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-29456803/1250000000) (29456803/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (337080193/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (4480846549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9431313727/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1788693543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (492351551/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (768288499/10000000000) := imul_nn (492351551/10000000000) (768288499/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-808549209/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1306315321/10000000000) := imul_px (-808549209/5000000000) (-1306315321/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (2329748973/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (6083825107/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-409359447/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-2663835043/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2318053/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (33514675569220436661/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (167936083287957630501/2944000000000000000) := imul_nn (33514675569220436661/588800000000000000) (167936083287957630501/2944000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (389399/1048576) (518889/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (887/2048) (64745/1048576) (by norm_num) hx14
  have hc14r : (4400112067/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9335809147/10000000000) := cos_encl2 _ (887/2048) (isub (4400112067/5000000000) (9335809147/10000000000) (imul_nn (1811873077/2000000000) (1134583487/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-259141251/10000000000) (259141251/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1133897/3125000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4757360227/10000000000) := sin_encl2 _ (887/2048) (iadd (1133897/3125000) (4757360227/10000000000) (imul_nn (2094457551/5000000000) (167876621/400000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-280222351/5000000000) (280222351/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4400112067/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9335809147/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1133897/3125000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (4757360227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1215898153/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1521210367/10000000000) := imul_nn (1215898153/10000000000) (1521210367/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (250666937/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (77518141/1000000000) := imul_nn (250666937/5000000000) (77518141/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (1772823563/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3802517737/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3024208639/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1888653633/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2201157/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2607099/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (2751267974260646183889/47104000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (5385201126278777661/92000000000000000) := imul_nn (2751267974260646183889/47104000000000000000) (5385201126278777661/92000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (974947/524288) (1041309/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (1969/1024) (33181/524288) (by norm_num) hx15
  have hc15r : (-404233759/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1423655469/5000000000) := cos_encl2 _ (1969/1024) (isub (-404233759/1000000000) (-1423655469/5000000000) (imul_py (-3448277143/10000000000) (-688274277/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-594060447/10000000000) (594060447/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4574813957/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4802446793/5000000000) := sin_encl2 _ (1969/1024) (iadd (4574813957/5000000000) (4802446793/5000000000) (imul_nn (2341965391/2500000000) (293333123/312500000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-4364673/200000000) (4364673/200000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-404233759/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1423655469/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4574813957/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4802446793/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-314079949/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-373564863/10000000000) := imul_px (-314079949/5000000000) (-373564863/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (1200423689/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (746277227/5000000000) := imul_nn (1200423689/10000000000) (746277227/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (729371807/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (7231470611/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-4847993589/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-396099179/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-1129917283/5000000000) (-729371807/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-104789900149/10000000000) (-8543234667/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-942239847/1000000000) (-1120694589/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-23294426637/2000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-14876079419/10000000000) := iadd (-23294426637/2000000000) (-14876079419/10000000000) (iadd (-21409946943/2000000000) (-4636303237/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1966424963/312500000) (31261802201/2000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (49512397/5000000000) (1514997997/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (3601271067/2000000000) (2238831681/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (39022284009/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (34550907719/2500000000) := isub (39022284009/10000000000) (34550907719/2500000000) (isub (61410600819/10000000000) (156209986211/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (18678243/2000000000) (196299969/10000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (1294562299/500000000) (32261724223/10000000000) hT hi15 (by norm_num)
  have hY := iadd (5196927439/2000000000) (126789157/39062500) u1 u2 (by norm_num)
  have v1 := imul_px (-13577743407/10000000000) (-4028602503/5000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-466423267/10000000000) (-150052961/5000000000) hM hi15 (by norm_num)
  have hYI := isub (-2655527497/2000000000) (-7590781739/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-14607725797/31250000) (-930737496923/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (80881586489/10000000000) (108075534987/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (173845412763/10000000000) (293631601493/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (4854608621/5000000000) (504089441/312500000) hwi hi15 (by norm_num)
  have hZ := iadd (36710926001/2000000000) (61952492721/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-848608963/1250000000) (-3021451877/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-174422609609/2500000000) (-558639669773/10000000000) hw hi15 (by norm_num)
  have hZI := isub (551850798069/10000000000) (694668986559/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-131681397337/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-326843693/125000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9176702529/2000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (148701721767/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (326843693/125000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (326843693/125000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (9176702529/2000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (11/16) (3/4) (509079/23552) (2607099/16777216) (326843693/125000000) (9176702529/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (509079/23552) ≤ t) (h4 : t ≤ (1020357/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (509079/23552) ≤ t ∧ t ≤ (1020357/47104) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (176433336765901144053/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (353628788857755448869/23552000000000000000) := imul_nn (176433336765901144053/11776000000000000000) (353628788857755448869/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2533167/1048576) (2567377/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4981/2048) (17105/1048576) (by norm_num) hx2
  have hc2r : (-7693377823/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7479838999/10000000000) := cos_encl2 _ (4981/2048) (isub (-7693377823/10000000000) (-7479838999/10000000000) (imul_py (-3793556573/5000000000) (-1896525919/2500000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-106264677/10000000000) (106264677/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3194818887/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3319017787/5000000000) := sin_encl2 _ (4981/2048) (iadd (3194818887/5000000000) (3319017787/5000000000) (imul_nn (651340331/1000000000) (3257135019/5000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-3867673/312500000) (3867673/312500000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7693377823/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7479838999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3194818887/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3319017787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4988539407/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4746147523/10000000000) := imul_px (-4988539407/10000000000) (-4746147523/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (316749/781250) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2152117237/5000000000) := imul_nn (316749/781250) (2152117237/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (5011460593/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5253852477/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (316749/781250) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2152117237/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (279640222651199154531/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1120976739029433812643/47104000000000000000) := imul_nn (279640222651199154531/11776000000000000000) (1120976739029433812643/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5134943/1048576) (5189025/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5041/1024) (27041/1048576) (by norm_num) hx3
  have hc3r : (229529447/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (468263139/2000000000) := cos_encl2 _ (5041/1024) (isub (229529447/1250000000) (468263139/2000000000) (imul_nn (2088428299/10000000000) (522280743/2500000000) pt45.1 hd3.1 (by norm_num)) (imul_nx (-252192723/10000000000) (252192723/10000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2458304687/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944443409/2000000000) := sin_encl2 _ (5041/1024) (iadd (-2458304687/2500000000) (-1944443409/2000000000) (imul_py (-9779343803/10000000000) (-977609199/1000000000) pt45.2 hd3.1 (by norm_num)) (imul_px (-10774989/2000000000) (10774989/2000000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (229529447/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (468263139/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2458304687/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1944443409/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (892930043/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (294577319/2500000000) := imul_nn (892930043/10000000000) (294577319/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-4948744367/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4727748333/10000000000) := imul_px (-4948744367/10000000000) (-4727748333/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1476097659/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6432161753/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-894357167/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-423513859/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (352866673532039009841/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70725757771505785923/2355200000000000000) := imul_nn (352866673532039009841/11776000000000000000) (70725757771505785923/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5066883/1048576) (5135229/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9963/2048) (34173/1048576) (by norm_num) hx4
  have hc4r : (1194753701/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (919903773/5000000000) := cos_encl2 _ (9963/2048) (isub (1194753701/10000000000) (919903773/5000000000) (imul_nn (1516877639/10000000000) (189710451/1250000000) pt48.1 hd4.1 (by norm_num)) (imul_nx (-161061969/5000000000) (161061969/5000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1986724413/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2457362679/2500000000) := sin_encl2 _ (9963/2048) (iadd (-1986724413/2000000000) (-2457362679/2500000000) (imul_py (-9884160889/10000000000) (-2469727973/2500000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-6182647/1250000000) (6182647/1250000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1194753701/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (919903773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1986724413/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2457362679/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (19241387/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (773544071/10000000000) := imul_nn (19241387/400000000) (773544071/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-835315027/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-98938941/250000000) := imul_px (-835315027/2000000000) (-98938941/250000000) hp4 hs4 (by norm_num)
  have hS4 : (6385425311/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (225178307/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2535466151/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4381071499/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (819331043023564223193/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (164220124001842909143/4710400000000000000) := imul_nn (819331043023564223193/23552000000000000000) (164220124001842909143/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (27623/8192) (28241/8192) hx5r (by norm_num)
  have hd5 := dtrig _ (6983/2048) (309/8192) (by norm_num) hx5
  have hc5r : (-2435683837/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-190721091/200000000) := cos_encl2 _ (6983/2048) (isub (-2435683837/2500000000) (-190721091/200000000) (imul_py (-9642824849/10000000000) (-9635965049/10000000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-99910499/10000000000) (99910499/10000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3012484603/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2283150869/10000000000) := sin_encl2 _ (6983/2048) (iadd (-3012484603/10000000000) (-2283150869/10000000000) (imul_py (-1324379943/5000000000) (-1323437793/5000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-363724717/10000000000) (363724717/10000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2435683837/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-190721091/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3012484603/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2283150869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3563074011/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-51819053/156250000) := imul_px (-3563074011/10000000000) (-51819053/156250000) hp5 hc5 (by norm_num)
  have hi5 : (-1101713761/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-198506777/2500000000) := imul_px (-1101713761/10000000000) (-198506777/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (28223513/100000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (121540201/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6172646063/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5175098607/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (912147118834673531559/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (365646863348807726673/9420800000000000000) := imul_nn (912147118834673531559/23552000000000000000) (365646863348807726673/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (539985/524288) (583855/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2195/2048) (21935/524288) (by norm_num) hx6
  have hc6r : (220704929/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1030600147/2000000000) := cos_encl2 _ (2195/2048) (isub (220704929/500000000) (1030600147/2000000000) (imul_nn (1195363867/2500000000) (4785643847/10000000000) pt54.1 hd6.1 (by norm_num)) (imul_px (-45919611/1250000000) (45919611/1250000000) pt54.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8572619663/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8980744937/10000000000) := sin_encl2 _ (2195/2048) (iadd (8572619663/10000000000) (8980744937/10000000000) (imul_nn (4386419979/5000000000) (4390262321/5000000000) pt54.2 hd6.1 (by norm_num)) (imul_px (-40044059/2000000000) (40044059/2000000000) pt54.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (220704929/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1030600147/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8572619663/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8980744937/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1362009319/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (84078677/500000000) := imul_nn (1362009319/10000000000) (84078677/500000000) hp6 hc6 (by norm_num)
  have hi6 : (661289483/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2930677451/10000000000) := imul_nn (661289483/2500000000) (2930677451/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4184360619/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1392714993/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3527488131/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-561105289/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (990621992770454206941/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (496380760490135286207/11776000000000000000) := imul_nn (990621992770454206941/23552000000000000000) (496380760490135286207/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2286765/524288) (2334547/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4513/1024) (23891/524288) (by norm_num) hx7
  have hc7r : (-3439112127/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1283365177/5000000000) := cos_encl2 _ (4513/1024) (isub (-3439112127/10000000000) (-1283365177/5000000000) (imul_py (-3004480931/10000000000) (-60027231/200000000) pt57.1 hd7.1 (by norm_num)) (imul_nx (-108657799/2500000000) (108657799/2500000000) pt57.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9674891259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9391169343/10000000000) := sin_encl2 _ (4513/1024) (iadd (-9674891259/10000000000) (-9391169343/10000000000) (imul_py (-9537981671/10000000000) (-9528078931/10000000000) pt57.2 hd7.1 (by norm_num)) (imul_nx (-34227397/2500000000) (34227397/2500000000) pt57.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3439112127/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1283365177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9674891259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9391169343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1019202001/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-178947009/2500000000) := imul_px (-1019202001/10000000000) (-178947009/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (-716803361/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2618929821/10000000000) := imul_px (-716803361/2500000000) (-2618929821/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1582579309/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (75860499/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-255788063/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4863350977/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (1058600020596353242179/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2121772733144721559539/47104000000000000000) := imul_nn (1058600020596353242179/23552000000000000000) (2121772733144721559539/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1011927/1048576) (1113897/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (519/512) (50985/1048576) (by norm_num) hx8
  have hc8r : (4868523921/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2850089693/5000000000) := cos_encl2 _ (519/512) (isub (4868523921/10000000000) (2850089693/5000000000) (imul_nn (1320306621/2500000000) (5287476823/10000000000) pt60.1 hd8.1 (by norm_num)) (imul_px (-412702563/10000000000) (412702563/10000000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (8220663703/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2186221003/2500000000) := sin_encl2 _ (519/512) (iadd (8220663703/10000000000) (2186221003/2500000000) (imul_nn (8477757139/10000000000) (530486911/625000000) pt60.2 hd8.1 (by norm_num)) (imul_px (-64273359/2500000000) (64273359/2500000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (4868523921/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2850089693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (8220663703/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2186221003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1243782011/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1554023123/10000000000) := imul_nn (1243782011/10000000000) (1554023123/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2100167073/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2384091981/10000000000) := imul_nn (2100167073/10000000000) (2384091981/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4408940629/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6409095059/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2147267251/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-619814749/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (279640222651317260859/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2241953478057962568627/47104000000000000000) := imul_nn (279640222651317260859/5888000000000000000) (2241953478057962568627/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3681017/1048576) (3789063/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7295/2048) (54023/1048576) (by norm_num) hx9
  have hc9r : (-291858017/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8906787093/10000000000) := cos_encl2 _ (7295/2048) (isub (-291858017/312500000) (-8906787093/10000000000) (imul_py (-456458991/500000000) (-9117063817/10000000000) pt63.1 hd9.1 (by norm_num)) (imul_nx (-52569181/2500000000) (52569181/2500000000) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4551769129/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3605675327/10000000000) := sin_encl2 _ (7295/2048) (iadd (-4551769129/10000000000) (-3605675327/10000000000) (imul_py (-4081430611/10000000000) (-815202769/2000000000) pt63.2 hd9.1 (by norm_num)) (imul_nx (-235169259/5000000000) (235169259/5000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-291858017/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8906787093/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4551769129/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3605675327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1182742857/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-16454671/78125000) := imul_px (-1182742857/5000000000) (-16454671/78125000) hp9 hc9 (by norm_num)
  have hi9 : (-230573263/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-85263807/1000000000) := imul_px (-230573263/2000000000) (-85263807/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (408690983/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4302897171/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5447400817/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1665948533/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10r : (117219771655583944569/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51075191689848607671/1024000000000000000) := imul_nn (117219771655583944569/2355200000000000000) (51075191689848607671/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3034747/524288) (3091333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11965/2048) (28293/524288) (by norm_num) hx10
  have hc10r : (4400107233/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (579623429/625000000) := cos_encl2 _ (11965/2048) (isub (4400107233/5000000000) (579623429/625000000) (imul_nn (451525523/500000000) (904367887/1000000000) pt66.1 hd10.1 (by norm_num)) (imul_nx (-115147997/5000000000) (115147997/5000000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-4755575703/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-471660561/1250000000) := sin_encl2 _ (11965/2048) (iadd (-4755575703/10000000000) (-471660561/1250000000) (imul_py (-853507411/2000000000) (-33291587/78125000) pt66.2 hd10.1 (by norm_num)) (imul_px (-61004831/1250000000) (61004831/1250000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4400107233/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (579623429/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-4755575703/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-471660561/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1941972041/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1099603591/5000000000) := imul_nn (1941972041/10000000000) (1099603591/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1127725317/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-832663/10000000) := imul_px (-1127725317/10000000000) (-832663/10000000) hp10 hs10 (by norm_num)
  have hS10 : (996356739/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6502104353/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3287563067/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2082280033/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp70 rp71 h1 h2
  have hx11r : (610359063790222451643/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2446709226867637596891/47104000000000000000) := imul_nn (610359063790222451643/11776000000000000000) (2446709226867637596891/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (410243/262144) (439677/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (415/256) (14717/262144) (by norm_num) hx11
  have hc11r : (-531730599/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (58729131/10000000000) := cos_encl2 _ (415/256) (isub (-531730599/5000000000) (58729131/10000000000) (imul_py (-251381093/5000000000) (-501969881/10000000000) pt69.1 hd11.1 (by norm_num)) (imul_px (-140174753/2500000000) (140174753/2500000000) pt69.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2485847229/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2003115807/2000000000) := sin_encl2 _ (415/256) (iadd (2485847229/2500000000) (2003115807/2000000000) (imul_nn (4985807219/5000000000) (9987353513/10000000000) pt69.2 hd11.1 (by norm_num)) (imul_nx (-14112761/5000000000) (14112761/5000000000) pt69.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-531730599/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (58729131/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2485847229/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2003115807/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-118801387/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (13121499/10000000000) := imul_px (-118801387/5000000000) (13121499/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1030599997/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (447544181/2000000000) := imul_nn (1030599997/5000000000) (447544181/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1873912091/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1628806463/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-225696307/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1926839161/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp73 rp74 h1 h2
  have hx12r : (1265013792366948244977/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2535491894458645494801/47104000000000000000) := imul_nn (1265013792366948244977/23552000000000000000) (2535491894458645494801/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3613137/1048576) (3735087/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (897/256) (60975/1048576) (by norm_num) hx12
  have hc12r : (-4778450029/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9128876277/10000000000) := cos_encl2 _ (897/256) (isub (-4778450029/5000000000) (-9128876277/10000000000) (imul_py (-9350792993/10000000000) (-4667491671/5000000000) pt72.1 hd12.1 (by norm_num)) (imul_nx (-41221413/2000000000) (41221413/2000000000) pt72.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4088137099/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2994641829/10000000000) := sin_encl2 _ (897/256) (iadd (-4088137099/10000000000) (-2994641829/10000000000) (imul_py (-3544385761/10000000000) (-3538393167/10000000000) pt72.2 hd12.1 (by norm_num)) (imul_nx (-271875669/5000000000) (271875669/5000000000) pt72.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4778450029/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9128876277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4088137099/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2994641829/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2022223017/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1787327929/10000000000) := imul_px (-2022223017/10000000000) (-1787327929/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-865042523/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-293158041/5000000000) := imul_px (-865042523/10000000000) (-293158041/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (345120233/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4727897923/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5378968663/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2513155243/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp76 rp77 h1 h2
  have hx13r : (1305761853946684278321/23552000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (261716403153229268751/4710400000000000000) := imul_nn (1305761853946684278321/23552000000000000000) (261716403153229268751/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1356793/262144) (1388295/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (10723/2048) (15751/262144) (by norm_num) hx13
  have hc13r : (279331083/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (689889669/1250000000) := cos_encl2 _ (10723/2048) (isub (279331083/625000000) (689889669/1250000000) (imul_nn (1247423923/2500000000) (1249679747/2500000000) pt75.1 hd13.1 (by norm_num)) (imul_nx (-130099591/2500000000) (130099591/2500000000) pt75.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8961343019/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2086252461/2500000000) := sin_encl2 _ (10723/2048) (iadd (-8961343019/10000000000) (-2086252461/2500000000) (imul_py (-1732198701/2000000000) (-4322679679/5000000000) pt75.2 hd13.1 (by norm_num)) (imul_px (-150174757/5000000000) (150174757/5000000000) pt75.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (279331083/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (689889669/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8961343019/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2086252461/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (103782357/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1110849769/10000000000) := imul_nn (103782357/1250000000) (1110849769/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-225459643/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-310049559/2000000000) := imul_px (-225459643/1250000000) (-310049559/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (2555860021/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1459686923/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-7182645807/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-2031701519/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp79 rp80 h1 h2
  have hx14r : (16793608328784105141/294400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (336597577459393500783/5888000000000000000) := imul_nn (16793608328784105141/294400000000000000) (336597577459393500783/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (518869/1048576) (648491/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (285/512) (64811/1048576) (by norm_num) hx14
  have hc14r : (2036893089/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8816905409/10000000000) := cos_encl2 _ (285/512) (isub (2036893089/2500000000) (8816905409/10000000000) (imul_nn (211853249/250000000) (1698069561/2000000000) pt78.1 hd14.1 (by norm_num)) (imul_px (-81639401/2500000000) (81639401/2500000000) pt78.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (4748501157/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2904072989/5000000000) := sin_encl2 _ (285/512) (iadd (4748501157/10000000000) (2904072989/5000000000) (imul_nn (5273277551/10000000000) (330210599/625000000) pt78.2 hd14.1 (by norm_num)) (imul_px (-262388197/5000000000) (262388197/5000000000) pt78.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2036893089/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (8816905409/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (4748501157/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2904072989/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1441721489/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (847142507/5000000000) := imul_nn (1441721489/10000000000) (847142507/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (840252269/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (558056043/5000000000) := imul_nn (840252269/10000000000) (558056043/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (399758151/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3766516353/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3171196769/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-368411369/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-564977453/2000000000) (-343542161/2500000000) hM hS14 (by norm_num)
  have e2 := imul_px (-137387602821/10000000000) (-63706009279/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (10092050423/5000000000) (5929997549/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-3000709731/250000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-41360187727/10000000000) := iadd (-3000709731/250000000) (-41360187727/10000000000) (iadd (-70106245043/5000000000) (-65080177923/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (86408152069/10000000000) (5099343111/312500000) hT hS14 (by norm_num)
  have f2 := imul_nx (989386/9765625) (2378397577/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (5881765883/5000000000) (3906392301/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (8550523161/1250000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (75201158261/5000000000) := isub (8550523161/1250000000) (75201158261/5000000000) (isub (21007438623/2500000000) (5067682759/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-635356881/10000000000) (-495591761/10000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (18162142699/10000000000) (24176986663/10000000000) hT hi14 (by norm_num)
  have hY := iadd (8763392909/5000000000) (11840697451/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6232592849/2000000000) (36701247751/10000000000) hT hr14 (by norm_num)
  have v2 := imul_py (-418542033/10000000000) (-288836717/10000000000) hM hi14 (by norm_num)
  have hYI := isub (15725900481/5000000000) (4639973723/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4694792800757/10000000000) (-4674276942539/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (54037767493/10000000000) (67693096659/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-99428963577/1250000000) (-673900551359/10000000000) hw hr14 (by norm_num)
  have g2 := imul_nn (2270267837/5000000000) (1888827083/2500000000) hwi hi14 (by norm_num)
  have hZ := iadd (-395445586471/5000000000) (-666345243027/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7790741061/10000000000) (11469139923/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-26199574931/500000000) (-39275718069/1000000000) hw hi14 (by norm_num)
  have hZI := isub (400547921751/10000000000) (535460638543/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-27315354449/2000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-6761240171/1250000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10445700843/2000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (137863681747/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6761240171/1250000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (6761240171/1250000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (10445700843/2000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (5/8) (21/32) (1020357/47104) (805991/4194304) (6761240171/1250000000) (10445700843/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (509079/23552) ≤ t) (h4 : t ≤ (1020357/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (509079/23552) ≤ t ∧ t ≤ (1020357/47104) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp81 rp82 h1 h2
  have hx2r : (176433336765901144053/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (353628788857755448869/23552000000000000000) := imul_nn (176433336765901144053/11776000000000000000) (353628788857755448869/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2533167/1048576) (2567377/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4981/2048) (17105/1048576) (by norm_num) hx2
  have hc2r : (-7693377823/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7479838999/10000000000) := cos_encl2 _ (4981/2048) (isub (-7693377823/10000000000) (-7479838999/10000000000) (imul_py (-3793556573/5000000000) (-1896525919/2500000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-106264677/10000000000) (106264677/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3194818887/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3319017787/5000000000) := sin_encl2 _ (4981/2048) (iadd (3194818887/5000000000) (3319017787/5000000000) (imul_nn (651340331/1000000000) (3257135019/5000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-3867673/312500000) (3867673/312500000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7693377823/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7479838999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3194818887/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3319017787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-305102851/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4644447187/10000000000) := imul_px (-305102851/625000000) (-4644447187/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3967509887/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2106001941/5000000000) := imul_nn (3967509887/10000000000) (2106001941/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (319897149/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5355552813/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3967509887/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2106001941/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp83 rp84 h1 h2
  have hx3r : (279640222651199154531/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1120976739029433812643/47104000000000000000) := imul_nn (279640222651199154531/11776000000000000000) (1120976739029433812643/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5134943/1048576) (5189025/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5041/1024) (27041/1048576) (by norm_num) hx3
  have hc3r : (229529447/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (468263139/2000000000) := cos_encl2 _ (5041/1024) (isub (229529447/1250000000) (468263139/2000000000) (imul_nn (2088428299/10000000000) (522280743/2500000000) pt45.1 hd3.1 (by norm_num)) (imul_nx (-252192723/10000000000) (252192723/10000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2458304687/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944443409/2000000000) := sin_encl2 _ (5041/1024) (iadd (-2458304687/2500000000) (-1944443409/2000000000) (imul_py (-9779343803/10000000000) (-977609199/1000000000) pt45.2 hd3.1 (by norm_num)) (imul_px (-10774989/2000000000) (10774989/2000000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (229529447/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (468263139/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2458304687/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1944443409/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (107849323/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1138542589/10000000000) := imul_nn (107849323/1250000000) (1138542589/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4781729499/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4568191751/10000000000) := imul_px (-4781729499/10000000000) (-4568191751/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (747643621/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3247047701/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-203554903/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-356187869/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp85 rp86 h1 h2
  have hx4r : (352866673532039009841/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70725757771505785923/2355200000000000000) := imul_nn (352866673532039009841/11776000000000000000) (70725757771505785923/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5066883/1048576) (5135229/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9963/2048) (34173/1048576) (by norm_num) hx4
  have hc4r : (1194753701/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (919903773/5000000000) := cos_encl2 _ (9963/2048) (isub (1194753701/10000000000) (919903773/5000000000) (imul_nn (1516877639/10000000000) (189710451/1250000000) pt48.1 hd4.1 (by norm_num)) (imul_nx (-161061969/5000000000) (161061969/5000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1986724413/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2457362679/2500000000) := sin_encl2 _ (9963/2048) (iadd (-1986724413/2000000000) (-2457362679/2500000000) (imul_py (-9884160889/10000000000) (-2469727973/2500000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-6182647/1250000000) (6182647/1250000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1194753701/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (919903773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1986724413/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2457362679/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (230320189/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (740748391/10000000000) := imul_nn (230320189/5000000000) (740748391/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3999502327/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3789770133/10000000000) := imul_px (-3999502327/10000000000) (-3789770133/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3220894673/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7234843793/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4813721939/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2072979001/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp87 rp88 h1 h2
  have hx5r : (819331043023564223193/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (164220124001842909143/4710400000000000000) := imul_nn (819331043023564223193/23552000000000000000) (164220124001842909143/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (27623/8192) (28241/8192) hx5r (by norm_num)
  have hd5 := dtrig _ (6983/2048) (309/8192) (by norm_num) hx5
  have hc5r : (-2435683837/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-190721091/200000000) := cos_encl2 _ (6983/2048) (isub (-2435683837/2500000000) (-190721091/200000000) (imul_py (-9642824849/10000000000) (-9635965049/10000000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-99910499/10000000000) (99910499/10000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3012484603/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2283150869/10000000000) := sin_encl2 _ (6983/2048) (iadd (-3012484603/10000000000) (-2283150869/10000000000) (imul_py (-1324379943/5000000000) (-1323437793/5000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-363724717/10000000000) (363724717/10000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2435683837/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-190721091/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3012484603/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2283150869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1694150551/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1576872921/5000000000) := imul_px (-1694150551/5000000000) (-1576872921/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-65479589/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-755079317/10000000000) := imul_px (-65479589/625000000) (-755079317/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (763372061/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4081097951/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-5861395363/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4901037319/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp89 rp90 h1 h2
  have hx6r : (912147118834673531559/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (365646863348807726673/9420800000000000000) := imul_nn (912147118834673531559/23552000000000000000) (365646863348807726673/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (539985/524288) (583855/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2195/2048) (21935/524288) (by norm_num) hx6
  have hc6r : (220704929/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1030600147/2000000000) := cos_encl2 _ (2195/2048) (isub (220704929/500000000) (1030600147/2000000000) (imul_nn (1195363867/2500000000) (4785643847/10000000000) pt54.1 hd6.1 (by norm_num)) (imul_px (-45919611/1250000000) (45919611/1250000000) pt54.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8572619663/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8980744937/10000000000) := sin_encl2 _ (2195/2048) (iadd (8572619663/10000000000) (8980744937/10000000000) (imul_nn (4386419979/5000000000) (4390262321/5000000000) pt54.2 hd6.1 (by norm_num)) (imul_px (-40044059/2000000000) (40044059/2000000000) pt54.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (220704929/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1030600147/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8572619663/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8980744937/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1287842789/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (795002839/5000000000) := imul_nn (1287842789/10000000000) (795002839/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2501119133/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (346386411/1250000000) := imul_nn (2501119133/10000000000) (346386411/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (4341331033/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5671103629/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-336027623/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2129946031/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (990621992770454206941/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (496380760490135286207/11776000000000000000) := imul_nn (990621992770454206941/23552000000000000000) (496380760490135286207/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2286765/524288) (2334547/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4513/1024) (23891/524288) (by norm_num) hx7
  have hc7r : (-3439112127/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1283365177/5000000000) := cos_encl2 _ (4513/1024) (isub (-3439112127/10000000000) (-1283365177/5000000000) (imul_py (-3004480931/10000000000) (-60027231/200000000) pt57.1 hd7.1 (by norm_num)) (imul_nx (-108657799/2500000000) (108657799/2500000000) pt57.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9674891259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9391169343/10000000000) := sin_encl2 _ (4513/1024) (iadd (-9674891259/10000000000) (-9391169343/10000000000) (imul_py (-9537981671/10000000000) (-9528078931/10000000000) pt57.2 hd7.1 (by norm_num)) (imul_nx (-34227397/2500000000) (34227397/2500000000) pt57.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3439112127/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1283365177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9674891259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9391169343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-239767877/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-673558163/10000000000) := imul_px (-239767877/2500000000) (-673558163/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-168628417/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2464418891/10000000000) := imul_px (-168628417/625000000) (-2464418891/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (135290381/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2498772733/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3029165451/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2297182461/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp93 rp94 h1 h2
  have hx8r : (1058600020596353242179/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2121772733144721559539/47104000000000000000) := imul_nn (1058600020596353242179/23552000000000000000) (2121772733144721559539/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1011927/1048576) (1113897/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (519/512) (50985/1048576) (by norm_num) hx8
  have hc8r : (4868523921/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2850089693/5000000000) := cos_encl2 _ (519/512) (isub (4868523921/10000000000) (2850089693/5000000000) (imul_nn (1320306621/2500000000) (5287476823/10000000000) pt60.1 hd8.1 (by norm_num)) (imul_px (-412702563/10000000000) (412702563/10000000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (8220663703/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2186221003/2500000000) := sin_encl2 _ (519/512) (iadd (8220663703/10000000000) (2186221003/2500000000) (imul_nn (8477757139/10000000000) (530486911/625000000) pt60.2 hd8.1 (by norm_num)) (imul_px (-64273359/2500000000) (64273359/2500000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (4868523921/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2850089693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (8220663703/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2186221003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (29138199/250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (182031273/1250000000) := imul_nn (29138199/250000000) (182031273/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (49200813/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1117047209/5000000000) := imul_nn (49200813/250000000) (1117047209/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (909557497/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (129075913/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2045149191/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-295033813/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp95 rp96 h1 h2
  have hx9r : (279640222651317260859/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2241953478057962568627/47104000000000000000) := imul_nn (279640222651317260859/5888000000000000000) (2241953478057962568627/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3681017/1048576) (3789063/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7295/2048) (54023/1048576) (by norm_num) hx9
  have hc9r : (-291858017/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8906787093/10000000000) := cos_encl2 _ (7295/2048) (isub (-291858017/312500000) (-8906787093/10000000000) (imul_py (-456458991/500000000) (-9117063817/10000000000) pt63.1 hd9.1 (by norm_num)) (imul_nx (-52569181/2500000000) (52569181/2500000000) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4551769129/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3605675327/10000000000) := sin_encl2 _ (7295/2048) (iadd (-4551769129/10000000000) (-3605675327/10000000000) (imul_py (-4081430611/10000000000) (-815202769/2000000000) pt63.2 hd9.1 (by norm_num)) (imul_nx (-235169259/5000000000) (235169259/5000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-291858017/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8906787093/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4551769129/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3605675327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2208514501/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-122902039/625000000) := imul_px (-2208514501/10000000000) (-122902039/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-215272657/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-796057829/10000000000) := imul_px (-215272657/2000000000) (-796057829/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (292409123/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2243681513/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5166661667/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3156328333/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp97 rp98 h1 h2
  have hx10r : (117219771655583944569/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51075191689848607671/1024000000000000000) := imul_nn (117219771655583944569/2355200000000000000) (51075191689848607671/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3034747/524288) (3091333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11965/2048) (28293/524288) (by norm_num) hx10
  have hc10r : (4400107233/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (579623429/625000000) := cos_encl2 _ (11965/2048) (isub (4400107233/5000000000) (579623429/625000000) (imul_nn (451525523/500000000) (904367887/1000000000) pt66.1 hd10.1 (by norm_num)) (imul_nx (-115147997/5000000000) (115147997/5000000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-4755575703/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-471660561/1250000000) := sin_encl2 _ (11965/2048) (iadd (-4755575703/10000000000) (-471660561/1250000000) (imul_py (-853507411/2000000000) (-33291587/78125000) pt66.2 hd10.1 (by norm_num)) (imul_px (-61004831/1250000000) (61004831/1250000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4400107233/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (579623429/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-4755575703/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-471660561/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1807144861/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2046521059/10000000000) := imul_nn (1807144861/10000000000) (2046521059/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-524714913/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-774852897/10000000000) := imul_px (-524714913/5000000000) (-774852897/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (829283569/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1306776817/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6216091493/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-393118123/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp99 rp100 h1 h2
  have hx11r : (610359063790222451643/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2446709226867637596891/47104000000000000000) := imul_nn (610359063790222451643/11776000000000000000) (2446709226867637596891/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (410243/262144) (439677/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (415/256) (14717/262144) (by norm_num) hx11
  have hc11r : (-531730599/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (58729131/10000000000) := cos_encl2 _ (415/256) (isub (-531730599/5000000000) (58729131/10000000000) (imul_py (-251381093/5000000000) (-501969881/10000000000) pt69.1 hd11.1 (by norm_num)) (imul_px (-140174753/2500000000) (140174753/2500000000) pt69.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2485847229/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2003115807/2000000000) := sin_encl2 _ (415/256) (iadd (2485847229/2500000000) (2003115807/2000000000) (imul_nn (4985807219/5000000000) (9987353513/10000000000) pt69.2 hd11.1 (by norm_num)) (imul_nx (-14112761/5000000000) (14112761/5000000000) pt69.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-531730599/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (58729131/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2485847229/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2003115807/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-110224461/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (6087093/5000000000) := imul_px (-110224461/5000000000) (6087093/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1912390681/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2076167523/10000000000) := imul_nn (1912390681/10000000000) (2076167523/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3925968923/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6546058271/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1075925203/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1855013707/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp101 rp102 h1 h2
  have hx12r : (1265013792366948244977/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2535491894458645494801/47104000000000000000) := imul_nn (1265013792366948244977/23552000000000000000) (2535491894458645494801/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3613137/1048576) (3735087/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (897/256) (60975/1048576) (by norm_num) hx12
  have hc12r : (-4778450029/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9128876277/10000000000) := cos_encl2 _ (897/256) (isub (-4778450029/5000000000) (-9128876277/10000000000) (imul_py (-9350792993/10000000000) (-4667491671/5000000000) pt72.1 hd12.1 (by norm_num)) (imul_nx (-41221413/2000000000) (41221413/2000000000) pt72.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4088137099/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2994641829/10000000000) := sin_encl2 _ (897/256) (iadd (-4088137099/10000000000) (-2994641829/10000000000) (imul_py (-3544385761/10000000000) (-3538393167/10000000000) pt72.2 hd12.1 (by norm_num)) (imul_nx (-271875669/5000000000) (271875669/5000000000) pt72.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4778450029/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9128876277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4088137099/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2994641829/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-935566431/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1653788069/10000000000) := imul_px (-935566431/5000000000) (-1653788069/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-800410973/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-54250959/1000000000) := imul_px (-800410973/10000000000) (-54250959/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (2054836061/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2446135101/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1020822357/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2397523297/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-840858941/5000000000) (-642136269/10000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-55282101187/5000000000) (-51822722593/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-2806699293/1250000000) (-4961364207/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-673497573/50000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-7231031569/1000000000) := iadd (-673497573/50000000) (-7231031569/1000000000) (iadd (-219230313/19531250) (-26232429431/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1110387533/250000000) (105975334293/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (74922603/1000000000) (1754538427/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (-2401232919/2500000000) (-162752877/250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (49171077973/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (114831039939/10000000000) := isub (49171077973/10000000000) (114831039939/10000000000) (isub (42660962893/10000000000) (105226108263/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (516808771/10000000000) (321600961/5000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-4334583789/2500000000) (-5863201417/5000000000) hT hi12 (by norm_num)
  have hY := iadd (-3364305277/2000000000) (-692700057/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-40532088861/10000000000) (-17873403031/5000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (84767123/5000000000) (34392659/1250000000) hM hi12 (by norm_num)
  have hYI := isub (-40807230133/10000000000) (-8979085077/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4694695144507/10000000000) (-4674179286289/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (33773604683/5000000000) (81231715991/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (773010193603/10000000000) (219609959049/2500000000) hw hr12 (by norm_num)
  have g2 := imul_px (-1625468921/2500000000) (-732900177/2000000000) hwi hi12 (by norm_num)
  have hZ := iadd (766508317919/10000000000) (874775335311/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-15199533323/10000000000) (-5585438447/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (253578708819/10000000000) (46971068857/1250000000) hw hi12 (by norm_num)
  have hZI := isub (-390968084179/10000000000) (-264749585713/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-24766987943/2000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-57824723779/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (32207095993/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (133396116217/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (57824723779/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (57824723779/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (32207095993/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (21/32) (11/16) (1020357/47104) (3284789/16777216) (57824723779/10000000000) (32207095993/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (1020357/47104) ≤ t) (h4 : t ≤ (255639/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1020357/47104) ≤ t ∧ t ≤ (255639/11776) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (353628788856826923999/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88597726045695521463/5888000000000000000) := imul_nn (353628788856826923999/23552000000000000000) (88597726045695521463/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (641843/262144) (650445/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (631/256) (4301/262144) (by norm_num) hx2
  have hc2r : (-7898879571/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7692328559/10000000000) := cos_encl2 _ (631/256) (isub (-7898879571/10000000000) (-7692328559/10000000000) (imul_py (-3898064363/5000000000) (-1948769851/2500000000) pt103.1 hd2.1 (by norm_num)) (imul_px (-20550169/2000000000) (20550169/2000000000) pt103.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (383366457/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6390528601/10000000000) := sin_encl2 _ (631/256) (iadd (383366457/625000000) (6390528601/10000000000) (imul_nn (6261774497/10000000000) (782827177/1250000000) pt103.2 hd2.1 (by norm_num)) (imul_nx (-25582237/2000000000) (25582237/2000000000) pt103.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7898879571/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7692328559/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (383366457/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6390528601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5121790833/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4880977537/10000000000) := imul_px (-5121790833/10000000000) (-4880977537/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1946045909/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4143746023/10000000000) := imul_nn (1946045909/5000000000) (4143746023/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4878209167/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5119022463/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1946045909/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4143746023/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (560488369513787871273/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280848146863054235361/11776000000000000000) := imul_nn (560488369513787871273/23552000000000000000) (280848146863054235361/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2594361/524288) (2621383/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10187/2048) (13511/524288) (by norm_num) hx3
  have hc3r : (467551209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2836466007/10000000000) := cos_encl2 _ (10187/2048) (isub (467551209/2000000000) (2836466007/10000000000) (imul_nn (2586681427/10000000000) (828013/3200000) pt104.1 hd3.1 (by norm_num)) (imul_nx (-124462691/5000000000) (124462691/5000000000) pt104.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1215764221/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4794771763/5000000000) := sin_encl2 _ (10187/2048) (iadd (-1215764221/1250000000) (-4794771763/5000000000) (imul_py (-9659432361/10000000000) (-9656224933/10000000000) pt104.2 hd3.1 (by norm_num)) (imul_px (-66681407/10000000000) (66681407/10000000000) pt104.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (467551209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2836466007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1215764221/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4794771763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1136810893/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (285500517/2000000000) := imul_nn (1136810893/10000000000) (285500517/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2447420929/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4663231463/10000000000) := imul_px (-2447420929/5000000000) (-4663231463/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (300751003/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (818315631/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-25068751/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-101462/1953125) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (707257577714128314003/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (17719545209127753921/588800000000000000) := imul_nn (707257577714128314003/23552000000000000000) (17719545209127753921/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5134665/1048576) (5202615/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10095/2048) (33975/1048576) (by norm_num) hx4
  have hc4r : (1833601907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2467581677/10000000000) := cos_encl2 _ (10095/2048) (isub (1833601907/10000000000) (2467581677/10000000000) (imul_nn (537506801/2500000000) (107557819/500000000) pt105.1 hd4.1 (by norm_num)) (imul_nx (-316425297/10000000000) (316425297/10000000000) pt105.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9835585641/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-151422809/156250000) := sin_encl2 _ (10095/2048) (iadd (-9835585641/10000000000) (-151422809/156250000) (imul_py (-122073573/125000000) (-9760759577/10000000000) pt105.2 hd4.1 (by norm_num)) (imul_px (-69699801/10000000000) (69699801/10000000000) pt105.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1833601907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2467581677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9835585641/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-151422809/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (23070291/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1037490677/10000000000) := imul_nn (23070291/312500000) (1037490677/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4135355881/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3901838339/10000000000) := imul_px (-4135355881/10000000000) (-3901838339/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1688317343/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (303360629/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5138105921/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4421323779/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (1642201240016568980619/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41143509849696840861/1177600000000000000) := imul_nn (1642201240016568980619/47104000000000000000) (41143509849696840861/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3614655/1048576) (3693633/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7137/2048) (39489/1048576) (by norm_num) hx5
  have hc5r : (-954333971/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9283161017/10000000000) := cos_encl2 _ (7137/2048) (isub (-954333971/1000000000) (-9283161017/10000000000) (imul_py (-9416589131/10000000000) (-2352477899/2500000000) pt106.1 hd5.1 (by norm_num)) (imul_nx (-126750579/10000000000) (126750579/10000000000) pt106.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-372031243/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188042183/625000000) := sin_encl2 _ (7137/2048) (iadd (-372031243/1000000000) (-188042183/625000000) (imul_py (-134627481/400000000) (-3363300333/10000000000) pt106.2 hd5.1 (by norm_num)) (imul_nx (-70925081/2000000000) (70925081/2000000000) pt106.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-954333971/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9283161017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-372031243/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-188042183/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-21813449/62500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1614234433/5000000000) := imul_px (-21813449/62500000) (-1614234433/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1360577709/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-130793451/1250000000) := imul_px (-1360577709/10000000000) (-130793451/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (815779383/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4355546859/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-649868363/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5467671387/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (1828234316742177502197/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (91608719790843654171/2355200000000000000) := imul_nn (1828234316742177502197/47104000000000000000) (91608719790843654171/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (291841/262144) (313855/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1183/1024) (11007/262144) (by norm_num) hx6
  have hc6r : (3648971533/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4420837677/10000000000) := cos_encl2 _ (1183/1024) (isub (3648971533/10000000000) (4420837677/10000000000) (imul_nn (1008281353/2500000000) (2018341899/5000000000) pt107.1 hd6.1 (by norm_num)) (imul_px (-384153879/10000000000) (384153879/10000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8971494933/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9318547503/10000000000) := sin_encl2 _ (1183/1024) (iadd (8971494933/10000000000) (9318547503/10000000000) (imul_nn (4570494359/5000000000) (4574526859/5000000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-33898757/2000000000) (33898757/2000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3648971533/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4420837677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8971494933/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9318547503/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (562961287/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1442647507/10000000000) := imul_nn (562961287/5000000000) (1442647507/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2768234439/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1520456111/5000000000) := imul_nn (2768234439/10000000000) (1520456111/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2194520053/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2899097183/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3730449191/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-485351833/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (1985523041958678993303/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (124362631148644733589/2944000000000000000) := imul_nn (1985523041958678993303/47104000000000000000) (124362631148644733589/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2334369/524288) (2382175/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2303/512) (23903/524288) (by norm_num) hx7
  have hc7r : (-2572527013/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167935507/1000000000) := cos_encl2 _ (2303/512) (isub (-2572527013/10000000000) (-167935507/1000000000) (imul_py (-2127046347/10000000000) (-265604467/1250000000) pt108.1 hd7.1 (by norm_num)) (imul_nx (-222740333/5000000000) (222740333/5000000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9868140353/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-966403547/1000000000) := sin_encl2 _ (2303/512) (iadd (-9868140353/10000000000) (-966403547/1000000000) (imul_py (-9771165429/10000000000) (-4880505197/5000000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-24243731/2500000000) (24243731/2500000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2572527013/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-167935507/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9868140353/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-966403547/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-38119209/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-58540541/1250000000) := imul_px (-38119209/500000000) (-58540541/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (-731121/2500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2695024417/10000000000) := imul_px (-731121/2500000) (-2695024417/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1813327963/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2664935019/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6654933191/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2560891791/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (2121772733142858387657/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (531586356273719369553/11776000000000000000) := imul_nn (2121772733142858387657/47104000000000000000) (531586356273719369553/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1113719/1048576) (1215881/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2275/2048) (51081/1048576) (by norm_num) hx8
  have hc8r : (3997305751/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4875609271/10000000000) := cos_encl2 _ (2275/2048) (isub (3997305751/10000000000) (4875609271/10000000000) (imul_nn (4433823891/10000000000) (4439091131/10000000000) pt109.1 hd8.1 (by norm_num)) (imul_px (-21825907/500000000) (21825907/500000000) pt109.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (873383703/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9176966877/10000000000) := sin_encl2 _ (2275/2048) (iadd (873383703/1000000000) (9176966877/10000000000) (imul_nn (8950085747/10000000000) (112008977/125000000) pt109.2 hd8.1 (by norm_num)) (imul_px (-216248717/10000000000) (216248717/10000000000) pt109.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3997305751/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4875609271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (873383703/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9176966877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1021208289/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1329223001/10000000000) := imul_nn (1021208289/10000000000) (1329223001/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2231269593/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (125094473/500000000) := imul_nn (2231269593/10000000000) (125094473/500000000) hp8 hs8 (by norm_num)
  have hS8 : (929572843/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6659093039/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2211831799/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1309947061/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (560488369514024594097/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (561696293725881718929/11776000000000000000) := imul_nn (560488369514024594097/11776000000000000000) (561696293725881718929/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3789047/1048576) (3897097/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3753/1024) (54025/1048576) (by norm_num) hx9
  have hc9r : (-4459279529/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2097994241/2500000000) := cos_encl2 _ (3753/1024) (isub (-4459279529/5000000000) (-2097994241/2500000000) (imul_py (-8661015771/10000000000) (-8649520251/10000000000) pt110.1 hd9.1 (by norm_num)) (imul_nx (-257543287/10000000000) (257543287/10000000000) pt110.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5444915471/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2272905369/5000000000) := sin_encl2 _ (3753/1024) (iadd (-5444915471/10000000000) (-2272905369/5000000000) (imul_py (-624835051/1250000000) (-4992045801/10000000000) pt110.2 hd9.1 (by norm_num)) (imul_nx (-446235063/10000000000) (446235063/10000000000) pt110.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4459279529/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2097994241/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5444915471/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2272905369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2258881333/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-992230081/5000000000) := imul_px (-2258881333/10000000000) (-992230081/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-172385161/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-53747647/500000000) := imul_px (-172385161/1250000000) (-53747647/500000000) hp9 hs9 (by norm_num)
  have hS9 : (1194491441/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4674632877/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2901372443/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1847423531/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10r : (234945881773117074027/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (12796316317133325117/256000000000000000) := imul_nn (234945881773117074027/4710400000000000000) (12796316317133325117/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6182209/1048576) (6295231/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12185/2048) (56511/1048576) (by norm_num) hx10
  have hc10r : (2314740923/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9625504263/10000000000) := cos_encl2 _ (12185/2048) (isub (2314740923/2500000000) (9625504263/10000000000) (imul_nn (1887074567/2000000000) (118113689/125000000) pt111.1 hd10.1 (by norm_num)) (imul_nx (-176409143/10000000000) (176409143/10000000000) pt111.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3782557507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2759322033/10000000000) := sin_encl2 _ (12185/2048) (iadd (-3782557507/10000000000) (-2759322033/10000000000) (imul_py (-3273316579/10000000000) (-3268562961/10000000000) pt111.2 hd10.1 (by norm_num)) (imul_px (-15913779/312500000) (15913779/312500000) pt111.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2314740923/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9625504263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3782557507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2759322033/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (204320573/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (142660499/625000000) := imul_nn (204320573/1000000000) (142660499/625000000) hp10 hc10 (by norm_num)
  have hi10 : (-448493109/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-152227149/2500000000) := imul_px (-448493109/5000000000) (-152227149/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1108047153/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6957200861/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-209366597/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2151877829/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp70 rp71 h1 h2
  have hx11r : (1223354613432885681969/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (612995549643130794057/11776000000000000000) := imul_nn (1223354613432885681969/23552000000000000000) (612995549643130794057/11776000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (879345/524288) (938255/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1775/1024) (29455/524288) (by norm_num) hx11
  have hc11r : (-1086632157/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-530955827/5000000000) := cos_encl2 _ (1775/1024) (isub (-1086632157/5000000000) (-530955827/5000000000) (imul_py (-1618865391/10000000000) (-1616310577/10000000000) pt112.1 hd11.1 (by norm_num)) (imul_px (-554398923/10000000000) (554398923/10000000000) pt112.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1952314209/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9959043183/10000000000) := sin_encl2 _ (1775/1024) (iadd (1952314209/2000000000) (9959043183/10000000000) (imul_nn (9621602/9765625) (493404689/500000000) pt112.2 hd11.1 (by norm_num)) (imul_nx (-90949403/10000000000) (90949403/10000000000) pt112.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1086632157/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-530955827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1952314209/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9959043183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-121389861/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-110063697/5000000000) := imul_px (-121389861/2500000000) (-110063697/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2023510329/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1112544719/5000000000) := imul_nn (2023510329/10000000000) (1112544719/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (246664323/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6737073467/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-187048831/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-103933311/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp73 rp74 h1 h2
  have hx12r : (2535491894456778241491/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (635239051045382817627/11776000000000000000) := imul_nn (2535491894456778241491/47104000000000000000) (635239051045382817627/11776000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (1867535/524288) (1928433/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3707/1024) (30449/524288) (by norm_num) hx12
  have hc12r : (-2286044861/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8594356191/10000000000) := cos_encl2 _ (3707/1024) (isub (-2286044861/2500000000) (-8594356191/10000000000) (imul_py (-4438376483/5000000000) (-8861782669/10000000000) pt113.1 hd12.1 (by norm_num)) (imul_nx (-133713239/5000000000) (133713239/5000000000) pt113.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-640029169/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1020349963/2500000000) := sin_encl2 _ (3707/1024) (iadd (-640029169/1250000000) (-1020349963/2500000000) (imul_py (-184187977/400000000) (-4596933779/10000000000) pt113.2 hd12.1 (by norm_num)) (imul_nx (-515533927/10000000000) (515533927/10000000000) pt113.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2286044861/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8594356191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-640029169/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1020349963/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1934892071/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-336535021/2000000000) := imul_px (-1934892071/10000000000) (-336535021/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1083432251/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-799090679/10000000000) := imul_px (-1083432251/10000000000) (-799090679/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (2011737097/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2527199181/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2879826513/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2877756899/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp76 rp77 h1 h2
  have hx13r : (2617164031530424413843/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (65570108879233814277/1177600000000000000) := imul_nn (2617164031530424413843/47104000000000000000) (65570108879233814277/1177600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2776581/524288) (2839547/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (10969/2048) (31483/524288) (by norm_num) hx13
  have hc13r : (688668569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (6480903861/10000000000) := cos_encl2 _ (10969/2048) (isub (688668569/1250000000) (6480903861/10000000000) (imul_nn (5989716889/10000000000) (1500133881/2500000000) pt114.1 hd13.1 (by norm_num)) (imul_nx (-480368337/10000000000) (480368337/10000000000) pt114.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-835992483/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1906212249/2500000000) := sin_encl2 _ (10969/2048) (iadd (-835992483/1000000000) (-1906212249/2500000000) (imul_py (-799959833/1000000000) (-998146937/1250000000) pt114.2 hd13.1 (by norm_num)) (imul_px (-720653/20000000) (720653/20000000) pt114.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (688668569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (6480903861/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-835992483/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1906212249/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (255867147/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (652215753/5000000000) := imul_nn (255867147/2500000000) (652215753/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-33652557/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-708231959/5000000000) := imul_px (-33652557/200000000) (-708231959/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (607041137/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1589707467/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1860570219/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-4294220817/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-2384561201/10000000000) (-521675977/5000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-161560567329/10000000000) (-23255128387/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (3326272911/2500000000) (8478804789/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-75320018443/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-19276563981/2500000000) := iadd (-75320018443/5000000000) (-19276563981/2500000000) (iadd (-16394512853/1000000000) (-47031932751/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3287399549/500000000) (27608099671/2000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (295227681/2000000000) (2790855329/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-437483241/200000000) (-9207015467/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (16274233317/2000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (79219261/5000000) := isub (16274233317/2000000000) (79219261/5000000) (isub (62957135651/10000000000) (2731287199/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-97832363/2000000000) (-351817327/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-9131821097/2500000000) (-7670786313/2500000000) hT hi13 (by norm_num)
  have hY := iadd (-37016446203/10000000000) (-31034962579/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (22170162577/10000000000) (22122827/7812500) hT hr13 (by norm_num)
  have v2 := imul_nx (486909471/10000000000) (157746361/2500000000) hM hi13 (by norm_num)
  have hYI := isub (21539177133/10000000000) (27830309089/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2357519873383/5000000000) (-1173620075189/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (27077238663/5000000000) (67838983951/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-615044639773/10000000000) (-3002908203/62500000) hw hr13 (by norm_num)
  have g2 := imul_px (-2853694093/2500000000) (-7670786313/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (-125291883229/2000000000) (-488136098793/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1385635161/2500000000) (8849130801/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (332478097989/5000000000) (793365719177/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-787823178533/10000000000) (-656107065177/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-69569160543/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-30863555189/5000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (62405863459/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (71731559457/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30863555189/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (30863555189/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (62405863459/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (5/8) (21/32) (255639/11776) (1688401/8388608) (30863555189/5000000000) (62405863459/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (1020357/47104) ≤ t) (h4 : t ≤ (255639/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1020357/47104) ≤ t ∧ t ≤ (255639/11776) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp81 rp82 h1 h2
  have hx2r : (353628788856826923999/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88597726045695521463/5888000000000000000) := imul_nn (353628788856826923999/23552000000000000000) (88597726045695521463/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (641843/262144) (650445/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (631/256) (4301/262144) (by norm_num) hx2
  have hc2r : (-7898879571/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7692328559/10000000000) := cos_encl2 _ (631/256) (isub (-7898879571/10000000000) (-7692328559/10000000000) (imul_py (-3898064363/5000000000) (-1948769851/2500000000) pt103.1 hd2.1 (by norm_num)) (imul_px (-20550169/2000000000) (20550169/2000000000) pt103.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (383366457/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6390528601/10000000000) := sin_encl2 _ (631/256) (iadd (383366457/625000000) (6390528601/10000000000) (imul_nn (6261774497/10000000000) (782827177/1250000000) pt103.2 hd2.1 (by norm_num)) (imul_nx (-25582237/2000000000) (25582237/2000000000) pt103.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7898879571/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7692328559/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (383366457/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6390528601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5012041747/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4776388067/10000000000) := imul_px (-5012041747/10000000000) (-4776388067/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1904346083/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2027477179/5000000000) := imul_nn (1904346083/5000000000) (2027477179/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (4987958253/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5223611933/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1904346083/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2027477179/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp83 rp84 h1 h2
  have hx3r : (560488369513787871273/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280848146863054235361/11776000000000000000) := imul_nn (560488369513787871273/23552000000000000000) (280848146863054235361/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2594361/524288) (2621383/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10187/2048) (13511/524288) (by norm_num) hx3
  have hc3r : (467551209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2836466007/10000000000) := cos_encl2 _ (10187/2048) (isub (467551209/2000000000) (2836466007/10000000000) (imul_nn (2586681427/10000000000) (828013/3200000) pt104.1 hd3.1 (by norm_num)) (imul_nx (-124462691/5000000000) (124462691/5000000000) pt104.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1215764221/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4794771763/5000000000) := sin_encl2 _ (10187/2048) (iadd (-1215764221/1250000000) (-4794771763/5000000000) (imul_py (-9659432361/10000000000) (-9656224933/10000000000) pt104.2 hd3.1 (by norm_num)) (imul_px (-66681407/10000000000) (66681407/10000000000) pt104.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (467551209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2836466007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1215764221/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4794771763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1098444709/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (21551967/156250000) := imul_nn (1098444709/10000000000) (21551967/156250000) hp3 hc3 (by norm_num)
  have hi3 : (-2364823071/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4505852259/10000000000) := imul_px (-2364823071/5000000000) (-4505852259/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3043201481/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6602937821/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-115119247/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-450897901/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp85 rp86 h1 h2
  have hx4r : (707257577714128314003/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (17719545209127753921/588800000000000000) := imul_nn (707257577714128314003/23552000000000000000) (17719545209127753921/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5134665/1048576) (5202615/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10095/2048) (33975/1048576) (by norm_num) hx4
  have hc4r : (1833601907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2467581677/10000000000) := cos_encl2 _ (10095/2048) (isub (1833601907/10000000000) (2467581677/10000000000) (imul_nn (537506801/2500000000) (107557819/500000000) pt105.1 hd4.1 (by norm_num)) (imul_nx (-316425297/10000000000) (316425297/10000000000) pt105.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9835585641/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-151422809/156250000) := sin_encl2 _ (10095/2048) (iadd (-9835585641/10000000000) (-151422809/156250000) (imul_py (-122073573/125000000) (-9760759577/10000000000) pt105.2 hd4.1 (by norm_num)) (imul_px (-69699801/10000000000) (69699801/10000000000) pt105.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1833601907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2467581677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9835585641/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-151422809/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (141389991/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (31047017/312500000) := imul_nn (141389991/2000000000) (31047017/312500000) hp4 hc4 (by norm_num)
  have hi4 : (-3960030631/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3736413149/10000000000) := imul_px (-3960030631/10000000000) (-3736413149/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (6793352917/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1519288473/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4880984607/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-83746221/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp87 rp88 h1 h2
  have hx5r : (1642201240016568980619/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41143509849696840861/1177600000000000000) := imul_nn (1642201240016568980619/47104000000000000000) (41143509849696840861/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3614655/1048576) (3693633/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7137/2048) (39489/1048576) (by norm_num) hx5
  have hc5r : (-954333971/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9283161017/10000000000) := cos_encl2 _ (7137/2048) (isub (-954333971/1000000000) (-9283161017/10000000000) (imul_py (-9416589131/10000000000) (-2352477899/2500000000) pt106.1 hd5.1 (by norm_num)) (imul_nx (-126750579/10000000000) (126750579/10000000000) pt106.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-372031243/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188042183/625000000) := sin_encl2 _ (7137/2048) (iadd (-372031243/1000000000) (-188042183/625000000) (imul_py (-134627481/400000000) (-3363300333/10000000000) pt106.2 hd5.1 (by norm_num)) (imul_nx (-70925081/2000000000) (70925081/2000000000) pt106.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-954333971/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9283161017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-372031243/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-188042183/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3318955847/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1535054687/5000000000) := imul_px (-3318955847/10000000000) (-1535054687/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-258767959/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-199004651/2000000000) := imul_px (-258767959/2000000000) (-199004651/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (347439707/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4526332991/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3087412201/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1036466861/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp89 rp90 h1 h2
  have hx6r : (1828234316742177502197/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (91608719790843654171/2355200000000000000) := imul_nn (1828234316742177502197/47104000000000000000) (91608719790843654171/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (291841/262144) (313855/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1183/1024) (11007/262144) (by norm_num) hx6
  have hc6r : (3648971533/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4420837677/10000000000) := cos_encl2 _ (1183/1024) (isub (3648971533/10000000000) (4420837677/10000000000) (imul_nn (1008281353/2500000000) (2018341899/5000000000) pt107.1 hd6.1 (by norm_num)) (imul_px (-384153879/10000000000) (384153879/10000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8971494933/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9318547503/10000000000) := sin_encl2 _ (1183/1024) (iadd (8971494933/10000000000) (9318547503/10000000000) (imul_nn (4570494359/5000000000) (4574526859/5000000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-33898757/2000000000) (33898757/2000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3648971533/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4420837677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8971494933/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9318547503/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (532305927/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (682045023/5000000000) := imul_nn (532305927/5000000000) (682045023/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2617493661/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (287532337/1000000000) := imul_nn (2617493661/10000000000) (287532337/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1134752231/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5890423037/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3557330741/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-461402187/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (1985523041958678993303/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (124362631148644733589/2944000000000000000) := imul_nn (1985523041958678993303/47104000000000000000) (124362631148644733589/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2334369/524288) (2382175/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2303/512) (23903/524288) (by norm_num) hx7
  have hc7r : (-2572527013/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167935507/1000000000) := cos_encl2 _ (2303/512) (isub (-2572527013/10000000000) (-167935507/1000000000) (imul_py (-2127046347/10000000000) (-265604467/1250000000) pt108.1 hd7.1 (by norm_num)) (imul_nx (-222740333/5000000000) (222740333/5000000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9868140353/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-966403547/1000000000) := sin_encl2 _ (2303/512) (iadd (-9868140353/10000000000) (-966403547/1000000000) (imul_py (-9771165429/10000000000) (-4880505197/5000000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-24243731/2500000000) (24243731/2500000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2572527013/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-167935507/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9868140353/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-966403547/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-717405327/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-440694253/10000000000) := imul_px (-717405327/10000000000) (-440694253/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1375973201/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1268012039/5000000000) := imul_px (-1375973201/5000000000) (-1268012039/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3821603597/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (340608049/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6309277143/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4843035013/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp93 rp94 h1 h2
  have hx8r : (2121772733142858387657/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (531586356273719369553/11776000000000000000) := imul_nn (2121772733142858387657/47104000000000000000) (531586356273719369553/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1113719/1048576) (1215881/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2275/2048) (51081/1048576) (by norm_num) hx8
  have hc8r : (3997305751/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4875609271/10000000000) := cos_encl2 _ (2275/2048) (isub (3997305751/10000000000) (4875609271/10000000000) (imul_nn (4433823891/10000000000) (4439091131/10000000000) pt109.1 hd8.1 (by norm_num)) (imul_px (-21825907/500000000) (21825907/500000000) pt109.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (873383703/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9176966877/10000000000) := sin_encl2 _ (2275/2048) (iadd (873383703/1000000000) (9176966877/10000000000) (imul_nn (8950085747/10000000000) (112008977/125000000) pt109.2 hd8.1 (by norm_num)) (imul_px (-216248717/10000000000) (216248717/10000000000) pt109.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3997305751/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4875609271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (873383703/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9176966877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (478478867/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1245593589/10000000000) := imul_nn (478478867/5000000000) (1245593589/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1045443283/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (46889611/200000000) := imul_nn (1045443283/5000000000) (46889611/200000000) hp8 hs8 (by norm_num)
  have hS8 : (4778561331/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6695322373/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4218390577/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2498554463/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp95 rp96 h1 h2
  have hx9r : (560488369514024594097/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (561696293725881718929/11776000000000000000) := imul_nn (560488369514024594097/11776000000000000000) (561696293725881718929/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3789047/1048576) (3897097/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3753/1024) (54025/1048576) (by norm_num) hx9
  have hc9r : (-4459279529/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2097994241/2500000000) := cos_encl2 _ (3753/1024) (isub (-4459279529/5000000000) (-2097994241/2500000000) (imul_py (-8661015771/10000000000) (-8649520251/10000000000) pt110.1 hd9.1 (by norm_num)) (imul_nx (-257543287/10000000000) (257543287/10000000000) pt110.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5444915471/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2272905369/5000000000) := sin_encl2 _ (3753/1024) (iadd (-5444915471/10000000000) (-2272905369/5000000000) (imul_py (-624835051/1250000000) (-4992045801/10000000000) pt110.2 hd9.1 (by norm_num)) (imul_nx (-446235063/10000000000) (446235063/10000000000) pt110.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4459279529/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2097994241/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5444915471/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2272905369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2108984277/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-115798331/625000000) := imul_px (-2108984277/10000000000) (-115798331/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-80472929/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-501810049/5000000000) := imul_px (-80472929/625000000) (-501810049/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1334788527/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4842549077/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5505957441/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3502174561/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp97 rp98 h1 h2
  have hx10r : (234945881773117074027/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (12796316317133325117/256000000000000000) := imul_nn (234945881773117074027/4710400000000000000) (12796316317133325117/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6182209/1048576) (6295231/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12185/2048) (56511/1048576) (by norm_num) hx10
  have hc10r : (2314740923/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9625504263/10000000000) := cos_encl2 _ (12185/2048) (isub (2314740923/2500000000) (9625504263/10000000000) (imul_nn (1887074567/2000000000) (118113689/125000000) pt111.1 hd10.1 (by norm_num)) (imul_nx (-176409143/10000000000) (176409143/10000000000) pt111.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3782557507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2759322033/10000000000) := sin_encl2 _ (12185/2048) (iadd (-3782557507/10000000000) (-2759322033/10000000000) (imul_py (-3273316579/10000000000) (-3268562961/10000000000) pt111.2 hd10.1 (by norm_num)) (imul_px (-15913779/312500000) (15913779/312500000) pt111.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2314740923/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9625504263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3782557507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2759322033/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (19013501/100000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (66377947/312500000) := imul_nn (19013501/100000000) (66377947/312500000) hp10 hc10 (by norm_num)
  have hi10 : (-208677609/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-566633307/10000000000) := imul_px (-208677609/2500000000) (-566633307/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2285463577/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6966643381/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6340667877/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1017201967/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp99 rp100 h1 h2
  have hx11r : (1223354613432885681969/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (612995549643130794057/11776000000000000000) := imul_nn (1223354613432885681969/23552000000000000000) (612995549643130794057/11776000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (879345/524288) (938255/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1775/1024) (29455/524288) (by norm_num) hx11
  have hc11r : (-1086632157/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-530955827/5000000000) := cos_encl2 _ (1775/1024) (isub (-1086632157/5000000000) (-530955827/5000000000) (imul_py (-1618865391/10000000000) (-1616310577/10000000000) pt112.1 hd11.1 (by norm_num)) (imul_px (-554398923/10000000000) (554398923/10000000000) pt112.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1952314209/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9959043183/10000000000) := sin_encl2 _ (1775/1024) (iadd (1952314209/2000000000) (9959043183/10000000000) (imul_nn (9621602/9765625) (493404689/500000000) pt112.2 hd11.1 (by norm_num)) (imul_nx (-90949403/10000000000) (90949403/10000000000) pt112.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1086632157/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-530955827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1952314209/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9959043183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-450504237/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-25529399/1250000000) := imul_px (-450504237/10000000000) (-25529399/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (46935551/250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2064447991/10000000000) := imul_nn (46935551/250000000) (2064447991/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4120422917/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6762408189/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4463245837/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2004359877/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-464915563/2000000000) (-1287632161/10000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-19378052013/2000000000) (-8683604921/2000000000) hT hI11 (by norm_num)
  have e3 := icmul (-4955546607/10000000000) (-280823389/1250000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-104170384487/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-23476121939/5000000000) := iadd (-104170384487/10000000000) (-23476121939/5000000000) (iadd (-2480370947/250000000) (-22352828383/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (44627869887/5000000000) (2293774503/156250000) hT hS11 (by norm_num)
  have f2 := imul_nx (626362461/10000000000) (1534240757/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (516291061/250000000) (22708927901/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (16253142779/2500000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (125523563291/10000000000) := isub (16253142779/2500000000) (125523563291/10000000000) (isub (87721499017/10000000000) (146175205731/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (63823497/10000000000) (4839401/312500000) hM hr11 (by norm_num)
  have u2 := imul_nn (40668323719/10000000000) (44816017321/10000000000) hT hi11 (by norm_num)
  have hY := iadd (2545759201/625000000) (44970878153/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4889879953/5000000000) (-4424100029/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-709653997/10000000000) (-586694387/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-9193065519/10000000000) (-232152877/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1178735522629/2500000000) (-2347191322253/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (33846548329/5000000000) (81406780741/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (11984476759/1250000000) (212410138899/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (6354425581/5000000000) (525187703/312500000) hwi hi11 (by norm_num)
  have hZ := iadd (54292332617/5000000000) (45843229079/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-733481993/2000000000) (-1382531259/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-194675054529/2000000000) (-440666872049/5000000000) hw hi11 (by norm_num)
  have hZI := isub (877666334133/10000000000) (485996370693/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-7864575779/625000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-4098864471/625000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (73518781511/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (68741838713/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4098864471/625000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (4098864471/625000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (73518781511/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (21/32) (11/16) (255639/11776) (3477813/16777216) (4098864471/625000000) (73518781511/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (509079/23552) ≤ t) (h4 : t ≤ (1020357/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (509079/23552) ≤ t ∧ t ≤ (1020357/47104) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (176433336765901144053/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (353628788857755448869/23552000000000000000) := imul_nn (176433336765901144053/11776000000000000000) (353628788857755448869/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2533167/1048576) (2567377/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4981/2048) (17105/1048576) (by norm_num) hx2
  have hc2r : (-7693377823/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7479838999/10000000000) := cos_encl2 _ (4981/2048) (isub (-7693377823/10000000000) (-7479838999/10000000000) (imul_py (-3793556573/5000000000) (-1896525919/2500000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-106264677/10000000000) (106264677/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3194818887/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3319017787/5000000000) := sin_encl2 _ (4981/2048) (iadd (3194818887/5000000000) (3319017787/5000000000) (imul_nn (651340331/1000000000) (3257135019/5000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-3867673/312500000) (3867673/312500000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7693377823/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7479838999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3194818887/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3319017787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4777041879/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1111884461/2500000000) := imul_px (-4777041879/10000000000) (-1111884461/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (949825117/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (824349841/2000000000) := imul_nn (949825117/2500000000) (824349841/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (5222958121/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1388115539/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (949825117/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (824349841/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (279640222651199154531/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1120976739029433812643/47104000000000000000) := imul_nn (279640222651199154531/11776000000000000000) (1120976739029433812643/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5134943/1048576) (5189025/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5041/1024) (27041/1048576) (by norm_num) hx3
  have hc3r : (229529447/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (468263139/2000000000) := cos_encl2 _ (5041/1024) (isub (229529447/1250000000) (468263139/2000000000) (imul_nn (2088428299/10000000000) (522280743/2500000000) pt45.1 hd3.1 (by norm_num)) (imul_nx (-252192723/10000000000) (252192723/10000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2458304687/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944443409/2000000000) := sin_encl2 _ (5041/1024) (iadd (-2458304687/2500000000) (-1944443409/2000000000) (imul_py (-9779343803/10000000000) (-977609199/1000000000) pt45.2 hd3.1 (by norm_num)) (imul_px (-10774989/2000000000) (10774989/2000000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (229529447/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (468263139/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2458304687/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1944443409/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (402770193/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (550058993/5000000000) := imul_nn (402770193/5000000000) (550058993/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-577543901/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-85301021/200000000) := imul_px (-577543901/1250000000) (-85301021/200000000) hp3 hs3 (by norm_num)
  have hS3 : (6028498507/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3326290071/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-41052537/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-28660369/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (352866673532039009841/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70725757771505785923/2355200000000000000) := imul_nn (352866673532039009841/11776000000000000000) (70725757771505785923/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5066883/1048576) (5135229/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9963/2048) (34173/1048576) (by norm_num) hx4
  have hc4r : (1194753701/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (919903773/5000000000) := cos_encl2 _ (9963/2048) (isub (1194753701/10000000000) (919903773/5000000000) (imul_nn (1516877639/10000000000) (189710451/1250000000) pt48.1 hd4.1 (by norm_num)) (imul_nx (-161061969/5000000000) (161061969/5000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1986724413/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2457362679/2500000000) := sin_encl2 _ (9963/2048) (iadd (-1986724413/2000000000) (-2457362679/2500000000) (imul_py (-9884160889/10000000000) (-2469727973/2500000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-6182647/1250000000) (6182647/1250000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1194753701/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (919903773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1986724413/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2457362679/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (105602259/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (5541743/78125000) := imul_nn (105602259/2500000000) (5541743/78125000) hp4 hc4 (by norm_num)
  have hi4 : (-957484157/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-434404263/1250000000) := imul_px (-957484157/2500000000) (-434404263/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (6450907543/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3680961623/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-581373421/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-3618535949/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (819331043023564223193/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (164220124001842909143/4710400000000000000) := imul_nn (819331043023564223193/23552000000000000000) (164220124001842909143/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (27623/8192) (28241/8192) hx5r (by norm_num)
  have hd5 := dtrig _ (6983/2048) (309/8192) (by norm_num) hx5
  have hc5r : (-2435683837/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-190721091/200000000) := cos_encl2 _ (6983/2048) (isub (-2435683837/2500000000) (-190721091/200000000) (imul_py (-9642824849/10000000000) (-9635965049/10000000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-99910499/10000000000) (99910499/10000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3012484603/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2283150869/10000000000) := sin_encl2 _ (6983/2048) (iadd (-3012484603/10000000000) (-2283150869/10000000000) (imul_py (-1324379943/5000000000) (-1323437793/5000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-363724717/10000000000) (363724717/10000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2435683837/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-190721091/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3012484603/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2283150869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-805525457/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2851943861/10000000000) := imul_px (-805525457/2500000000) (-2851943861/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-996284083/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-682820979/10000000000) := imul_px (-996284083/10000000000) (-682820979/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (645761143/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (901995877/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-5647271451/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-33604351/78125000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (912147118834673531559/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (365646863348807726673/9420800000000000000) := imul_nn (912147118834673531559/23552000000000000000) (365646863348807726673/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (539985/524288) (583855/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2195/2048) (21935/524288) (by norm_num) hx6
  have hc6r : (220704929/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1030600147/2000000000) := cos_encl2 _ (2195/2048) (isub (220704929/500000000) (1030600147/2000000000) (imul_nn (1195363867/2500000000) (4785643847/10000000000) pt54.1 hd6.1 (by norm_num)) (imul_px (-45919611/1250000000) (45919611/1250000000) pt54.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8572619663/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8980744937/10000000000) := sin_encl2 _ (2195/2048) (iadd (8572619663/10000000000) (8980744937/10000000000) (imul_nn (4386419979/5000000000) (4390262321/5000000000) pt54.2 hd6.1 (by norm_num)) (imul_px (-40044059/2000000000) (40044059/2000000000) pt54.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (220704929/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1030600147/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8572619663/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8980744937/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (575702783/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (375855993/2500000000) := imul_nn (575702783/5000000000) (375855993/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (55903611/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2620195089/10000000000) := imul_nn (55903611/250000000) (2620195089/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4380211281/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6013403357/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3411127011/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1681161839/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (990621992770454206941/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (496380760490135286207/11776000000000000000) := imul_nn (990621992770454206941/23552000000000000000) (496380760490135286207/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2286765/524288) (2334547/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4513/1024) (23891/524288) (by norm_num) hx7
  have hc7r : (-3439112127/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1283365177/5000000000) := cos_encl2 _ (4513/1024) (isub (-3439112127/10000000000) (-1283365177/5000000000) (imul_py (-3004480931/10000000000) (-60027231/200000000) pt57.1 hd7.1 (by norm_num)) (imul_nx (-108657799/2500000000) (108657799/2500000000) pt57.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9674891259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9391169343/10000000000) := sin_encl2 _ (4513/1024) (iadd (-9674891259/10000000000) (-9391169343/10000000000) (imul_py (-9537981671/10000000000) (-9528078931/10000000000) pt57.2 hd7.1 (by norm_num)) (imul_nx (-34227397/2500000000) (34227397/2500000000) pt57.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3439112127/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1283365177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9674891259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9391169343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-22562213/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-298212913/5000000000) := imul_px (-22562213/250000000) (-298212913/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-101555029/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1091103303/5000000000) := imul_px (-101555029/400000000) (-1091103303/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3477722761/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5416977531/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-371875171/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-772673689/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (1058600020596353242179/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2121772733144721559539/47104000000000000000) := imul_nn (1058600020596353242179/23552000000000000000) (2121772733144721559539/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1011927/1048576) (1113897/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (519/512) (50985/1048576) (by norm_num) hx8
  have hc8r : (4868523921/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2850089693/5000000000) := cos_encl2 _ (519/512) (isub (4868523921/10000000000) (2850089693/5000000000) (imul_nn (1320306621/2500000000) (5287476823/10000000000) pt60.1 hd8.1 (by norm_num)) (imul_px (-412702563/10000000000) (412702563/10000000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (8220663703/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2186221003/2500000000) := sin_encl2 _ (519/512) (iadd (8220663703/10000000000) (2186221003/2500000000) (imul_nn (8477757139/10000000000) (530486911/625000000) pt60.2 hd8.1 (by norm_num)) (imul_px (-64273359/2500000000) (64273359/2500000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (4868523921/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2850089693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (8220663703/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2186221003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (25587011/250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (341157137/2500000000) := imul_nn (25587011/250000000) (341157137/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (864090291/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (523383457/2500000000) := imul_nn (864090291/5000000000) (523383457/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (4501203201/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6781606079/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2110911077/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1769834617/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (279640222651317260859/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2241953478057962568627/47104000000000000000) := imul_nn (279640222651317260859/5888000000000000000) (2241953478057962568627/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3681017/1048576) (3789063/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7295/2048) (54023/1048576) (by norm_num) hx9
  have hc9r : (-291858017/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8906787093/10000000000) := cos_encl2 _ (7295/2048) (isub (-291858017/312500000) (-8906787093/10000000000) (imul_py (-456458991/500000000) (-9117063817/10000000000) pt63.1 hd9.1 (by norm_num)) (imul_nx (-52569181/2500000000) (52569181/2500000000) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4551769129/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3605675327/10000000000) := sin_encl2 _ (7295/2048) (iadd (-4551769129/10000000000) (-3605675327/10000000000) (imul_py (-4081430611/10000000000) (-815202769/2000000000) pt63.2 hd9.1 (by norm_num)) (imul_nx (-235169259/5000000000) (235169259/5000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-291858017/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8906787093/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4551769129/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3605675327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-206195979/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-26782977/156250000) := imul_px (-206195979/1000000000) (-26782977/156250000) hp9 hc9 (by norm_num)
  have hi9 : (-62808559/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-346955977/5000000000) := imul_px (-62808559/625000000) (-346955977/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2439243411/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5067495551/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2613379549/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2463746571/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (117219771655583944569/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51075191689848607671/1024000000000000000) := imul_nn (117219771655583944569/2355200000000000000) (51075191689848607671/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3034747/524288) (3091333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11965/2048) (28293/524288) (by norm_num) hx10
  have hc10r : (4400107233/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (579623429/625000000) := cos_encl2 _ (11965/2048) (isub (4400107233/5000000000) (579623429/625000000) (imul_nn (451525523/500000000) (904367887/1000000000) pt66.1 hd10.1 (by norm_num)) (imul_nx (-115147997/5000000000) (115147997/5000000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-4755575703/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-471660561/1250000000) := sin_encl2 _ (11965/2048) (iadd (-4755575703/10000000000) (-471660561/1250000000) (imul_py (-853507411/2000000000) (-33291587/78125000) pt66.2 hd10.1 (by norm_num)) (imul_px (-61004831/1250000000) (61004831/1250000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4400107233/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (579623429/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-4755575703/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-471660561/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (782461281/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (380887089/2000000000) := imul_nn (782461281/5000000000) (380887089/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-48828507/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-335497393/5000000000) := imul_px (-48828507/500000000) (-335497393/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (4004165973/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1742982749/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3101664619/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-3134741357/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (610359063790222451643/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2446709226867637596891/47104000000000000000) := imul_nn (610359063790222451643/11776000000000000000) (2446709226867637596891/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (410243/262144) (439677/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (415/256) (14717/262144) (by norm_num) hx11
  have hc11r : (-531730599/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (58729131/10000000000) := cos_encl2 _ (415/256) (isub (-531730599/5000000000) (58729131/10000000000) (imul_py (-251381093/5000000000) (-501969881/10000000000) pt69.1 hd11.1 (by norm_num)) (imul_px (-140174753/2500000000) (140174753/2500000000) pt69.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2485847229/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2003115807/2000000000) := sin_encl2 _ (415/256) (iadd (2485847229/2500000000) (2003115807/2000000000) (imul_nn (4985807219/5000000000) (9987353513/10000000000) pt69.2 hd11.1 (by norm_num)) (imul_nx (-14112761/5000000000) (14112761/5000000000) pt69.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-531730599/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (58729131/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2485847229/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2003115807/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-204533531/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (5647633/5000000000) := imul_px (-204533531/10000000000) (5647633/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (823113177/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (963138919/5000000000) := imul_nn (823113177/5000000000) (963138919/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1899816221/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3491613131/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1139275721/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1208463519/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (1265013792366948244977/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2535491894458645494801/47104000000000000000) := imul_nn (1265013792366948244977/23552000000000000000) (2535491894458645494801/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3613137/1048576) (3735087/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (897/256) (60975/1048576) (by norm_num) hx12
  have hc12r : (-4778450029/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9128876277/10000000000) := cos_encl2 _ (897/256) (isub (-4778450029/5000000000) (-9128876277/10000000000) (imul_py (-9350792993/10000000000) (-4667491671/5000000000) pt72.1 hd12.1 (by norm_num)) (imul_nx (-41221413/2000000000) (41221413/2000000000) pt72.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4088137099/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2994641829/10000000000) := sin_encl2 _ (897/256) (iadd (-4088137099/10000000000) (-2994641829/10000000000) (imul_py (-3544385761/10000000000) (-3538393167/10000000000) pt72.2 hd12.1 (by norm_num)) (imul_nx (-271875669/5000000000) (271875669/5000000000) pt72.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4778450029/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9128876277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4088137099/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2994641829/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-865665873/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-707947293/5000000000) := imul_px (-865665873/5000000000) (-707947293/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-740608513/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-3715767/80000000) := imul_px (-740608513/10000000000) (-3715767/80000000) hp12 hs12 (by norm_num)
  have hS12 : (258537587/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1391832919/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5297711397/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-836467197/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (1305761853946684278321/23552000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (261716403153229268751/4710400000000000000) := imul_nn (1305761853946684278321/23552000000000000000) (261716403153229268751/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1356793/262144) (1388295/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (10723/2048) (15751/262144) (by norm_num) hx13
  have hc13r : (279331083/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (689889669/1250000000) := cos_encl2 _ (10723/2048) (isub (279331083/625000000) (689889669/1250000000) (imul_nn (1247423923/2500000000) (1249679747/2500000000) pt75.1 hd13.1 (by norm_num)) (imul_nx (-130099591/2500000000) (130099591/2500000000) pt75.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8961343019/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2086252461/2500000000) := sin_encl2 _ (10723/2048) (iadd (-8961343019/10000000000) (-2086252461/2500000000) (imul_py (-1732198701/2000000000) (-4322679679/5000000000) pt75.2 hd13.1 (by norm_num)) (imul_px (-150174757/5000000000) (150174757/5000000000) pt75.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (279331083/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (689889669/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8961343019/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2086252461/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (163200443/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (473155501/5000000000) := imul_nn (163200443/2500000000) (473155501/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1536516973/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-243780479/2000000000) := imul_px (-1536516973/10000000000) (-243780479/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (680275617/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3256821339/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-683422837/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-2891836789/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-2035513337/10000000000) (-680275617/10000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-37010406531/2500000000) (-15626840403/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (2121605759/2500000000) (6151021513/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-5663628657/400000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-50885594203/10000000000) := iadd (-5663628657/400000000) (-50885594203/10000000000) (iadd (-150077139461/10000000000) (-63187637229/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14704230249/2500000000) (141097165889/10000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (722959197/10000000000) (1067848183/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (-19974720649/10000000000) (-3169146227/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (14505391153/2000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (160348927341/10000000000) := isub (14505391153/2000000000) (160348927341/10000000000) (isub (5668122463/1000000000) (35093551673/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-295722189/10000000000) (-163200443/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-33283709431/10000000000) (-26346705687/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-1678971581/500000000) (-2650990613/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (14110380149/10000000000) (20498791081/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (152362799/5000000000) (96032311/2000000000) hM hi13 (by norm_num)
  have hYI := isub (6815109297/5000000000) (20194065483/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4694675613257/10000000000) (-4673847255039/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (81056651239/10000000000) (54154477327/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-88852463673/2000000000) (-152554788507/5000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-4160463679/2500000000) (-1235001829/1250000000) hwi hi13 (by norm_num)
  have hZ := iadd (-460904173081/10000000000) (-157494795823/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1322848139/2500000000) (10249395541/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (569696361303/10000000000) (577075901/8000000) hw hi13 (by norm_num)
  have hZI := isub (-358026741847/5000000000) (-279723482881/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-131290277291/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-18057521221/5000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (57839836589/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (74973809773/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18057521221/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (18057521221/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (57839836589/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (11/16) (3/4) (1020357/47104) (2876631/16777216) (18057521221/5000000000) (57839836589/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1020357/47104) ≤ t) (h4 : t ≤ (255639/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1020357/47104) ≤ t ∧ t ≤ (255639/11776) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (353628788856826923999/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88597726045695521463/5888000000000000000) := imul_nn (353628788856826923999/23552000000000000000) (88597726045695521463/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (641843/262144) (650445/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (631/256) (4301/262144) (by norm_num) hx2
  have hc2r : (-7898879571/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7692328559/10000000000) := cos_encl2 _ (631/256) (isub (-7898879571/10000000000) (-7692328559/10000000000) (imul_py (-3898064363/5000000000) (-1948769851/2500000000) pt103.1 hd2.1 (by norm_num)) (imul_px (-20550169/2000000000) (20550169/2000000000) pt103.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (383366457/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6390528601/10000000000) := sin_encl2 _ (631/256) (iadd (383366457/625000000) (6390528601/10000000000) (imul_nn (6261774497/10000000000) (782827177/1250000000) pt103.2 hd2.1 (by norm_num)) (imul_nx (-25582237/2000000000) (25582237/2000000000) pt103.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7898879571/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7692328559/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (383366457/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6390528601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2452321943/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4573884863/10000000000) := imul_px (-2452321943/5000000000) (-4573884863/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1823608049/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3968064933/10000000000) := imul_nn (1823608049/5000000000) (3968064933/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2547678057/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5426115137/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1823608049/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3968064933/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (560488369513787871273/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280848146863054235361/11776000000000000000) := imul_nn (560488369513787871273/23552000000000000000) (280848146863054235361/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2594361/524288) (2621383/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10187/2048) (13511/524288) (by norm_num) hx3
  have hc3r : (467551209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2836466007/10000000000) := cos_encl2 _ (10187/2048) (isub (467551209/2000000000) (2836466007/10000000000) (imul_nn (2586681427/10000000000) (828013/3200000) pt104.1 hd3.1 (by norm_num)) (imul_nx (-124462691/5000000000) (124462691/5000000000) pt104.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1215764221/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4794771763/5000000000) := sin_encl2 _ (10187/2048) (iadd (-1215764221/1250000000) (-4794771763/5000000000) (imul_py (-9659432361/10000000000) (-9656224933/10000000000) pt104.2 hd3.1 (by norm_num)) (imul_px (-66681407/10000000000) (66681407/10000000000) pt104.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (467551209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2836466007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1215764221/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4794771763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1025553001/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (266555021/2000000000) := imul_nn (1025553001/10000000000) (266555021/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4570025609/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-841369669/2000000000) := imul_px (-4570025609/10000000000) (-841369669/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (1224181823/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3379445121/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-922809511/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-59695853/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (707257577714128314003/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (17719545209127753921/588800000000000000) := imul_nn (707257577714128314003/23552000000000000000) (17719545209127753921/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5134665/1048576) (5202615/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10095/2048) (33975/1048576) (by norm_num) hx4
  have hc4r : (1833601907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2467581677/10000000000) := cos_encl2 _ (10095/2048) (isub (1833601907/10000000000) (2467581677/10000000000) (imul_nn (537506801/2500000000) (107557819/500000000) pt105.1 hd4.1 (by norm_num)) (imul_nx (-316425297/10000000000) (316425297/10000000000) pt105.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9835585641/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-151422809/156250000) := sin_encl2 _ (10095/2048) (iadd (-9835585641/10000000000) (-151422809/156250000) (imul_py (-122073573/125000000) (-9760759577/10000000000) pt105.2 hd4.1 (by norm_num)) (imul_px (-69699801/10000000000) (69699801/10000000000) pt105.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1833601907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2467581677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9835585641/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-151422809/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (324137943/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (95138323/1000000000) := imul_nn (324137943/5000000000) (95138323/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1896069201/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3426305539/10000000000) := imul_px (-1896069201/5000000000) (-3426305539/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (6769185001/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (120473023/156250000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4714947913/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-3665088951/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1642201240016568980619/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41143509849696840861/1177600000000000000) := imul_nn (1642201240016568980619/47104000000000000000) (41143509849696840861/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3614655/1048576) (3693633/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7137/2048) (39489/1048576) (by norm_num) hx5
  have hc5r : (-954333971/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9283161017/10000000000) := cos_encl2 _ (7137/2048) (isub (-954333971/1000000000) (-9283161017/10000000000) (imul_py (-9416589131/10000000000) (-2352477899/2500000000) pt106.1 hd5.1 (by norm_num)) (imul_nx (-126750579/10000000000) (126750579/10000000000) pt106.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-372031243/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188042183/625000000) := sin_encl2 _ (7137/2048) (iadd (-372031243/1000000000) (-188042183/625000000) (imul_py (-134627481/400000000) (-3363300333/10000000000) pt106.2 hd5.1 (by norm_num)) (imul_nx (-70925081/2000000000) (70925081/2000000000) pt106.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-954333971/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9283161017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-372031243/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-188042183/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1578079011/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1388155549/5000000000) := imul_px (-1578079011/5000000000) (-1388155549/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-153796971/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-899803157/10000000000) := imul_px (-153796971/1250000000) (-899803157/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3613026979/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2466981187/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-5945323681/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1141223027/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1828234316742177502197/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (91608719790843654171/2355200000000000000) := imul_nn (1828234316742177502197/47104000000000000000) (91608719790843654171/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (291841/262144) (313855/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1183/1024) (11007/262144) (by norm_num) hx6
  have hc6r : (3648971533/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4420837677/10000000000) := cos_encl2 _ (1183/1024) (isub (3648971533/10000000000) (4420837677/10000000000) (imul_nn (1008281353/2500000000) (2018341899/5000000000) pt107.1 hd6.1 (by norm_num)) (imul_px (-384153879/10000000000) (384153879/10000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8971494933/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9318547503/10000000000) := sin_encl2 _ (1183/1024) (iadd (8971494933/10000000000) (9318547503/10000000000) (imul_nn (4570494359/5000000000) (4574526859/5000000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-33898757/2000000000) (33898757/2000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3648971533/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4420837677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8971494933/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9318547503/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (118978033/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (322452571/2500000000) := imul_nn (118978033/1250000000) (322452571/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (468037993/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2718751349/10000000000) := imul_nn (468037993/2000000000) (2718751349/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4564851243/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3111886329/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-901283429/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1846140759/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1985523041958678993303/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (124362631148644733589/2944000000000000000) := imul_nn (1985523041958678993303/47104000000000000000) (124362631148644733589/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2334369/524288) (2382175/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2303/512) (23903/524288) (by norm_num) hx7
  have hc7r : (-2572527013/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167935507/1000000000) := cos_encl2 _ (2303/512) (isub (-2572527013/10000000000) (-167935507/1000000000) (imul_py (-2127046347/10000000000) (-265604467/1250000000) pt108.1 hd7.1 (by norm_num)) (imul_nx (-222740333/5000000000) (222740333/5000000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9868140353/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-966403547/1000000000) := sin_encl2 _ (2303/512) (iadd (-9868140353/10000000000) (-966403547/1000000000) (imul_py (-9771165429/10000000000) (-4880505197/5000000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-24243731/2500000000) (24243731/2500000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2572527013/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-167935507/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9868140353/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-966403547/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-337540041/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-195114133/5000000000) := imul_px (-337540041/5000000000) (-195114133/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-5057789/19531250) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-280701493/1250000000) := imul_px (-5057789/19531250) (-280701493/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (3889771161/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (729193049/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1548680421/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4091752703/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2121772733142858387657/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (531586356273719369553/11776000000000000000) := imul_nn (2121772733142858387657/47104000000000000000) (531586356273719369553/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1113719/1048576) (1215881/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2275/2048) (51081/1048576) (by norm_num) hx8
  have hc8r : (3997305751/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4875609271/10000000000) := cos_encl2 _ (2275/2048) (isub (3997305751/10000000000) (4875609271/10000000000) (imul_nn (4433823891/10000000000) (4439091131/10000000000) pt109.1 hd8.1 (by norm_num)) (imul_px (-21825907/500000000) (21825907/500000000) pt109.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (873383703/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9176966877/10000000000) := sin_encl2 _ (2275/2048) (iadd (873383703/1000000000) (9176966877/10000000000) (imul_nn (8950085747/10000000000) (112008977/125000000) pt109.2 hd8.1 (by norm_num)) (imul_px (-216248717/10000000000) (216248717/10000000000) pt109.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3997305751/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4875609271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (873383703/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9176966877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (168065899/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (291806413/2500000000) := imul_nn (168065899/2000000000) (291806413/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (918030959/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (219697489/1000000000) := imul_nn (918030959/5000000000) (219697489/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (295631291/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1750192511/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2179329883/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1894777813/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (560488369514024594097/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (561696293725881718929/11776000000000000000) := imul_nn (560488369514024594097/11776000000000000000) (561696293725881718929/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3789047/1048576) (3897097/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3753/1024) (54025/1048576) (by norm_num) hx9
  have hc9r : (-4459279529/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2097994241/2500000000) := cos_encl2 _ (3753/1024) (isub (-4459279529/5000000000) (-2097994241/2500000000) (imul_py (-8661015771/10000000000) (-8649520251/10000000000) pt110.1 hd9.1 (by norm_num)) (imul_nx (-257543287/10000000000) (257543287/10000000000) pt110.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5444915471/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2272905369/5000000000) := sin_encl2 _ (3753/1024) (iadd (-5444915471/10000000000) (-2272905369/5000000000) (imul_py (-624835051/1250000000) (-4992045801/10000000000) pt110.2 hd9.1 (by norm_num)) (imul_nx (-446235063/10000000000) (446235063/10000000000) pt110.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4459279529/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2097994241/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5444915471/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2272905369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1969034287/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-403758839/2500000000) := imul_px (-1969034287/10000000000) (-403758839/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-601062637/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-437420473/5000000000) := imul_px (-601062637/5000000000) (-437420473/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2761066369/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (168304209/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-69509813/125000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2769618759/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (234945881773117074027/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (12796316317133325117/256000000000000000) := imul_nn (234945881773117074027/4710400000000000000) (12796316317133325117/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6182209/1048576) (6295231/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12185/2048) (56511/1048576) (by norm_num) hx10
  have hc10r : (2314740923/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9625504263/10000000000) := cos_encl2 _ (12185/2048) (isub (2314740923/2500000000) (9625504263/10000000000) (imul_nn (1887074567/2000000000) (118113689/125000000) pt111.1 hd10.1 (by norm_num)) (imul_nx (-176409143/10000000000) (176409143/10000000000) pt111.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3782557507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2759322033/10000000000) := sin_encl2 _ (12185/2048) (iadd (-3782557507/10000000000) (-2759322033/10000000000) (imul_py (-3273316579/10000000000) (-3268562961/10000000000) pt111.2 hd10.1 (by norm_num)) (imul_px (-15913779/312500000) (15913779/312500000) pt111.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2314740923/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9625504263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3782557507/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2759322033/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (411625229/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1976622943/10000000000) := imul_nn (411625229/2500000000) (1976622943/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-776758261/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-245342049/5000000000) := imul_px (-776758261/10000000000) (-245342049/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (881513457/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7362357631/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6337543301/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-3260302857/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1223354613432885681969/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (612995549643130794057/11776000000000000000) := imul_nn (1223354613432885681969/23552000000000000000) (612995549643130794057/11776000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (879345/524288) (938255/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1775/1024) (29455/524288) (by norm_num) hx11
  have hc11r : (-1086632157/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-530955827/5000000000) := cos_encl2 _ (1775/1024) (isub (-1086632157/5000000000) (-530955827/5000000000) (imul_py (-1618865391/10000000000) (-1616310577/10000000000) pt112.1 hd11.1 (by norm_num)) (imul_px (-554398923/10000000000) (554398923/10000000000) pt112.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1952314209/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9959043183/10000000000) := sin_encl2 _ (1775/1024) (iadd (1952314209/2000000000) (9959043183/10000000000) (imul_nn (9621602/9765625) (493404689/500000000) pt112.2 hd11.1 (by norm_num)) (imul_nx (-90949403/10000000000) (90949403/10000000000) pt112.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1086632157/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-530955827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1952314209/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9959043183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-104494979/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-87904987/5000000000) := imul_px (-104494979/2500000000) (-87904987/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1616124607/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (957702201/5000000000) := imul_nn (1616124607/10000000000) (957702201/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3989587369/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7186547657/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2360709347/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-268979691/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (2535491894456778241491/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (635239051045382817627/11776000000000000000) := imul_nn (2535491894456778241491/47104000000000000000) (635239051045382817627/11776000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (1867535/524288) (1928433/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3707/1024) (30449/524288) (by norm_num) hx12
  have hc12r : (-2286044861/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8594356191/10000000000) := cos_encl2 _ (3707/1024) (isub (-2286044861/2500000000) (-8594356191/10000000000) (imul_py (-4438376483/5000000000) (-8861782669/10000000000) pt113.1 hd12.1 (by norm_num)) (imul_nx (-133713239/5000000000) (133713239/5000000000) pt113.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-640029169/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1020349963/2500000000) := sin_encl2 _ (3707/1024) (iadd (-640029169/1250000000) (-1020349963/2500000000) (imul_py (-184187977/400000000) (-4596933779/10000000000) pt113.2 hd12.1 (by norm_num)) (imul_nx (-515533927/10000000000) (515533927/10000000000) pt113.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2286044861/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8594356191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-640029169/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1020349963/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-828281559/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-41655943/312500000) := imul_px (-828281559/5000000000) (-41655943/312500000) hp12 hc12 (by norm_num)
  have hi12 : (-927583473/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-633027743/10000000000) := imul_px (-927583473/10000000000) (-633027743/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (2333024251/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (5853557481/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5649002167/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-988963099/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1829236713/10000000000) (-291628031/5000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-2452624431/200000000) (-42845423777/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-2484844677/1250000000) (-124967829/78125000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-144339215679/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-59424561951/10000000000) := iadd (-144339215679/10000000000) (-59424561951/10000000000) (iadd (-124460458263/10000000000) (-43428679839/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (50537483561/10000000000) (127071805443/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (494481549/10000000000) (882656589/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (-2782750419/2500000000) (-1899083229/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (56368503299/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (13770832557/1000000000) := isub (56368503299/10000000000) (13770832557/1000000000) (isub (48772170383/10000000000) (63288661947/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (41655943/1250000000) (20707039/400000000) hM hr12 (by norm_num)
  have u2 := imul_px (-20136422509/10000000000) (-6856257311/5000000000) hT hi12 (by norm_num)
  have hY := iadd (-3960634993/2000000000) (-13194838647/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4495182351/1250000000) (-5774990901/2000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (31651387/2000000000) (72467459/2500000000) hM hi12 (by norm_num)
  have hYI := isub (-9062832161/2500000000) (-362915143/125000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2357461279633/5000000000) (-586756326657/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (8123171599/1000000000) (108542374321/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (625712335311/10000000000) (781056681591/10000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-2013642251/2000000000) (-5142192983/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (76955515507/1250000000) (24247327769/312500000) g1 g2 (by norm_num)
  have g3 := imul_px (-3596145881/2000000000) (-10828107939/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (297146426523/10000000000) (218674212123/5000000000) hw hi12 (by norm_num)
  have hZI := isub (-455329153651/10000000000) (-153987267231/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-133466489939/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-2758417463/625000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (67723101007/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (19211909731/1250000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2758417463/625000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (2758417463/625000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (67723101007/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (11/16) (3/4) (255639/11776) (3039367/16777216) (2758417463/625000000) (67723101007/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (255639/11776) ≤ t) (h4 : t ≤ (2047311/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (255639/11776) ≤ t ∧ t ≤ (2047311/94208) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp116 rp117 h1 h2
  have hx2r : (88597726045462889973/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (709543923690590808687/47104000000000000000) := imul_nn (88597726045462889973/5888000000000000000) (709543923690590808687/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2601055/1048576) (2618273/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5097/2048) (8609/1048576) (by norm_num) hx2
  have hc2r : (-199839809/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7893582171/10000000000) := cos_encl2 _ (5097/2048) (isub (-199839809/250000000) (-7893582171/10000000000) (imul_py (-1985930283/2500000000) (-7943453399/10000000000) pt115.1 hd2.1 (by norm_num)) (imul_px (-12467807/2500000000) (12467807/2500000000) pt115.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3004445103/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6139533729/10000000000) := sin_encl2 _ (5097/2048) (iadd (3004445103/5000000000) (6139533729/10000000000) (imul_nn (1518527401/2500000000) (6074314331/10000000000) pt115.2 hd2.1 (by norm_num)) (imul_nx (-32609699/5000000000) (32609699/5000000000) pt115.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-199839809/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7893582171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3004445103/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6139533729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5652324697/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1092400401/2000000000) := imul_px (-5652324697/10000000000) (-1092400401/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4157880369/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4341306957/10000000000) := imul_nn (4157880369/10000000000) (4341306957/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4347675303/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (907599599/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4157880369/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4341306957/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp119 rp120 h1 h2
  have hx3r : (140424073431294358371/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2249201023327217011689/94208000000000000000) := imul_nn (140424073431294358371/5888000000000000000) (2249201023327217011689/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5242501/1048576) (5269883/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5133/1024) (13691/1048576) (by norm_num) hx3
  have hc3r : (17707201/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3082852551/10000000000) := cos_encl2 _ (5133/1024) (isub (17707201/62500000) (3082852551/10000000000) (imul_nn (73946907/250000000) (2958128431/10000000000) pt118.1 hd3.1 (by norm_num)) (imul_nx (-3118103/250000000) (3118103/250000000) pt118.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9591082729/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9513021363/10000000000) := sin_encl2 _ (5133/1024) (iadd (-9591082729/10000000000) (-9513021363/10000000000) (imul_py (-955245917/1000000000) (-4775822461/5000000000) pt118.2 hd3.1 (by norm_num)) (imul_px (-38623559/10000000000) (38623559/10000000000) pt118.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (17707201/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3082852551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9591082729/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9513021363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (790258417/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (177988627/1000000000) := imul_nn (790258417/5000000000) (177988627/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1384353953/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5306983021/10000000000) := imul_px (-1384353953/2500000000) (-5306983021/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (5928192137/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1263576853/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1379535443/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-30177377/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp122 rp123 h1 h2
  have hx4r : (177195452091044652081/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (141908784738027261129/4710400000000000000) := imul_nn (177195452091044652081/5888000000000000000) (141908784738027261129/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2601055/524288) (2618273/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (5097/1024) (8609/524288) (by norm_num) hx4
  have hc4r : (2461722547/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2779006333/10000000000) := cos_encl2 _ (5097/1024) (isub (2461722547/10000000000) (2779006333/10000000000) (imul_nn (655046949/2500000000) (655135271/2500000000) pt121.1 hd4.1 (by norm_num)) (imul_nx (-158465249/10000000000) (158465249/10000000000) pt121.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4846781031/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200775069/1250000000) := sin_encl2 _ (5097/1024) (iadd (-4846781031/5000000000) (-1200775069/1250000000) (imul_py (-4825265911/5000000000) (-1206153849/1250000000) pt121.2 hd4.1 (by norm_num)) (imul_px (-268939/62500000) (268939/62500000) pt121.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2461722547/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2779006333/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4846781031/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1200775069/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (58933821/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (694751749/5000000000) := imul_nn (58933821/500000000) (694751749/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4846782187/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2299731563/5000000000) := imul_px (-4846782187/10000000000) (-2299731563/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (7106868557/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7707387763/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-622631763/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-556513919/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp125 rp126 h1 h2
  have hx5r : (411435098496502378713/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (329501994194519181189/9420800000000000000) := imul_nn (411435098496502378713/11776000000000000000) (329501994194519181189/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1846811/524288) (1866725/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7253/2048) (9957/524288) (by norm_num) hx5
  have hc5r : (-1160612031/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9135353671/10000000000) := cos_encl2 _ (7253/2048) (isub (-1160612031/1250000000) (-9135353671/10000000000) (imul_py (-9210955503/10000000000) (-575580901/625000000) pt124.1 hd5.1 (by norm_num)) (imul_nx (-14788149/2000000000) (14788149/2000000000) pt124.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-203414779/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3717734279/10000000000) := sin_encl2 _ (7253/2048) (iadd (-203414779/500000000) (-3717734279/10000000000) (imul_py (-3893365991/10000000000) (-973165967/2500000000) pt124.2 hd5.1 (by norm_num)) (imul_nx (-174929589/10000000000) (174929589/10000000000) pt124.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1160612031/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9135353671/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-203414779/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3717734279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2076166723/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3885056843/10000000000) := imul_px (-2076166723/5000000000) (-3885056843/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-9096989/50000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-197633413/1250000000) := imul_px (-9096989/50000000) (-197633413/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (2954535111/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (95558273/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-804571543/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3573103247/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp128 rp129 h1 h2
  have hx6r : (458043598953751985319/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (733657774141316123379/18841600000000000000) := imul_nn (458043598953751985319/11776000000000000000) (733657774141316123379/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (627703/524288) (649737/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2495/2048) (11017/524288) (by norm_num) hx6
  have hc6r : (650960917/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3649986019/10000000000) := cos_encl2 _ (2495/2048) (isub (650960917/2000000000) (3649986019/10000000000) (imul_nn (431501769/1250000000) (863194113/2500000000) pt127.1 hd6.1 (by norm_num)) (imul_px (-197209567/10000000000) (197209567/10000000000) pt127.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9310379751/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728779969/5000000000) := sin_encl2 _ (2495/2048) (iadd (9310379751/10000000000) (4728779969/5000000000) (imul_nn (117286673/125000000) (9385005849/10000000000) pt127.2 hd6.1 (by norm_num)) (imul_px (-72554089/10000000000) (72554089/10000000000) pt127.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (650960917/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3649986019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9310379751/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728779969/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1256411533/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (745050521/5000000000) := imul_nn (1256411533/10000000000) (745050521/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (449246191/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (772206789/2000000000) := imul_nn (449246191/1250000000) (772206789/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1052736661/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2656215981/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2225872951/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3285172549/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp131 rp132 h1 h2
  have hx7r : (497450524594112393181/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (995970813293601516861/23552000000000000000) := imul_nn (497450524594112393181/11776000000000000000) (995970813293601516861/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (297771/65536) (300757/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (1169/256) (1493/65536) (by norm_num) hx7
  have hc7r : (-1680038339/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1228879733/10000000000) := cos_encl2 _ (1169/256) (isub (-1680038339/10000000000) (-1228879733/10000000000) (imul_py (-727323887/5000000000) (-727135149/5000000000) pt130.1 hd7.1 (by norm_num)) (imul_nx (-45078113/2000000000) (45078113/2000000000) pt130.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9926773183/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4928964041/5000000000) := sin_encl2 _ (1169/256) (iadd (-9926773183/10000000000) (-4928964041/5000000000) (imul_py (-989363431/1000000000) (-1978213391/2000000000) pt130.2 hd7.1 (by norm_num)) (imul_nx (-33138873/10000000000) (33138873/10000000000) pt130.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1680038339/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1228879733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9926773183/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4928964041/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-317497523/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-437069837/10000000000) := imul_px (-317497523/5000000000) (-437069837/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3751969013/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1753061309/5000000000) := imul_px (-3751969013/10000000000) (-1753061309/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1787975799/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (39002897/80000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1640742983/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-6791295167/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp134 rp135 h1 h2
  have hx8r : (531586356273252572739/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4257263542139910875097/94208000000000000000) := imul_nn (531586356273252572739/11776000000000000000) (4257263542139910875097/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1215511/1048576) (1266665/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (303/256) (25577/1048576) (by norm_num) hx8
  have hc8r : (3549008833/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (400185923/1000000000) := cos_encl2 _ (303/256) (isub (3549008833/10000000000) (400185923/1000000000) (imul_nn (1887436187/5000000000) (3775995689/10000000000) pt133.1 hd8.1 (by norm_num)) (imul_px (-225863541/10000000000) (225863541/10000000000) pt133.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1832966131/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1870358889/2000000000) := sin_encl2 _ (303/256) (iadd (1832966131/2000000000) (1870358889/2000000000) (imul_nn (4628467613/5000000000) (4629844937/5000000000) pt133.2 hd8.1 (by norm_num)) (imul_px (-92104571/10000000000) (92104571/10000000000) pt133.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3549008833/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (400185923/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1832966131/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1870358889/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (14697733/125000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (88429467/625000000) := imul_nn (14697733/125000000) (88429467/625000000) hp8 hc8 (by norm_num)
  have hi8 : (3036391067/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (826589993/2500000000) := imul_nn (3036391067/10000000000) (826589993/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (2375885119/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6290233597/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-645915481/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-696987039/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp137 rp138 h1 h2
  have hx9r : (140424073431353666619/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4498402046652618058521/94208000000000000000) := imul_nn (140424073431353666619/2944000000000000000) (4498402046652618058521/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3896513/1048576) (3950399/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7663/2048) (26943/1048576) (by norm_num) hx9
  have hc9r : (-839786101/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1013115429/1250000000) := cos_encl2 _ (7663/2048) (isub (-839786101/1000000000) (-1013115429/1250000000) (imul_py (-8252754391/10000000000) (-8250030051/10000000000) pt136.1 hd9.1 (by norm_num)) (imul_nx (-145106619/10000000000) (145106619/10000000000) pt136.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2929678743/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-679173339/1250000000) := sin_encl2 _ (7663/2048) (iadd (-2929678743/5000000000) (-679173339/1250000000) (imul_py (-5647304223/10000000000) (-225817599/400000000) pt136.2 hd9.1 (by norm_num)) (imul_nx (-212053263/10000000000) (212053263/10000000000) pt136.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-839786101/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1013115429/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2929678743/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-679173339/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2799288339/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1261180767/5000000000) := imul_px (-2799288339/10000000000) (-1261180767/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-976560047/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1690943259/10000000000) := imul_px (-976560047/5000000000) (-1690943259/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1952481899/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3767872063/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3560221971/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2587939227/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp140 rp141 h1 h2
  have hx10r : (58863055058766564729/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (102480604115751293733/2048000000000000000) := imul_nn (58863055058766564729/1177600000000000000) (102480604115751293733/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6294925/1048576) (6351475/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (6175/1024) (28275/1048576) (by norm_num) hx10
  have hc10r : (4805442903/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4874676197/5000000000) := cos_encl2 _ (6175/1024) (isub (4805442903/5000000000) (4874676197/5000000000) (imul_nn (967835913/1000000000) (968187907/1000000000) pt139.1 hd10.1 (by norm_num)) (imul_nx (-16868331/2500000000) (16868331/2500000000) pt139.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-276331577/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2240259579/10000000000) := sin_encl2 _ (6175/1024) (iadd (-276331577/1000000000) (-2240259579/10000000000) (imul_py (-625560633/2500000000) (-2501332817/10000000000) pt139.2 hd10.1 (by norm_num)) (imul_px (-130536619/5000000000) (130536619/5000000000) pt139.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4805442903/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4874676197/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-276331577/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2240259579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2828219797/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (38537717/125000000) := imul_nn (2828219797/10000000000) (38537717/125000000) hp10 hc10 (by norm_num)
  have hi10 : (-873837579/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-659246881/10000000000) := imul_px (-873837579/10000000000) (-659246881/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4668654/9765625) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6850889423/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7994281521/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1167025067/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp143 rp144 h1 h2
  have hx11r : (306497774821331615163/5888000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4909237368849931931793/94208000000000000000) := imul_nn (306497774821331615163/5888000000000000000) (4909237368849931931793/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1876071/1048576) (1935257/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1861/1024) (29593/1048576) (by norm_num) hx11
  have hc11r : (-339329413/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2166295161/10000000000) := cos_encl2 _ (1861/1024) (isub (-339329413/1250000000) (-2166295161/10000000000) (imul_py (-2440951279/10000000000) (-1219989593/5000000000) pt142.1 hd11.1 (by norm_num)) (imul_px (-10947361/400000000) (10947361/400000000) pt142.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9624762221/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1953280331/2000000000) := sin_encl2 _ (1861/1024) (iadd (9624762221/10000000000) (1953280331/2000000000) (imul_nn (4846825477/5000000000) (4848756461/5000000000) pt142.2 hd11.1 (by norm_num)) (imul_nx (-68888733/10000000000) (68888733/10000000000) pt142.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-339329413/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2166295161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9624762221/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1953280331/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-102311709/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-121201369/2000000000) := imul_px (-102311709/1250000000) (-121201369/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (107698561/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1472341043/5000000000) := imul_nn (107698561/400000000) (1472341043/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (495276003/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3122441289/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-662727187/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2890443249/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp146 rp147 h1 h2
  have hx12r : (635239051044914998257/11776000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5087376718085948316723/94208000000000000000) := imul_nn (635239051044914998257/11776000000000000000) (5087376718085948316723/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (964165/262144) (979387/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (949/256) (7611/262144) (by norm_num) hx12
  have hc12r : (-4299547613/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4142209887/5000000000) := cos_encl2 _ (949/256) (isub (-4299547613/5000000000) (-4142209887/5000000000) (imul_py (-4221768439/5000000000) (-4219989061/5000000000) pt145.1 hd12.1 (by norm_num)) (imul_nx (-38889587/2500000000) (38889587/2500000000) pt145.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-21886753/39062500) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555228489/5000000000) := sin_encl2 _ (949/256) (iadd (-21886753/39062500) (-2555228489/5000000000) (imul_py (-5357861981/10000000000) (-1071120753/2000000000) pt145.2 hd12.1 (by norm_num)) (imul_nx (-245146787/10000000000) (245146787/10000000000) pt145.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4299547613/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4142209887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-21886753/39062500) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2555228489/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-496469293/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2212823631/10000000000) := imul_px (-496469293/2000000000) (-2212823631/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-404362571/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-682518527/5000000000) := imul_px (-404362571/2500000000) (-682518527/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1479861559/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4032058947/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-345963389/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-4255480303/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp149 rp150 h1 h2
  have hx13r : (655701088791870067761/11776000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (525124903397576502573/9420800000000000000) := imul_nn (655701088791870067761/11776000000000000000) (525124903397576502573/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5678721/1048576) (5741951/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (11153/2048) (31615/1048576) (by norm_num) hx13
  have hc13r : (6467052867/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (6918067223/10000000000) := cos_encl2 _ (11153/2048) (isub (6467052867/10000000000) (6918067223/10000000000) (imul_nn (1338207747/2000000000) (1338816271/2000000000) pt148.1 hd13.1 (by norm_num)) (imul_nx (-55996467/2500000000) (55996467/2500000000) pt148.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1526155551/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3611871239/5000000000) := sin_encl2 _ (11153/2048) (iadd (-1526155551/2000000000) (-3611871239/5000000000) (imul_py (-3714474217/5000000000) (-7425571799/10000000000) pt148.2 hd13.1 (by norm_num)) (imul_px (-201829321/10000000000) (201829321/10000000000) pt148.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (6467052867/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (6918067223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1526155551/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3611871239/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (82773973/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1918727653/10000000000) := imul_nn (82773973/500000000) (1918727653/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-423279619/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-184918193/1000000000) := imul_px (-423279619/2000000000) (-184918193/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (3135341019/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (29753933/50000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-72285327/80000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-6104662233/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp152 rp153 h1 h2
  have hx14r : (8433074708565939381/147200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (675371387569221720909/11776000000000000000) := imul_nn (8433074708565939381/147200000000000000) (675371387569221720909/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (388545/524288) (420927/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (1581/2048) (16191/524288) (by norm_num) hx14
  have hc14r : (6946527023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (7380776971/10000000000) := cos_encl2 _ (1581/2048) (isub (6946527023/10000000000) (7380776971/10000000000) (imul_nn (1790485903/2500000000) (3582680191/5000000000) pt151.1 hd14.1 (by norm_num)) (imul_px (-215416589/10000000000) (215416589/10000000000) pt151.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1350178939/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1439356111/2000000000) := sin_encl2 _ (1581/2048) (iadd (1350178939/2000000000) (1439356111/2000000000) (imul_nn (6972174507/10000000000) (6975500743/10000000000) pt151.2 hd14.1 (by norm_num)) (imul_px (-55319953/2500000000) (55319953/2500000000) pt151.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6946527023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7380776971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1350178939/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1439356111/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (170957017/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1972596683/10000000000) := imul_nn (170957017/1000000000) (1972596683/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (1661424213/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (961710773/5000000000) := imul_nn (1661424213/10000000000) (961710773/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (4844911189/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7923383283/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3687120831/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-4181240687/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp155 rp156 h1 h2
  have hx15r : (692283245359327817169/11776000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21657113145588269349/368000000000000000) := imul_nn (692283245359327817169/11776000000000000000) (21657113145588269349/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (2347573/1048576) (2414027/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (2325/1024) (33227/1048576) (by norm_num) hx15
  have hc15r : (-668238999/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6194316633/10000000000) := cos_encl2 _ (2325/1024) (isub (-668238999/1000000000) (-6194316633/10000000000) (imul_py (-3219984963/5000000000) (-6436736697/10000000000) pt154.1 hd15.1 (by norm_num)) (imul_px (-7575627/312500000) (7575627/312500000) pt154.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (7442371271/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3927174143/5000000000) := sin_encl2 _ (2325/1024) (iadd (7442371271/10000000000) (3927174143/5000000000) (imul_nn (3823219671/5000000000) (1530056043/2000000000) pt154.2 hd15.1 (by norm_num)) (imul_nx (-204068071/10000000000) (204068071/10000000000) pt154.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-668238999/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6194316633/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (7442371271/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (3927174143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-345077331/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1469584823/10000000000) := imul_px (-345077331/2000000000) (-1469584823/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (882841201/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2027985157/10000000000) := imul_nn (882841201/5000000000) (2027985157/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1559762267/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (322689923/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-280427963/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-215325553/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-322689923/1000000000) (-11698217/80000000) hM hS15 (by norm_num)
  have e2 := imul_px (-30471045631/2500000000) (-46743893549/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-1035231993/400000000) (-4408754469/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-150991881579/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-70249943019/10000000000) := iadd (-150991881579/10000000000) (-70249943019/10000000000) (iadd (-62555540877/5000000000) (-24103085337/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (33860059967/5000000000) (35063191499/2500000000) hT hS15 (by norm_num)
  have f2 := imul_nx (1009338529/10000000000) (280427963/1000000000) hM hI15 (by norm_num)
  have f3 := icmul (2648523603/1000000000) (6083955471/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (34496062949/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (112758191437/10000000000) := isub (34496062949/10000000000) (112758191437/10000000000) (isub (4057240019/625000000) (139243427467/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (137773577/2000000000) (53918333/625000000) hM hr15 (by norm_num)
  have u2 := imul_nn (38330272041/10000000000) (2754487623/625000000) hT hi15 (by norm_num)
  have hY := iadd (19509569963/5000000000) (702101489/156250000) u1 u2 (by norm_num)
  have v1 := imul_px (-37495786749/10000000000) (-3190244519/1000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-1013992579/10000000000) (-6621309/80000000) hM hi15 (by norm_num)
  have hYI := isub (-9167030781/2500000000) (-30888452611/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4725374877693/10000000000) (-942984511853/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (169779819/125000000) hT h2s (by norm_num)
  have g1 := imul_nx (692897863471/10000000000) (163061975077/2000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (0) (344310953/1250000000) hwi hi15 (by norm_num)
  have hZ := iadd (692897863471/10000000000) (818064363009/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-146467917/625000000) (0) hwi hr15 (by norm_num)
  have g4 := imul_py (-958299011323/10000000000) (-104063197371/1250000000) hw hi15 (by norm_num)
  have hZI := isub (103770261537/1250000000) (958299011323/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-169609696653/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-17042942193/2000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (54552300877/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (34104034099/2500000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17042942193/2000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (17042942193/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (54552300877/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (1/2) (17/32) (2047311/94208) (4331861/16777216) (17042942193/2000000000) (54552300877/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_H2_c5
end EM

#print axioms EM.RB2_H2_c5.tile0
#print axioms EM.RB2_H2_c5.tile1
#print axioms EM.RB2_H2_c5.tile2
#print axioms EM.RB2_H2_c5.tile3
#print axioms EM.RB2_H2_c5.tile4
#print axioms EM.RB2_H2_c5.tile5
#print axioms EM.RB2_H2_c5.tile6
#print axioms EM.RB2_H2_c5.tile7
