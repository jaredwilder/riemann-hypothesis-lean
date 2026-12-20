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
namespace RB2_H2_c6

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

theorem pt0 : ((-8040562809/10000000000) ≤ Real.cos (2565/1024) ∧ Real.cos (2565/1024) ≤ (-1005070351/1250000000)) ∧ ((743191489/1250000000) ≤ Real.sin (2565/1024) ∧ Real.sin (2565/1024) ≤ (5945531913/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3199691801/10000000000) ≤ Real.cos (5159/1024) ∧ Real.cos (5159/1024) ≤ (1599845901/5000000000)) ∧ ((-4737139759/5000000000) ≤ Real.sin (5159/1024) ∧ Real.sin (5159/1024) ≤ (-9474279517/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((733699551/2500000000) ≤ Real.cos (10261/2048) ∧ Real.cos (10261/2048) ≤ (586959641/2000000000)) ∧ ((-597478293/625000000) ≤ Real.sin (10261/2048) ∧ Real.sin (10261/2048) ≤ (-9559652687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9058099089/10000000000) ≤ Real.cos (3665/1024) ∧ Real.cos (3665/1024) ≤ (-566131193/625000000)) ∧ ((-423684327/1000000000) ≤ Real.sin (3665/1024) ∧ Real.sin (3665/1024) ≤ (-4236843269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((3060400461/10000000000) ≤ Real.cos (645/512) ∧ Real.cos (645/512) ≤ (1530200231/5000000000)) ∧ ((2380046599/2500000000) ≤ Real.sin (645/512) ∧ Real.sin (645/512) ≤ (9520186397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1004031139/10000000000) ≤ Real.cos (9445/2048) ∧ Real.cos (9445/2048) ≤ (-502015569/5000000000)) ∧ ((-4974734201/5000000000) ≤ Real.sin (9445/2048) ∧ Real.sin (9445/2048) ≤ (-9949468401/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((3324147129/10000000000) ≤ Real.cos (2523/2048) ∧ Real.cos (2523/2048) ≤ (332414713/1000000000)) ∧ ((2357833299/2500000000) ≤ Real.sin (2523/2048) ∧ Real.sin (2523/2048) ≤ (9431333197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-7952502503/10000000000) ≤ Real.cos (971/256) ∧ Real.cos (971/256) ≤ (-3976251251/5000000000)) ∧ ((-1212562641/2000000000) ≤ Real.sin (971/256) ∧ Real.sin (971/256) ≤ (-1515703301/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1225281269/1250000000) ≤ Real.cos (3115/512) ∧ Real.cos (3115/512) ≤ (9802250153/10000000000)) ∧ ((-989430639/5000000000) ≤ Real.sin (3115/512) ∧ Real.sin (3115/512) ≤ (-1978861277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2976694873/10000000000) ≤ Real.cos (959/512) ∧ Real.cos (959/512) ≤ (-372086859/1250000000)) ∧ ((4773344939/5000000000) ≤ Real.sin (959/512) ∧ Real.sin (959/512) ≤ (9546689879/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-507383827/625000000) ≤ Real.cos (7711/2048) ∧ Real.cos (7711/2048) ≤ (-8118141231/10000000000)) ∧ ((-2919579719/5000000000) ≤ Real.sin (7711/2048) ∧ Real.sin (7711/2048) ≤ (-5839159437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((1781122643/2500000000) ≤ Real.cos (11275/2048) ∧ Real.cos (11275/2048) ≤ (7124490573/10000000000)) ∧ ((-438577397/625000000) ≤ Real.sin (11275/2048) ∧ Real.sin (11275/2048) ≤ (-7017238351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 17 32 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 16 32 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1680729409/2500000000) ≤ Real.cos (1707/2048) ∧ Real.cos (1707/2048) ≤ (6722917637/10000000000)) ∧ ((3701431427/5000000000) ≤ Real.sin (1707/2048) ∧ Real.sin (1707/2048) ≤ (1480572571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 17 32 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 16 32 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1998467109/2500000000) ≤ Real.cos (2557/1024) ∧ Real.cos (2557/1024) ≤ (-1598773687/2000000000)) ∧ ((751020841/1250000000) ≤ Real.sin (2557/1024) ∧ Real.sin (2557/1024) ≤ (6008166729/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((384894781/1250000000) ≤ Real.cos (2573/512) ∧ Real.cos (2573/512) ≤ (3079158249/10000000000)) ∧ ((-1902827207/2000000000) ≤ Real.sin (2573/512) ∧ Real.sin (2573/512) ≤ (-4757068017/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((2780386513/10000000000) ≤ Real.cos (2557/512) ∧ Real.cos (2557/512) ≤ (1390193257/5000000000)) ∧ ((-9605698873/10000000000) ≤ Real.sin (2557/512) ∧ Real.sin (2557/512) ≤ (-1200712359/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4568566973/5000000000) ≤ Real.cos (7291/2048) ∧ Real.cos (7291/2048) ≤ (-1827426789/2000000000)) ∧ ((-507949051/1250000000) ≤ Real.sin (7291/2048) ∧ Real.sin (7291/2048) ≤ (-4063592407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((3254981439/10000000000) ≤ Real.cos (1269/1024) ∧ Real.cos (1269/1024) ≤ (10171817/31250000)) ∧ ((1181928349/1250000000) ≤ Real.sin (1269/1024) ∧ Real.sin (1269/1024) ≤ (9455426793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-1232079241/10000000000) ≤ Real.cos (4699/1024) ∧ Real.cos (4699/1024) ≤ (-30801981/250000000)) ∧ ((-9923808783/10000000000) ≤ Real.sin (4699/1024) ∧ Real.sin (4699/1024) ≤ (-4961904391/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((355339079/1000000000) ≤ Real.cos (2473/2048) ∧ Real.cos (2473/2048) ≤ (3553390791/10000000000)) ∧ ((1869474941/2000000000) ≤ Real.sin (2473/2048) ∧ Real.sin (2473/2048) ≤ (4673687353/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2025965323/2500000000) ≤ Real.cos (1929/512) ∧ Real.cos (1929/512) ≤ (-8103861291/10000000000)) ∧ ((-5858961697/10000000000) ≤ Real.sin (1929/512) ∧ Real.sin (1929/512) ≤ (-183092553/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((4872789367/5000000000) ≤ Real.cos (12405/2048) ∧ Real.cos (12405/2048) ≤ (1949115747/2000000000)) ∧ ((-2241360109/10000000000) ≤ Real.sin (12405/2048) ∧ Real.sin (12405/2048) ≤ (-560340027/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-677468143/2500000000) ≤ Real.cos (3779/2048) ∧ Real.cos (3779/2048) ≤ (-2709872571/10000000000)) ∧ ((2406457337/2500000000) ≤ Real.sin (3779/2048) ∧ Real.sin (3779/2048) ≤ (9625829349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-8285702207/10000000000) ≤ Real.cos (7651/2048) ∧ Real.cos (7651/2048) ≤ (-4142851103/5000000000)) ∧ ((-2799425787/5000000000) ≤ Real.sin (7651/2048) ∧ Real.sin (7651/2048) ≤ (-5598851573/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((3456175951/5000000000) ≤ Real.cos (5607/1024) ∧ Real.cos (5607/1024) ≤ (6912351903/10000000000)) ∧ ((-7226298581/10000000000) ≤ Real.sin (5607/1024) ∧ Real.sin (5607/1024) ≤ (-361314929/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 18 32 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 17 32 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((3473712933/5000000000) ≤ Real.cos (411/512) ∧ Real.cos (411/512) ≤ (6947425867/10000000000)) ∧ ((7192584641/10000000000) ≤ Real.sin (411/512) ∧ Real.sin (411/512) ≤ (3596292321/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 18 32 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 17 32 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-6679492631/10000000000) ≤ Real.cos (4715/2048) ∧ Real.cos (4715/2048) ≤ (-667949263/1000000000)) ∧ ((372103407/500000000) ≤ Real.sin (4715/2048) ∧ Real.sin (4715/2048) ≤ (7442068141/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 18 32 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 17 32 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-8456592419/10000000000) ≤ Real.cos (7587/2048) ∧ Real.cos (7587/2048) ≤ (-4228296209/5000000000)) ∧ ((-533723193/1000000000) ≤ Real.sin (7587/2048) ∧ Real.sin (7587/2048) ≤ (-5337231929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 18 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 17 32 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((609324261/2000000000) ≤ Real.cos (10285/2048) ∧ Real.cos (10285/2048) ≤ (1523310653/5000000000)) ∧ ((-9524604907/10000000000) ≤ Real.sin (10285/2048) ∧ Real.sin (10285/2048) ≤ (-4762302453/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 18 32 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 17 32 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((156221723/156250000) ≤ Real.cos (12829/2048) ∧ Real.cos (12829/2048) ≤ (9998190273/10000000000)) ∧ ((-190240033/10000000000) ≤ Real.sin (12829/2048) ∧ Real.sin (12829/2048) ≤ (-5945001/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 18 32 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 17 32 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-8138155383/10000000000) ≤ Real.cos (1291/512) ∧ Real.cos (1291/512) ≤ (-4069077691/5000000000)) ∧ ((5811232827/10000000000) ≤ Real.sin (1291/512) ∧ Real.sin (1291/512) ≤ (1452808207/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((3443777041/10000000000) ≤ Real.cos (10371/2048) ∧ Real.cos (10371/2048) ≤ (1721888521/5000000000)) ∧ ((-4694155933/5000000000) ≤ Real.sin (10371/2048) ∧ Real.sin (10371/2048) ≤ (-1877662373/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((3241295789/10000000000) ≤ Real.cos (10327/2048) ∧ Real.cos (10327/2048) ≤ (324129579/1000000000)) ∧ ((-1892025387/2000000000) ≤ Real.sin (10327/2048) ∧ Real.sin (10327/2048) ≤ (-4730063467/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-8894672303/10000000000) ≤ Real.cos (3703/1024) ∧ Real.cos (3703/1024) ≤ (-4447336151/5000000000)) ∧ ((-2284994783/5000000000) ≤ Real.sin (3703/1024) ∧ Real.sin (3703/1024) ≤ (-913997913/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((332255827/1250000000) ≤ Real.cos (1333/1024) ∧ Real.cos (1333/1024) ≤ (2658046617/10000000000)) ∧ ((9640269093/10000000000) ≤ Real.sin (1333/1024) ∧ Real.sin (1333/1024) ≤ (4820134547/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-275672233/5000000000) ≤ Real.cos (4769/1024) ∧ Real.cos (4769/1024) ≤ (-110268893/2000000000)) ∧ ((-2496197349/2500000000) ≤ Real.sin (4769/1024) ∧ Real.sin (4769/1024) ≤ (-1996957879/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((1429926939/5000000000) ≤ Real.cos (2623/2048) ∧ Real.cos (2623/2048) ≤ (2859853879/10000000000)) ∧ ((4791169893/5000000000) ≤ Real.sin (2623/2048) ∧ Real.sin (2623/2048) ≤ (9582339787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-305254061/400000000) ≤ Real.cos (7873/2048) ∧ Real.cos (7873/2048) ≤ (-1907837881/2500000000)) ∧ ((-323119459/500000000) ≤ Real.sin (7873/2048) ∧ Real.sin (7873/2048) ≤ (-6462389179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((1978869973/2000000000) ≤ Real.cos (6285/1024) ∧ Real.cos (6285/1024) ≤ (4947174933/5000000000)) ∧ ((-28995453/200000000) ≤ Real.sin (6285/1024) ∧ Real.sin (6285/1024) ≤ (-1449772649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-3507790563/10000000000) ≤ Real.cos (3951/2048) ∧ Real.cos (3951/2048) ≤ (-1753895281/5000000000)) ∧ ((4682291249/5000000000) ≤ Real.sin (3951/2048) ∧ Real.sin (3951/2048) ≤ (9364582499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-388267223/500000000) ≤ Real.cos (3915/1024) ∧ Real.cos (3915/1024) ≤ (-7765344459/10000000000)) ∧ ((-3150374003/5000000000) ≤ Real.sin (3915/1024) ∧ Real.sin (3915/1024) ≤ (-1260149601/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((7532837443/10000000000) ≤ Real.cos (5699/1024) ∧ Real.cos (5699/1024) ≤ (1883209361/2500000000)) ∧ ((-6576956747/10000000000) ≤ Real.sin (5699/1024) ∧ Real.sin (5699/1024) ≤ (-3288478373/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((3127517889/5000000000) ≤ Real.cos (1833/2048) ∧ Real.cos (1833/2048) ≤ (6255035779/10000000000)) ∧ ((7802212981/10000000000) ≤ Real.sin (1833/2048) ∧ Real.sin (1833/2048) ≤ (3901106491/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-257210403/312500000) ≤ Real.cos (5197/2048) ∧ Real.cos (5197/2048) ≤ (-1646146579/2000000000)) ∧ ((5679351723/10000000000) ≤ Real.sin (5197/2048) ∧ Real.sin (5197/2048) ≤ (1419837931/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((3681016521/10000000000) ≤ Real.cos (10423/2048) ∧ Real.cos (10423/2048) ≤ (1840508261/5000000000)) ∧ ((-4648927763/5000000000) ≤ Real.sin (10423/2048) ∧ Real.sin (10423/2048) ≤ (-371914221/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((3544427413/10000000000) ≤ Real.cos (10393/2048) ∧ Real.cos (10393/2048) ≤ (1772213707/5000000000)) ∧ ((-2337694301/2500000000) ≤ Real.sin (10393/2048) ∧ Real.sin (10393/2048) ≤ (-9350777203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-8716605943/10000000000) ≤ Real.cos (7483/2048) ∧ Real.cos (7483/2048) ≤ (-4358302971/5000000000)) ∧ ((-1225274991/2500000000) ≤ Real.sin (7483/2048) ∧ Real.sin (7483/2048) ≤ (-4901099963/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((2251006409/10000000000) ≤ Real.cos (43/32) ∧ Real.cos (43/32) ≤ (225100641/1000000000)) ∧ ((9743355179/10000000000) ≤ Real.sin (43/32) ∧ Real.sin (43/32) ≤ (487167759/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-97521071/10000000000) ≤ Real.cos (9631/2048) ∧ Real.cos (9631/2048) ≤ (-9752107/1000000000)) ∧ ((-9999524471/10000000000) ≤ Real.sin (9631/2048) ∧ Real.sin (9631/2048) ≤ (-999952447/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((2393484731/10000000000) ≤ Real.cos (1361/1024) ∧ Real.cos (1361/1024) ≤ (598371183/2500000000)) ∧ ((9709337301/10000000000) ≤ Real.sin (1361/1024) ∧ Real.sin (1361/1024) ≤ (4854668651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-3645072719/5000000000) ≤ Real.cos (3989/1024) ∧ Real.cos (3989/1024) ≤ (-7290145437/10000000000)) ∧ ((-6844982067/10000000000) ≤ Real.sin (3989/1024) ∧ Real.sin (3989/1024) ≤ (-3422491033/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((9957912579/10000000000) ≤ Real.cos (1585/256) ∧ Real.cos (1585/256) ≤ (497895629/500000000)) ∧ ((-916502629/10000000000) ≤ Real.sin (1585/256) ∧ Real.sin (1585/256) ≤ (-229125657/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-4023359099/10000000000) ≤ Real.cos (4065/2048) ∧ Real.cos (4065/2048) ≤ (-2011679549/5000000000)) ∧ ((4577460583/5000000000) ≤ Real.sin (4065/2048) ∧ Real.sin (4065/2048) ≤ (9154921167/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-7389628011/10000000000) ≤ Real.cos (1987/512) ∧ Real.cos (1987/512) ≤ (-738962801/1000000000)) ∧ ((-6737462273/10000000000) ≤ Real.sin (1987/512) ∧ Real.sin (1987/512) ≤ (-6579553/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((247219859/312500000) ≤ Real.cos (45/8) ∧ Real.cos (45/8) ≤ (7911035489/10000000000)) ∧ ((-2446729/4000000) ≤ Real.sin (45/8) ∧ Real.sin (45/8) ≤ (-6116822499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-4091653411/5000000000) ≤ Real.cos (1295/512) ∧ Real.cos (1295/512) ≤ (-8183306821/10000000000)) ∧ ((5747476791/10000000000) ≤ Real.sin (1295/512) ∧ Real.sin (1295/512) ≤ (718434599/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((3562683877/10000000000) ≤ Real.cos (10397/2048) ∧ Real.cos (10397/2048) ≤ (1781341939/5000000000)) ∧ ((-1167979583/1250000000) ≤ Real.sin (10397/2048) ∧ Real.sin (10397/2048) ≤ (-9343836663/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((1696651053/5000000000) ≤ Real.cos (1295/256) ∧ Real.cos (1295/256) ≤ (3393302107/10000000000)) ∧ ((-9406673207/10000000000) ≤ Real.sin (1295/256) ∧ Real.sin (1295/256) ≤ (-4703336603/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-1761207737/2000000000) ≤ Real.cos (7445/2048) ∧ Real.cos (7445/2048) ≤ (-2201509671/2500000000)) ∧ ((-2369265851/5000000000) ≤ Real.sin (7445/2048) ∧ Real.sin (7445/2048) ≤ (-4738531701/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((2455067633/10000000000) ≤ Real.cos (2709/2048) ∧ Real.cos (2709/2048) ≤ (1227533817/5000000000)) ∧ ((4846974389/5000000000) ≤ Real.sin (2709/2048) ∧ Real.sin (2709/2048) ≤ (9693948779/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-326956523/10000000000) ≤ Real.cos (599/128) ∧ Real.cos (599/128) ≤ (-163478261/5000000000)) ∧ ((-9994653543/10000000000) ≤ Real.sin (599/128) ∧ Real.sin (599/128) ≤ (-4997326771/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((2629792273/10000000000) ≤ Real.cos (167/128) ∧ Real.cos (167/128) ≤ (1314896137/5000000000)) ∧ ((2412003739/2500000000) ≤ Real.sin (167/128) ∧ Real.sin (167/128) ≤ (9648014957/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-466348459/625000000) ≤ Real.cos (3963/1024) ∧ Real.cos (3963/1024) ≤ (-7461575343/10000000000)) ∧ ((-66576943/100000000) ≤ Real.sin (3963/1024) ∧ Real.sin (3963/1024) ≤ (-6657694299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((9929711741/10000000000) ≤ Real.cos (12625/2048) ∧ Real.cos (12625/2048) ≤ (4964855871/5000000000)) ∧ ((-1183564417/10000000000) ≤ Real.sin (12625/2048) ∧ Real.sin (12625/2048) ≤ (-9246597/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-3013627/8000000) ≤ Real.cos (501/256) ∧ Real.cos (501/256) ≤ (-3767033749/10000000000)) ∧ ((9263339393/10000000000) ≤ Real.sin (501/256) ∧ Real.sin (501/256) ≤ (4631669697/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-3790315867/5000000000) ≤ Real.cos (7889/2048) ∧ Real.cos (7889/2048) ≤ (-7580631733/10000000000)) ∧ ((-1630452823/2500000000) ≤ Real.sin (7889/2048) ∧ Real.sin (7889/2048) ≤ (-6521811291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((1931340753/2500000000) ≤ Real.cos (11459/2048) ∧ Real.cos (11459/2048) ≤ (7725363013/10000000000)) ∧ ((-1587426501/2500000000) ≤ Real.sin (11459/2048) ∧ Real.sin (11459/2048) ≤ (-6349706003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((187756323/312500000) ≤ Real.cos (1897/2048) ∧ Real.cos (1897/2048) ≤ (6008202337/10000000000)) ∧ ((999230209/1250000000) ≤ Real.sin (1897/2048) ∧ Real.sin (1897/2048) ≤ (7993841673/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-7564803299/10000000000) ≤ Real.cos (2487/1024) ∧ Real.cos (2487/1024) ≤ (-3782401649/5000000000)) ∧ ((6540164451/10000000000) ≤ Real.sin (2487/1024) ∧ Real.sin (2487/1024) ≤ (1635041113/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 19 32 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 18 32 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 19 32 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 18 32 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 19 32 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 18 32 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 19 32 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 18 32 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 19 32 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 18 32 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 20 32 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 19 32 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 20 32 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 19 32 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 20 32 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 19 32 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (2047311/94208) ≤ t) (h4 : t ≤ (1024755/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2047311/94208) ≤ t ∧ t ≤ (1024755/47104) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (709543923688727755677/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (71030603901561744567/4710400000000000000) := imul_nn (709543923688727755677/47104000000000000000) (71030603901561744567/4710400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2617881/1048576) (2635239/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2565/1024) (8679/1048576) (by norm_num) hx2
  have hc2r : (-8089773617/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7991076579/10000000000) := cos_encl2 _ (2565/1024) (isub (-8089773617/10000000000) (-7991076579/10000000000) (imul_py (-8040562809/10000000000) (-8040287387/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6151351/1250000000) (6151351/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2939388501/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1202416633/2000000000) := sin_encl2 _ (2565/1024) (iadd (2939388501/5000000000) (1202416633/2000000000) (imul_nn (2972664127/5000000000) (5945531913/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-16637813/2500000000) (16637813/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8089773617/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7991076579/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2939388501/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1202416633/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1430083783/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-345591483/625000000) := imul_px (-1430083783/2500000000) (-345591483/625000000) hp2 hc2 (by norm_num)
  have hi2 : (2033923957/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2125592889/5000000000) := imul_nn (2033923957/5000000000) (2125592889/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1069916217/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (279408517/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2033923957/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2125592889/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1124600511661744429179/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (225161687175000014049/9420800000000000000) := imul_nn (1124600511661744429179/47104000000000000000) (225161687175000014049/9420800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5269345/1048576) (5296287/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5159/1024) (13471/1048576) (by norm_num) hx3
  have hc3r : (307771219/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3321407367/10000000000) := cos_encl2 _ (5159/1024) (isub (307771219/1000000000) (3321407367/10000000000) (imul_nn (639885551/2000000000) (1599845901/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-24343113/2000000000) (24343113/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9515385789/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9432391409/10000000000) := sin_encl2 _ (5159/1024) (iadd (-9515385789/10000000000) (-9432391409/10000000000) (imul_py (-4737139759/5000000000) (-118418721/125000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-41106271/10000000000) (41106271/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (307771219/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3321407367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9515385789/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9432391409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (34338967/200000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1917615997/10000000000) := imul_nn (34338967/200000000) (1917615997/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-109874243/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-263100119/500000000) := imul_px (-109874243/200000000) (-263100119/500000000) hp3 hs3 (by norm_num)
  have hS3 : (2998306609/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6388152269/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-356466059/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-505408301/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1419087847378407510969/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (14206120780303249089/471040000000000000) := imul_nn (1419087847378407510969/47104000000000000000) (14206120780303249089/471040000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5236537/1048576) (5270727/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10261/2048) (17095/1048576) (by norm_num) hx4
  have hc4r : (2778556569/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (154532491/500000000) := cos_encl2 _ (10261/2048) (isub (2778556569/10000000000) (154532491/500000000) (imul_nn (366801023/1250000000) (586959641/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-31170323/2000000000) (31170323/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9607498887/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4755268029/5000000000) := sin_encl2 _ (10261/2048) (iadd (-9607498887/10000000000) (-4755268029/5000000000) (imul_py (-597478293/625000000) (-9558382257/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-47846199/10000000000) (47846199/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2778556569/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (154532491/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9607498887/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4755268029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (665188511/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1545325279/10000000000) := imul_nn (665188511/5000000000) (1545325279/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4803750589/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-569207353/1250000000) := imul_px (-4803750589/10000000000) (-569207353/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (45793689/62500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1983369387/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-249184593/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2782237713/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (3295019941941459563937/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (32985590959146363549/942080000000000000) := imul_nn (3295019941941459563937/94208000000000000000) (32985590959146363549/942080000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1866507/524288) (1886453/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3665/1024) (9973/524288) (by norm_num) hx5
  have hc5r : (-9138692271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2243966783/2500000000) := cos_encl2 _ (3665/1024) (isub (-9138692271/10000000000) (-2243966783/2500000000) (imul_py (-9058099089/10000000000) (-4528230157/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-40296591/5000000000) (40296591/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2204573161/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-812754739/2000000000) := sin_encl2 _ (3665/1024) (iadd (-2204573161/5000000000) (-812754739/2000000000) (imul_py (-423684327/1000000000) (-4236076747/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-43075763/2500000000) (43075763/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9138692271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2243966783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2204573161/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-812754739/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2043474507/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-954307717/2500000000) := imul_px (-2043474507/5000000000) (-954307717/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-394366189/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-432057487/2500000000) := imul_px (-394366189/2000000000) (-432057487/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1620020613/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (102906167/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-820144577/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3646352687/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (3668288870702846321631/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (73444578995588301339/1884160000000000000) := imul_nn (3668288870702846321631/94208000000000000000) (73444578995588301339/1884160000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (649395/524288) (671565/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (645/512) (11085/524288) (by norm_num) hx6
  have hc6r : (1429215753/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3261685379/10000000000) := cos_encl2 _ (645/512) (isub (1429215753/5000000000) (3261685379/10000000000) (imul_nn (3059716423/10000000000) (1530200231/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-201284917/10000000000) (201284917/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (590834537/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9584892321/10000000000) := sin_encl2 _ (645/512) (iadd (590834537/625000000) (9584892321/10000000000) (imul_nn (2379514629/2500000000) (9520186397/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-16176481/2500000000) (16176481/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1429215753/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3261685379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (590834537/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9584892321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1103404587/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (665788959/5000000000) := imul_nn (1103404587/10000000000) (665788959/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1824579773/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (391301719/1000000000) := imul_nn (1824579773/5000000000) (391301719/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (4343445813/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2723912299/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-284517889/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-422461023/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (3983883253170669724869/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (99704057739804516501/2355200000000000000) := imul_nn (3983883253170669724869/94208000000000000000) (99704057739804516501/2355200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1202991/262144) (1214929/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (9445/2048) (5969/262144) (by norm_num) hx7
  have hc7r : (-615289909/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-777222179/10000000000) := cos_encl2 _ (9445/2048) (isub (-615289909/5000000000) (-777222179/10000000000) (imul_py (-1004031139/10000000000) (-501885429/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-226548679/10000000000) (226548679/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9972330119/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1984805487/2000000000) := sin_encl2 _ (9445/2048) (iadd (-9972330119/10000000000) (-1984805487/2000000000) (imul_py (-4974734201/5000000000) (-155420143/156250000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-22861717/10000000000) (22861717/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-615289909/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-777222179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9972330119/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1984805487/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-465115629/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-276430933/10000000000) := imul_px (-465115629/10000000000) (-276430933/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3769187923/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1764815931/5000000000) := imul_px (-3769187923/10000000000) (-1764815931/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (484791273/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1034278733/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8321474147/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3454660023/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (4257263542136172485211/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (426183623409006679377/9420800000000000000) := imul_nn (4257263542136172485211/94208000000000000000) (426183623409006679377/9420800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1266233/1048576) (1317319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2523/2048) (25543/1048576) (by norm_num) hx8
  have hc8r : (618683277/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3553891607/10000000000) := cos_encl2 _ (2523/2048) (isub (618683277/2000000000) (3553891607/10000000000) (imul_nn (1661580431/5000000000) (332414713/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-229744477/10000000000) (229744477/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1168444963/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1902461687/2000000000) := sin_encl2 _ (2523/2048) (iadd (1168444963/1250000000) (1902461687/2000000000) (imul_nn (4714267471/5000000000) (9431333197/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-40487619/5000000000) (40487619/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (618683277/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (3553891607/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1168444963/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1902461687/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (64054797/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (157061367/1250000000) := imul_nn (64054797/625000000) (157061367/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (3096930849/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (168155513/500000000) := imul_nn (3096930849/10000000000) (168155513/500000000) hp8 hs8 (by norm_num)
  have hS8 : (612900867/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6427884601/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2612271649/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1773104893/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1124600511662219405331/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (450323374349818236561/9420800000000000000) := imul_nn (1124600511662219405331/23552000000000000000) (450323374349818236561/9420800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1975127/524288) (2002089/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (971/256) (13481/524288) (by norm_num) hx9
  have hc9r : (-8108395419/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-389699033/500000000) := cos_encl2 _ (971/256) (isub (-8108395419/10000000000) (-389699033/500000000) (imul_py (-7952502503/10000000000) (-993734197/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-38973229/2500000000) (38973229/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6267295639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1171265307/2000000000) := sin_encl2 _ (971/256) (iadd (-6267295639/10000000000) (-1171265307/2000000000) (imul_py (-1212562641/2000000000) (-6060808969/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-102241217/5000000000) (102241217/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-8108395419/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-389699033/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6267295639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1171265307/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1351399881/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-606397987/2500000000) := imul_px (-1351399881/5000000000) (-606397987/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2089099543/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1822567839/10000000000) := imul_px (-2089099543/10000000000) (-1822567839/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1100203587/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4002292653/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-7313642841/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-42950221/80000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (471410778932081702721/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (10259067769443598653/204800000000000000) := imul_nn (471410778932081702721/9420800000000000000) (10259067769443598653/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6351283/1048576) (6407757/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (3115/512) (28237/1048576) (by norm_num) hx10
  have hc10r : (4872703731/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4927769357/5000000000) := cos_encl2 _ (3115/512) (isub (4872703731/5000000000) (4927769357/5000000000) (imul_nn (9798696023/10000000000) (9802250153/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-53288561/10000000000) (53288561/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-2242825109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-214272493/1250000000) := sin_encl2 _ (3115/512) (iadd (-2242825109/10000000000) (-214272493/1250000000) (imul_py (-989430639/5000000000) (-79125751/400000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-263963831/10000000000) (263963831/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4872703731/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4927769357/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-2242825109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-214272493/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1433902913/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3116596439/10000000000) := imul_nn (1433902913/5000000000) (3116596439/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-692621/9765625) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-504436089/10000000000) := imul_px (-692621/9765625) (-504436089/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (5068213/10000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1779722273/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1604577349/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2936606857/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (2454618684423093699987/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (491451034055481751113/9420800000000000000) := imul_nn (2454618684423093699987/47104000000000000000) (491451034055481751113/9420800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (967297/524288) (996735/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (959/512) (14719/524288) (by norm_num) hx11
  have hc11r : (-3244711171/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2707505511/10000000000) := cos_encl2 _ (959/512) (isub (-3244711171/10000000000) (-2707505511/10000000000) (imul_py (-2976694873/10000000000) (-2975521809/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-134008149/5000000000) (134008149/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9459359177/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9630258399/10000000000) := sin_encl2 _ (959/512) (iadd (9459359177/10000000000) (9630258399/10000000000) (imul_nn (9542927697/10000000000) (9546689879/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-2089213/250000000) (2089213/250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3244711171/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2707505511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9459359177/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9630258399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-122289703/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-378703443/5000000000) := imul_px (-122289703/1250000000) (-378703443/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (264619361/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2903633333/10000000000) := imul_nn (264619361/1000000000) (2903633333/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (255618461/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3180741103/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1075338627/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2969580381/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (5087376718082201737593/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (509284102780883409243/9420800000000000000) := imul_nn (5087376718082201737593/94208000000000000000) (509284102780883409243/9420800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (1958765/524288) (1989267/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (7711/2048) (15251/524288) (by norm_num) hx12
  have hc12r : (-828799639/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1588970283/2000000000) := cos_encl2 _ (7711/2048) (isub (-828799639/1000000000) (-1588970283/2000000000) (imul_py (-507383827/625000000) (-8114706573/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-84927579/5000000000) (84927579/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-3037653919/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-280027029/500000000) := sin_encl2 _ (7711/2048) (iadd (-3037653919/5000000000) (-280027029/500000000) (imul_py (-2919579719/5000000000) (-291834449/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-590371/25000000) (590371/25000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-828799639/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1588970283/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-3037653919/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-280027029/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2392539913/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-265265333/1250000000) := imul_px (-2392539913/10000000000) (-265265333/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-1753791363/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-299188329/2000000000) := imul_px (-1753791363/10000000000) (-299188329/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (1697355463/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2119679771/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-3565242249/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2232761013/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (5251249033972016399289/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (52568893576128249093/942080000000000000) := imul_nn (5251249033972016399289/94208000000000000000) (52568893576128249093/942080000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5741303/1048576) (5804297/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (11275/2048) (31497/1048576) (by norm_num) hx13
  have hc13r : (1382098697/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (7335273537/10000000000) := cos_encl2 _ (11275/2048) (isub (1382098697/2000000000) (7335273537/10000000000) (imul_nn (7121276449/10000000000) (7124490573/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-52695741/2500000000) (52695741/2500000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1446248589/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6800068021/10000000000) := sin_encl2 _ (11275/2048) (iadd (-1446248589/2000000000) (-6800068021/10000000000) (imul_py (-438577397/625000000) (-3507036307/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-214004593/10000000000) (214004593/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (1382098697/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (7335273537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1446248589/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6800068021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1768994357/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (2034439927/10000000000) := imul_nn (1768994357/10000000000) (2034439927/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2005587017/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-435181727/2500000000) := imul_px (-2005587017/10000000000) (-435181727/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (173317491/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (6273799469/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1827214303/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-3103124467/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (67537138756875288669/1177600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (67609679845269996069/1177600000000000000) := imul_nn (67537138756875288669/1177600000000000000) (67609679845269996069/1177600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (52595/65536) (56653/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (1707/2048) (2029/65536) (by norm_num) hx14
  have hc14r : (3245251169/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3476055443/5000000000) := cos_encl2 _ (1707/2048) (isub (3245251169/5000000000) (3476055443/5000000000) (imul_nn (6719695587/10000000000) (6722917637/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-229193249/10000000000) (229193249/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1797793211/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (475687809/625000000) := sin_encl2 _ (1707/2048) (iadd (1797793211/2500000000) (475687809/625000000) (imul_nn (7399314933/10000000000) (1480572571/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-208142089/10000000000) (208142089/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3245251169/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3476055443/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1797793211/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (475687809/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (798670267/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1858030791/10000000000) := imul_nn (798670267/5000000000) (1858030791/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (1769778559/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (203412773/1000000000) := imul_nn (1769778559/10000000000) (203412773/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (2531845177/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (406591513/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1841573239/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1043030301/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-406591513/1000000000) (-2373604853/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-10015929563/625000000) (-90667773801/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (5590691869/2500000000) (13006215537/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-70979010331/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-3351447379/500000000) := iadd (-70979010331/5000000000) (-3351447379/500000000) (iadd (-82160394069/5000000000) (-46520689327/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (110043191261/10000000000) (88454629311/5000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (977840907/5000000000) (1841573239/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (12388449913/5000000000) (1423889411/500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (77882256563/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (75088338491/5000000000) := isub (77882256563/10000000000) (75088338491/5000000000) (isub (106360044783/10000000000) (21869197101/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-232253849/2500000000) (-5990027/80000000) hM hr14 (by norm_num)
  have u2 := imul_nn (1538420139/400000000) (44252771781/10000000000) hT hi14 (by norm_num)
  have hY := iadd (37531488079/10000000000) (21752009203/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (34713111901/10000000000) (40421754909/10000000000) hT hr14 (by norm_num)
  have v2 := imul_py (-203412773/2000000000) (-829583699/10000000000) hM hi14 (by norm_num)
  have hYI := isub (88856739/25000000) (20719409387/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4735525593069/10000000000) (-1181265594423/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (13596974249/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-17597504727/200000000) (-188688341539/2500000000) hw hr14 (by norm_num)
  have g2 := imul_nn (0) (2765798237/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-17597504727/200000000) (-751987567919/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (1263179841/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-963266392499/10000000000) (-836231408597/10000000000) hw hi14 (by norm_num)
  have hZI := isub (836231408597/10000000000) (965792752181/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-168947382463/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-45135404047/5000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (15535103771/2500000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (27630819113/2000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (45135404047/5000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (45135404047/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (15535103771/2500000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (1/2) (17/32) (1024755/47104) (2241951/8388608) (45135404047/5000000000) (15535103771/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (255639/11776) ≤ t) (h4 : t ≤ (1024755/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (255639/11776) ≤ t ∧ t ≤ (1024755/47104) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (88597726045462889973/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (71030603901561744567/4710400000000000000) := imul_nn (88597726045462889973/5888000000000000000) (71030603901561744567/4710400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2601303/1048576) (2635433/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2557/1024) (17065/1048576) (by norm_num) hx2
  have hc2r : (-8091648059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493439387/625000000) := cos_encl2 _ (2557/1024) (isub (-8091648059/10000000000) (-493439387/625000000) (imul_py (-1998467109/2500000000) (-1598561963/2000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-97779623/10000000000) (97779623/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5877275243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6138262559/10000000000) := sin_encl2 _ (2557/1024) (iadd (5877275243/10000000000) (6138262559/10000000000) (imul_nn (6007371073/10000000000) (6008166729/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-13009583/1000000000) (13009583/1000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8091648059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-493439387/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5877275243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6138262559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2799528529/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5345942843/10000000000) := imul_px (-2799528529/5000000000) (-5345942843/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1989832639/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4247402019/10000000000) := imul_nn (1989832639/5000000000) (4247402019/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2200471471/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4654057157/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1989832639/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4247402019/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (140424073431294358371/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (225161687175000014049/9420800000000000000) := imul_nn (140424073431294358371/5888000000000000000) (225161687175000014049/9420800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5242501/1048576) (5296507/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2573/512) (27003/1048576) (by norm_num) hx3
  have hc3r : (2833128571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831041731/2500000000) := cos_encl2 _ (2573/512) (isub (2833128571/10000000000) (831041731/2500000000) (imul_nn (1539068623/5000000000) (3079158249/10000000000) pt42.1 hd3.1 (by norm_num)) (imul_nx (-9800347/400000000) (9800347/400000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9593430727/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4715843301/5000000000) := sin_encl2 _ (2573/512) (iadd (-9593430727/10000000000) (-4715843301/5000000000) (imul_py (-1902827207/2000000000) (-4755490647/5000000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-19823673/2500000000) (19823673/2500000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2833128571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (831041731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9593430727/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4715843301/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (152716329/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1854437847/10000000000) := imul_nn (152716329/1000000000) (1854437847/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2675921731/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5084035257/10000000000) := imul_px (-2675921731/5000000000) (-5084035257/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (741013279/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1627123751/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-171522273/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-418316619/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (177195452091044652081/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (14206120780303249089/471040000000000000) := imul_nn (177195452091044652081/5888000000000000000) (14206120780303249089/471040000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2601303/524288) (2635433/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2557/512) (17065/524288) (by norm_num) hx4
  have hc4r : (2466258723/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3093041489/10000000000) := cos_encl2 _ (2557/512) (isub (2466258723/10000000000) (3093041489/10000000000) (imul_nn (1389456849/5000000000) (1390193257/5000000000) pt45.1 hd4.1 (by norm_num)) (imul_nx (-12506199/400000000) (12506199/400000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-303006169/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-594382003/625000000) := sin_encl2 _ (2557/512) (iadd (-303006169/312500000) (-594382003/625000000) (imul_py (-9605698873/10000000000) (-9600610583/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-18099707/2000000000) (18099707/2000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2466258723/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3093041489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-303006169/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-594382003/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1130784249/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (23139903/156250000) := imul_nn (1130784249/10000000000) (23139903/156250000) hp4 hc4 (by norm_num)
  have hi4 : (-2321278323/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4360404209/10000000000) := imul_px (-2321278323/5000000000) (-4360404209/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (7058890481/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1997362199/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-601473483/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5197037447/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (411435098496502378713/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (32985590959146363549/942080000000000000) := imul_nn (411435098496502378713/11776000000000000000) (32985590959146363549/942080000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1846783/524288) (1886209/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7291/2048) (19713/524288) (by norm_num) hx5
  have hc5r : (-580620203/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1795577187/2000000000) := cos_encl2 _ (7291/2048) (isub (-580620203/625000000) (-1795577187/2000000000) (imul_py (-4568566973/5000000000) (-9130675237/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-76394651/5000000000) (76394651/5000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4407144657/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-464645969/1250000000) := sin_encl2 _ (7291/2048) (iadd (-4407144657/10000000000) (-464645969/1250000000) (imul_py (-507949051/1250000000) (-4060720001/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-343552249/10000000000) (343552249/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-580620203/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1795577187/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4407144657/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-464645969/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3950794517/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-453850987/1250000000) := imul_px (-3950794517/10000000000) (-453850987/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-937129537/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-300657017/2000000000) := imul_px (-937129537/5000000000) (-300657017/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (777023991/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (43586409/100000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-493062119/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1675080633/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (458043598953751985319/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (73444578995588301339/1884160000000000000) := imul_nn (458043598953751985319/11776000000000000000) (73444578995588301339/1884160000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (627703/524288) (671753/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1269/1024) (22025/524288) (by norm_num) hx6
  have hc6r : (1427446449/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (228262363/625000000) := cos_encl2 _ (1269/1024) (isub (1427446449/5000000000) (228262363/625000000) (imul_nn (1626054633/5000000000) (10171817/31250000) pt51.1 hd6.1 (by norm_num)) (imul_px (-24826023/625000000) (24826023/625000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9310343723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (479608323/500000000) := sin_encl2 _ (1269/1024) (iadd (9310343723/10000000000) (479608323/500000000) (imul_nn (944708339/1000000000) (9455426793/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-136739667/10000000000) (136739667/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1427446449/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (228262363/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9310343723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (479608323/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1042028447/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1409813361/10000000000) := imul_nn (1042028447/10000000000) (1409813361/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (339825113/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3702746989/10000000000) := imul_nn (339825113/1000000000) (3702746989/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4150124411/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5768454261/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2245371387/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2997575543/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (497450524594112393181/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (99704057739804516501/2355200000000000000) := imul_nn (497450524594112393181/11776000000000000000) (99704057739804516501/2355200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4763947/1048576) (4859605/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4699/1024) (47829/1048576) (by norm_num) hx7
  have hc7r : (-842368399/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12158437/156250000) := cos_encl2 _ (4699/1024) (isub (-842368399/5000000000) (-12158437/156250000) (imul_py (-1232079241/10000000000) (-49231901/400000000) pt54.1 hd7.1 (by norm_num)) (imul_nx (-452657557/10000000000) (452657557/10000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-998000797/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971457199/2000000000) := sin_encl2 _ (4699/1024) (iadd (-998000797/1000000000) (-1971457199/2000000000) (imul_py (-9923808783/10000000000) (-4956742591/5000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-56199187/10000000000) (56199187/10000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-842368399/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-12158437/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-998000797/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1971457199/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-119840573/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-130214669/5000000000) := imul_px (-119840573/2000000000) (-130214669/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3549545169/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-659810979/2000000000) := imul_px (-3549545169/10000000000) (-659810979/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1775460773/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5508024923/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8040287943/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3148315219/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (531586356273252572739/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (426183623409006679377/9420800000000000000) := imul_nn (531586356273252572739/11776000000000000000) (426183623409006679377/9420800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1215033/1048576) (1317319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2473/2048) (51143/1048576) (by norm_num) hx8
  have hc8r : (3093257581/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004648727/5000000000) := cos_encl2 _ (2473/2048) (isub (3093257581/10000000000) (2004648727/5000000000) (imul_nn (887291061/2500000000) (3553390791/10000000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-455906663/10000000000) (455906663/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1145368039/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2380171739/2500000000) := sin_encl2 _ (2473/2048) (iadd (1145368039/1250000000) (2380171739/2500000000) (imul_nn (4668128281/5000000000) (4673687353/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_px (-693249/40000000) (693249/40000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3093257581/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2004648727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1145368039/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2380171739/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (960346119/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (166039701/1250000000) := imul_nn (960346119/10000000000) (166039701/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (1422383649/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (788573077/2500000000) := imul_nn (1422383649/5000000000) (788573077/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (902253533/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6836342531/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1039104129/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-314233813/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (140424073431353666619/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (450323374349818236561/9420800000000000000) := imul_nn (140424073431353666619/2944000000000000000) (450323374349818236561/9420800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3896605/1048576) (4004579/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1929/512) (53987/1048576) (by norm_num) hx9
  have hc9r : (-2101378971/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7791465801/10000000000) := cos_encl2 _ (1929/512) (isub (-2101378971/2500000000) (-7791465801/10000000000) (imul_py (-2025965323/2500000000) (-8093120393/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-4713353/156250000) (4713353/156250000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-784524653/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169811271/312500000) := sin_encl2 _ (1929/512) (iadd (-784524653/1250000000) (-169811271/312500000) (imul_py (-5858961697/10000000000) (-5851196199/10000000000) pt60.2 hd9.1 (by norm_num)) (imul_nx (-417235527/10000000000) (417235527/10000000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2101378971/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7791465801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-784524653/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-169811271/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2615912467/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2263901361/10000000000) := imul_px (-2615912467/10000000000) (-2263901361/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-976619567/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-19736259/125000000) := imul_px (-976619567/5000000000) (-19736259/125000000) hp9 hs9 (by norm_num)
  have hS9 : (947677599/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (457244117/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-7148759779/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-94424777/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (58863055058766564729/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (10259067769443598653/204800000000000000) := imul_nn (58863055058766564729/1177600000000000000) (10259067769443598653/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6294925/1048576) (6407795/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12405/2048) (56435/1048576) (by norm_num) hx10
  have hc10r : (120135407/125000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1233276263/1250000000) := cos_encl2 _ (12405/2048) (isub (120135407/125000000) (1233276263/1250000000) (imul_nn (9731463929/10000000000) (1949115747/2000000000) pt63.1 hd10.1 (by norm_num)) (imul_nx (-120631369/10000000000) (120631369/10000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1382936551/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-214200111/1250000000) := sin_encl2 _ (12405/2048) (iadd (-1382936551/5000000000) (-214200111/1250000000) (imul_py (-2241360109/10000000000) (-2238113881/10000000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-524512993/10000000000) (524512993/10000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (120135407/125000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1233276263/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1382936551/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-214200111/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2631847671/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (725839417/2500000000) := imul_nn (2631847671/10000000000) (725839417/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-813921333/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-117313887/2500000000) := imul_px (-813921333/10000000000) (-117313887/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (4527202869/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3737899419/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-995335139/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2595247199/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (306497774821331615163/5888000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (491451034055481751113/9420800000000000000) := imul_nn (306497774821331615163/5888000000000000000) (491451034055481751113/9420800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1876071/1048576) (1993625/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3779/2048) (58777/1048576) (by norm_num) hx11
  have hc11r : (-3249439921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-86641917/400000000) := cos_encl2 _ (3779/2048) (isub (-3249439921/10000000000) (-86641917/400000000) (imul_py (-677468143/2500000000) (-1352807637/5000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-539567349/10000000000) (539567349/10000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1182350919/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9777728859/10000000000) := sin_encl2 _ (3779/2048) (iadd (1182350919/1250000000) (9777728859/10000000000) (imul_nn (4805353431/5000000000) (9625829349/10000000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-15189951/1000000000) (15189951/1000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3249439921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-86641917/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1182350919/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9777728859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-56813153/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-281095873/5000000000) := imul_px (-56813153/625000000) (-281095873/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2455007281/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (170953647/625000000) := imul_nn (2455007281/10000000000) (170953647/625000000) hp11 hs11 (by norm_num)
  have hS11 : (3618192421/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1728401773/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5507673831/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1227618023/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (635239051044914998257/11776000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (509284102780883409243/9420800000000000000) := imul_nn (635239051044914998257/11776000000000000000) (509284102780883409243/9420800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (30127/8192) (31081/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (7651/2048) (477/8192) (by norm_num) hx12
  have hc12r : (-2152927389/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3972824371/5000000000) := cos_encl2 _ (7651/2048) (isub (-2152927389/2500000000) (-3972824371/5000000000) (imul_py (-8285702207/10000000000) (-8271656091/10000000000) pt69.1 hd12.1 (by norm_num)) (imul_nx (-326007349/10000000000) (326007349/10000000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-6081307623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106904221/10000000000) := sin_encl2 _ (7651/2048) (iadd (-6081307623/10000000000) (-5106904221/10000000000) (imul_py (-2799425787/5000000000) (-558936027/1000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-482456049/10000000000) (482456049/10000000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2152927389/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3972824371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-6081307623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-5106904221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2300247477/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-30683839/156250000) := imul_px (-2300247477/10000000000) (-30683839/156250000) hp12 hc12 (by norm_num)
  have hi12 : (-1624359533/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-252434097/2000000000) := imul_px (-1624359533/10000000000) (-252434097/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (82371559/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1237460349/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1783008341/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-3717406531/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (655701088791870067761/11776000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (52568893576128249093/942080000000000000) := imul_nn (655701088791870067761/11776000000000000000) (52568893576128249093/942080000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5678721/1048576) (5804415/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5607/1024) (62847/1048576) (by norm_num) hx13
  have hc13r : (6466824053/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3672732113/5000000000) := cos_encl2 _ (5607/1024) (isub (6466824053/10000000000) (3672732113/5000000000) (imul_nn (862492047/1250000000) (6912351903/10000000000) pt72.1 hd13.1 (by norm_num)) (imul_nx (-433112323/10000000000) (433112323/10000000000) pt72.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7640594331/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6799023413/10000000000) := sin_encl2 _ (5607/1024) (iadd (-7640594331/10000000000) (-6799023413/10000000000) (imul_py (-7226298581/10000000000) (-7213319163/10000000000) pt72.2 hd13.1 (by norm_num)) (imul_px (-1657183/40000000) (1657183/40000000) pt72.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (6466824053/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3672732113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7640594331/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6799023413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (95494353/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1880343267/10000000000) := imul_nn (95494353/625000000) (1880343267/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-977946367/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-803199019/5000000000) := imul_px (-977946367/5000000000) (-803199019/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (22233239/78125000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (6830184663/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-4543963049/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-5323804569/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp76 rp77 h1 h2
  have hx14r : (8433074708565939381/147200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (67609679845269996069/1177600000000000000) := imul_nn (8433074708565939381/147200000000000000) (67609679845269996069/1177600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (48563/65536) (56653/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (411/512) (4045/65536) (by norm_num) hx14
  have hc14r : (6490253191/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (7391365151/10000000000) := cos_encl2 _ (411/512) (isub (6490253191/10000000000) (7391365151/10000000000) (imul_nn (277367699/400000000) (6947425867/10000000000) pt75.1 hd14.1 (by norm_num)) (imul_px (-110984821/2500000000) (110984821/2500000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (6750076631/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1524278457/2000000000) := sin_encl2 _ (411/512) (iadd (6750076631/10000000000) (1524278457/2000000000) (imul_nn (3589442137/5000000000) (3596292321/5000000000) pt75.2 hd14.1 (by norm_num)) (imul_px (-428807643/10000000000) (428807643/10000000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6490253191/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7391365151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (6750076631/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1524278457/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (294167277/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (36380979/200000000) := imul_nn (294167277/2000000000) (36380979/200000000) hp14 hc14 (by norm_num)
  have hi14 : (1529718181/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (375131937/2000000000) := imul_nn (1529718181/10000000000) (375131937/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (4316690977/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (8649233613/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-7558207917/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-862036221/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp79 rp80 h1 h2
  have hx15r : (692283245359327817169/11776000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2168037487368290109/36800000000000000) := imul_nn (692283245359327817169/11776000000000000000) (2168037487368290109/36800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (2347725/1048576) (2480435/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (4715/2048) (66355/1048576) (by norm_num) hx15
  have hc15r : (-7150434587/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239035337/2000000000) := cos_encl2 _ (4715/2048) (isub (-7150434587/10000000000) (-1239035337/2000000000) (imul_py (-6679492631/10000000000) (-6666118641/10000000000) pt78.1 hd15.1 (by norm_num)) (imul_px (-117735489/2500000000) (117735489/2500000000) pt78.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (7004481917/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (7864753511/10000000000) := sin_encl2 _ (4715/2048) (iadd (7004481917/10000000000) (7864753511/10000000000) (imul_nn (7427167287/10000000000) (7442068141/10000000000) pt78.2 hd15.1 (by norm_num)) (imul_nx (-42268537/1000000000) (42268537/1000000000) pt78.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-7150434587/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239035337/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (7004481917/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (7864753511/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-1696423347/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-10804187/80000000) := imul_px (-1696423347/10000000000) (-10804187/80000000) hp15 hc15 (by norm_num)
  have hi15 : (1526948631/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (1865893787/10000000000) := imul_nn (1526948631/10000000000) (1865893787/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (262026763/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3649355119/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-3015629643/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1582251097/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp82 rp83 h1 h2
  have hx16r : (354390904182207665019/5888000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (142061207802987196719/2355200000000000000) := imul_nn (354390904182207665019/5888000000000000000) (142061207802987196719/2355200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3816531/1048576) (3952557/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (7587/2048) (68013/1048576) (by norm_num) hx16
  have hc16r : (-4401388649/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-63223583/78125000) := cos_encl2 _ (7587/2048) (isub (-4401388649/5000000000) (-63223583/78125000) (imul_py (-8456592419/10000000000) (-8438803503/10000000000) pt81.1 hd16.1 (by norm_num)) (imul_nx (-346184879/10000000000) (346184879/10000000000) pt81.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-5885745553/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238874557/500000000) := sin_encl2 _ (7587/2048) (iadd (-5885745553/10000000000) (-238874557/500000000) (imul_py (-533723193/1000000000) (-5326004763/10000000000) pt81.2 hd16.1 (by norm_num)) (imul_nx (-548513623/10000000000) (548513623/10000000000) pt81.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-4401388649/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-63223583/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-5885745553/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-238874557/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-2018046787/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1701262437/10000000000) := imul_px (-2018046787/10000000000) (-1701262437/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-269862783/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-1004343167/10000000000) := imul_px (-269862783/2000000000) (-1004343167/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (602220843/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (5597447801/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-7380573201/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-323324283/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp85 rp86 h1 h2
  have hx17r : (181069956515236675341/2944000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (580669908077848956561/9420800000000000000) := imul_nn (181069956515236675341/2944000000000000000) (580669908077848956561/9420800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (2598159/524288) (2667761/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (10285/2048) (34801/524288) (by norm_num) hx17
  have hc17r : (2407688817/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (36788421/100000000) := cos_encl2 _ (10285/2048) (isub (2407688817/10000000000) (36788421/100000000) (imul_nn (3039909611/10000000000) (1523310653/5000000000) pt84.1 hd17.1 (by norm_num)) (imul_nx (-316110397/5000000000) (316110397/5000000000) pt84.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (-9726832439/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9301394711/10000000000) := sin_encl2 _ (10285/2048) (iadd (-9726832439/10000000000) (-9301394711/10000000000) (imul_py (-9524604907/10000000000) (-9503622243/10000000000) pt84.2 hd17.1 (by norm_num)) (imul_px (-50556883/2500000000) (50556883/2500000000) pt84.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (2407688817/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (36788421/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (-9726832439/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9301394711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (122296087/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (163329803/2000000000) := imul_nn (122296087/2500000000) (163329803/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-16868861/78125000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-1889819263/10000000000) := imul_px (-16868861/78125000) (-1889819263/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1091405191/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (400881051/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-9539787409/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-4476413527/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp88 rp89 h1 h2
  have hx18r : (92361468227072146017/1472000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (29619229107638017203/471040000000000000) := imul_nn (92361468227072146017/1472000000000000000) (29619229107638017203/471040000000000000) hT hL18 (by norm_num)
  have hx18 := ared 9 (6497479/1048576) (6639417/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (12829/2048) (70969/1048576) (by norm_num) hx18
  have hc18r : (249060373/250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (10011065969/10000000000) := cos_encl2 _ (12829/2048) (isub (249060373/250000000) (10011065969/10000000000) (imul_nn (1246911327/1250000000) (9998190273/10000000000) pt87.1 hd18.1 (by norm_num)) (imul_nx (-804731/625000000) (804731/625000000) pt87.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (-433465337/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (486886331/10000000000) := sin_encl2 _ (12829/2048) (iadd (-433465337/5000000000) (486886331/10000000000) (imul_py (-190240033/10000000000) (-18980431/1000000000) pt87.2 hd18.1 (by norm_num)) (imul_px (-676690641/10000000000) (676690641/10000000000) pt87.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (249060373/250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (10011065969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (-433465337/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (486886331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (98003943/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (5389607/25000000) := imul_nn (98003943/500000000) (5389607/25000000) hp18 hc18 (by norm_num)
  have hi18 : (-37338007/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (52424507/5000000000) := imul_px (-37338007/2000000000) (52424507/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (3051484051/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (267810613/312500000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (-2431619361/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (-4371564513/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-803431839/2000000000) (-83439017/625000000) hM hS18 (by norm_num)
  have e2 := imul_px (-26450132667/1250000000) (-94899998347/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (882035487/250000000) (48506463/12500000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (-180336801051/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (-57429852219/10000000000) := iadd (-180336801051/10000000000) (-57429852219/10000000000) (iadd (-215618220531/10000000000) (-96235022619/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (66243064819/10000000000) (11652524827/625000000) hT hS18 (by norm_num)
  have f2 := imul_nx (956279737/5000000000) (2279643151/5000000000) hM hI18 (by norm_num)
  have f3 := icmul (-336042063/1000000000) (471820563/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (11959299253/2000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (46972064597/2500000000) := isub (11959299253/2000000000) (46972064597/2500000000) (isub (61683778517/10000000000) (92263918879/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1010551313/10000000000) (-857534501/10000000000) hM hr18 (by norm_num)
  have u2 := imul_px (-2030735679/5000000000) (45620139/200000000) hT hi18 (by norm_num)
  have hY := iadd (-5072022671/10000000000) (1423472449/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5318790333/1250000000) (46900702457/10000000000) hT hr18 (by norm_num)
  have v2 := imul_nx (-6143497/1250000000) (43755477/5000000000) hM hi18 (by norm_num)
  have hYI := isub (4246281171/1000000000) (46949850433/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4735506061819/10000000000) (-942980605603/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1356779679/1000000000) (27193948497/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-1020900664773/10000000000) (-57759885951/625000000) hw hr18 (by norm_num)
  have g2 := imul_px (-6346049/125000000) (285125869/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (-1021408348693/10000000000) (-923873049347/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1329697583/5000000000) (183205869/312500000) hwi hr18 (by norm_num)
  have g4 := imul_nx (-24825657069/5000000000) (88407179243/10000000000) hw hi18 (by norm_num)
  have hZI := isub (-85747784077/10000000000) (27756950973/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-11611079977/625000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (-29585515463/5000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17962295283/5000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (166913861339/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (29585515463/5000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_neg (d := (29585515463/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (17962295283/5000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (17/32) (9/16) (1024755/47104) (1806453/8388608) (29585515463/5000000000) (17962295283/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1024755/47104) ≤ t) (h4 : t ≤ (2051709/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1024755/47104) ≤ t ∧ t ≤ (2051709/94208) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (71030603901375239157/4710400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (711068154340644082653/47104000000000000000) := imul_nn (71030603901375239157/4710400000000000000) (711068154340644082653/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2635233/1048576) (2652703/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1291/512) (8735/1048576) (by norm_num) hx2
  have hc2r : (-8186564959/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8089463433/10000000000) := cos_encl2 _ (1291/512) (isub (-8186564959/10000000000) (-8089463433/10000000000) (imul_py (-8138155383/10000000000) (-8137873009/10000000000) pt90.1 hd2.1 (by norm_num)) (imul_px (-6051197/1250000000) (6051197/1250000000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1435809387/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (734878309/1250000000) := sin_encl2 _ (1291/512) (iadd (1435809387/2500000000) (734878309/1250000000) (imul_nn (726378899/1250000000) (1452808207/2500000000) pt90.2 hd2.1 (by norm_num)) (imul_nx (-16948411/2500000000) (16948411/2500000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8186564959/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8089463433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1435809387/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (734878309/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2894388481/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5597542983/10000000000) := imul_px (-2894388481/5000000000) (-5597542983/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (198703037/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2078550233/5000000000) := imul_nn (198703037/500000000) (2078550233/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2105611519/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4402457017/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (198703037/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2078550233/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (112580843587313399139/4710400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2254032720172783269291/94208000000000000000) := imul_nn (112580843587313399139/4710400000000000000) (2254032720172783269291/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (662035/131072) (665453/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (10371/2048) (1709/131072) (by norm_num) hx3
  have hc3r : (1660536767/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3566187817/10000000000) := cos_encl2 _ (10371/2048) (isub (1660536767/5000000000) (3566187817/10000000000) (imul_nn (3443484309/10000000000) (1721888521/5000000000) pt91.1 hd3.1 (by norm_num)) (imul_nx (-4896431/400000000) (4896431/400000000) pt91.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9433214019/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9342611677/10000000000) := sin_encl2 _ (10371/2048) (iadd (-9433214019/10000000000) (-9342611677/10000000000) (imul_py (-4694155933/5000000000) (-938751383/1000000000) pt91.2 hd3.1 (by norm_num)) (imul_px (-44902153/10000000000) (44902153/10000000000) pt91.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1660536767/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3566187817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9433214019/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9342611677/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1852711161/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2058940097/10000000000) := imul_nn (1852711161/10000000000) (2058940097/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5446270243/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5211917397/10000000000) := imul_px (-5446270243/10000000000) (-5211917397/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6063934199/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3230698557/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1472209503/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1054816931/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (142061207802845780529/4710400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (142213630868037720651/4710400000000000000) := imul_nn (142061207802845780529/4710400000000000000) (142213630868037720651/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (658805/131072) (663051/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (10327/2048) (2123/131072) (by norm_num) hx4
  have hc4r : (3087643/10000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1697261701/5000000000) := cos_encl2 _ (10327/2048) (isub (3087643/10000000) (1697261701/5000000000) (imul_nn (810217653/2500000000) (324129579/1000000000) pt92.1 hd4.1 (by norm_num)) (imul_nx (-38306903/2500000000) (38306903/2500000000) pt92.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9512626867/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1175798259/1250000000) := sin_encl2 _ (10327/2048) (iadd (-9512626867/10000000000) (-1175798259/1250000000) (imul_py (-1892025387/2000000000) (-2364721501/2500000000) pt92.2 hd4.1 (by norm_num)) (imul_px (-13124983/2500000000) (13124983/2500000000) pt92.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3087643/10000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1697261701/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9512626867/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1175798259/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (295673613/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (848631053/5000000000) := imul_nn (295673613/2000000000) (848631053/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-594539321/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-562973957/1250000000) := imul_px (-594539321/1250000000) (-562973957/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (942787783/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (407932961/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-6228524071/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5558608587/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (329855909591090009817/9420800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (330209824988408089791/9420800000000000000) := imul_nn (329855909591090009817/9420800000000000000) (330209824988408089791/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1885967/524288) (1905905/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3703/1024) (9969/524288) (by norm_num) hx5
  have hc5r : (-2245391931/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1761233793/2000000000) := cos_encl2 _ (3703/1024) (isub (-2245391931/2500000000) (-1761233793/2000000000) (imul_py (-8894672303/10000000000) (-4446532193/5000000000) pt93.1 hd5.1 (by norm_num)) (imul_nx (-86895421/10000000000) (86895421/10000000000) pt93.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-947823211/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-880007389/2000000000) := sin_encl2 _ (3703/1024) (iadd (-947823211/2000000000) (-880007389/2000000000) (imul_py (-2284994783/5000000000) (-2284581717/5000000000) pt93.2 hd5.1 (by norm_num)) (imul_nx (-169126489/10000000000) (169126489/10000000000) pt93.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2245391931/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1761233793/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-947823211/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-880007389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2008340377/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1872531061/5000000000) := imul_px (-2008340377/5000000000) (-1872531061/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2119397953/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1871235013/10000000000) := imul_px (-2119397953/10000000000) (-1871235013/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (352562151/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2206798549/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1043490253/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-18574609/25000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (367222894977567676071/9420800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (735233805770449903401/18841600000000000000) := imul_nn (367222894977567676071/9420800000000000000) (735233805770449903401/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (167875/131072) (173373/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (1333/1024) (2749/131072) (by norm_num) hx6
  have hc6r : (491054933/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2860233963/10000000000) := cos_encl2 _ (1333/1024) (isub (491054933/2000000000) (2860233963/10000000000) (imul_nn (2657462011/10000000000) (2658046617/10000000000) pt94.1 hd6.1 (by norm_num)) (imul_px (-101093673/5000000000) (101093673/5000000000) pt94.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (383296043/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696016853/10000000000) := sin_encl2 _ (1333/1024) (iadd (383296043/400000000) (9696016853/10000000000) (imul_nn (4819074417/5000000000) (4820134547/5000000000) pt94.2 hd6.1 (by norm_num)) (imul_px (-55747759/10000000000) (55747759/10000000000) pt94.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (491054933/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2860233963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (383296043/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9696016853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (947778991/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (116768601/1000000000) := imul_nn (947778991/10000000000) (116768601/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3698974519/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (791676721/2000000000) := imul_nn (3698974519/10000000000) (791676721/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (4473400501/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1395320777/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-929789501/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-694291999/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (398816230958844030429/9420800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (998110341502488813159/23552000000000000000) := imul_nn (398816230958844030429/9420800000000000000) (998110341502488813159/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (607449/131072) (613415/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4769/1024) (2983/131072) (by norm_num) hx7
  have hc7r : (-155716627/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-323963011/10000000000) := cos_encl2 _ (4769/1024) (isub (-155716627/2000000000) (-323963011/10000000000) (imul_py (-275672233/5000000000) (-6890021/125000000) pt95.1 hd7.1 (by norm_num)) (imul_nx (-227238669/10000000000) (227238669/10000000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9997337161/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4984827913/5000000000) := sin_encl2 _ (4769/1024) (iadd (-9997337161/10000000000) (-4984827913/5000000000) (imul_py (-2496197349/2500000000) (-9982203591/10000000000) pt95.2 hd7.1 (by norm_num)) (imul_nx (-2509553/2000000000) (2509553/2000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-155716627/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-323963011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9997337161/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4984827913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-73569219/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-11522239/1000000000) := imul_px (-73569219/2500000000) (-11522239/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (-37786397/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-443232537/1250000000) := imul_px (-37786397/100000000) (-443232537/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (33432989/80000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2733030359/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1685517441/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-7017320291/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (426183623408632438851/9420800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4266408926040222712443/94208000000000000000) := imul_nn (426183623408632438851/9420800000000000000) (4266408926040222712443/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1317303/1048576) (1368649/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2623/2048) (25673/1048576) (by norm_num) hx8
  have hc8r : (2624385759/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3094464827/10000000000) := cos_encl2 _ (2623/2048) (isub (2624385759/10000000000) (3094464827/10000000000) (imul_nn (2858996707/10000000000) (2859853879/10000000000) pt96.1 hd8.1 (by norm_num)) (imul_px (-58652737/2500000000) (58652737/2500000000) pt96.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4754723983/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9652359537/10000000000) := sin_encl2 _ (2623/2048) (iadd (4754723983/5000000000) (9652359537/10000000000) (imul_nn (2394866929/2500000000) (9582339787/10000000000) pt96.2 hd8.1 (by norm_num)) (imul_px (-280079/40000000) (280079/40000000) pt96.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (2624385759/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (3094464827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4754723983/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9652359537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (34779307/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (43762359/400000000) := imul_nn (34779307/400000000) (43762359/400000000) hp8 hc8 (by norm_num)
  have hi8 : (3150565891/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1706312911/5000000000) := imul_nn (3150565891/10000000000) (1706312911/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (50486063/100000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6560119693/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2638510657/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3604694469/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (112580843587360947771/2355200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4508065440343746672699/94208000000000000000) := imul_nn (112580843587360947771/2355200000000000000) (4508065440343746672699/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4003995/1048576) (4057957/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7873/2048) (26981/1048576) (by norm_num) hx9
  have hc9r : (-3898817911/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-746254091/1000000000) := cos_encl2 _ (7873/2048) (isub (-3898817911/5000000000) (-746254091/1000000000) (imul_py (-305254061/400000000) (-7628825207/10000000000) pt97.1 hd9.1 (by norm_num)) (imul_nx (-166284297/10000000000) (166284297/10000000000) pt97.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1664688037/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6263886873/10000000000) := sin_encl2 _ (7873/2048) (iadd (-1664688037/2500000000) (-6263886873/10000000000) (imul_py (-323119459/500000000) (-6460249841/10000000000) pt97.2 hd9.1 (by norm_num)) (imul_nx (-24545371/1250000000) (24545371/1250000000) pt97.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-3898817911/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-746254091/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1664688037/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6263886873/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2599213181/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-92897737/400000000) := imul_px (-2599213181/10000000000) (-92897737/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-554896277/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-389881223/2000000000) := imul_px (-554896277/2500000000) (-389881223/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (2449393119/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1059419067/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3748303211/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-694262573/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (47191711739403088761/942080000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (102700751273120679327/2048000000000000000) := imul_nn (47191711739403088761/942080000000000000) (102700751273120679327/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (800955/131072) (808005/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (6285/1024) (3525/131072) (by norm_num) hx10
  have hc10r : (9851782109/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986667899/2000000000) := cos_encl2 _ (6285/1024) (isub (9851782109/10000000000) (1986667899/2000000000) (imul_nn (4945385869/5000000000) (4947174933/5000000000) pt98.1 hd10.1 (by norm_num)) (imul_nx (-38989629/10000000000) (38989629/10000000000) pt98.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-857933747/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591576759/5000000000) := sin_encl2 _ (6285/1024) (iadd (-857933747/5000000000) (-591576759/5000000000) (imul_py (-28995453/200000000) (-724624181/5000000000) pt98.2 hd10.1 (by norm_num)) (imul_px (-66523711/2500000000) (66523711/2500000000) pt98.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9851782109/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1986667899/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-857933747/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-591576759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (724777241/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3141199217/10000000000) := imul_nn (724777241/2500000000) (3141199217/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-542605197/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-348169593/10000000000) := imul_px (-542605197/10000000000) (-348169593/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (5348502083/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1475775097/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-8039211619/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-5902270177/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (245725517027553447867/4710400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4919783312259703090467/94208000000000000000) := imul_nn (245725517027553447867/4710400000000000000) (4919783312259703090467/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (498363/262144) (513093/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3951/2048) (7365/262144) (by norm_num) hx11
  have hc11r : (-3770890807/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3243305893/10000000000) := cos_encl2 _ (3951/2048) (isub (-3770890807/10000000000) (-3243305893/10000000000) (imul_py (-3507790563/10000000000) (-3506406137/10000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-65775061/2500000000) (65775061/2500000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1157791791/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (591445921/625000000) := sin_encl2 _ (3951/2048) (iadd (1157791791/1250000000) (591445921/625000000) (imul_nn (1872177313/2000000000) (9364582499/10000000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-98552237/10000000000) (98552237/10000000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3770890807/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3243305893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1157791791/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (591445921/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-568483409/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-226823381/2500000000) := imul_px (-568483409/5000000000) (-226823381/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1295538601/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (178327727/625000000) := imul_nn (1295538601/5000000000) (178327727/625000000) hp11 hs11 (by norm_num)
  have hS11 : (842307053/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6471581961/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5448134417/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-609805309/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (509284102780508348913/9420800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5098305337531719868137/94208000000000000000) := imul_nn (509284102780508348913/9420800000000000000) (5098305337531719868137/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (1989175/524288) (2019785/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3915/1024) (15305/524288) (by norm_num) hx12
  have hc12r : (-124207433/156250000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1515620901/2000000000) := cos_encl2 _ (3915/1024) (isub (-124207433/156250000) (-1515620901/2000000000) (imul_py (-388267223/500000000) (-7762035757/10000000000) pt100.1 hd12.1 (by norm_num)) (imul_nx (-45982813/2500000000) (45982813/2500000000) pt100.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1305486743/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3035688819/5000000000) := sin_encl2 _ (3915/1024) (iadd (-1305486743/2000000000) (-3035688819/5000000000) (imul_py (-3150374003/5000000000) (-6298063347/10000000000) pt100.2 hd12.1 (by norm_num)) (imul_nx (-226685709/10000000000) (226685709/10000000000) pt100.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-124207433/156250000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1515620901/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1305486743/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3035688819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2294759617/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-506040531/2500000000) := imul_px (-2294759617/10000000000) (-506040531/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-94215447/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-324341071/2000000000) := imul_px (-94215447/500000000) (-324341071/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (59899239/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4447419837/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-7332443357/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-46707319/100000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (525688935760907225649/9420800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (526252968124988479287/9420800000000000000) := imul_nn (525688935760907225649/9420800000000000000) (526252968124988479287/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5804279/1048576) (5867273/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5699/1024) (31497/1048576) (by norm_num) hx13
  have hc13r : (3665940631/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3865197641/5000000000) := cos_encl2 _ (5699/1024) (isub (3665940631/5000000000) (3865197641/5000000000) (imul_nn (75294391/100000000) (1883209361/2500000000) pt101.1 hd13.1 (by norm_num)) (imul_nx (-98778919/5000000000) (98778919/5000000000) pt101.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3401613607/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6347719169/10000000000) := sin_encl2 _ (5699/1024) (iadd (-3401613607/5000000000) (-6347719169/10000000000) (imul_py (-6576956747/10000000000) (-1643497409/2500000000) pt101.2 hd13.1 (by norm_num)) (imul_px (-226270467/10000000000) (226270467/10000000000) pt101.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (3665940631/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3865197641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3401613607/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6347719169/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1876864019/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (2144027041/10000000000) := imul_nn (1876864019/10000000000) (2144027041/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-471719187/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-812465811/5000000000) := imul_px (-471719187/2500000000) (-812465811/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (3793639667/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3295723439/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1843864021/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-3147831761/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (6760967984522306229/117760000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (676822209336178200471/11776000000000000000) := imul_nn (6760967984522306229/117760000000000000) (676822209336178200471/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (905951/1048576) (971041/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1833/2048) (32545/1048576) (by norm_num) hx14
  have hc14r : (3004931563/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (6497195643/10000000000) := cos_encl2 _ (1833/2048) (isub (3004931563/5000000000) (6497195643/10000000000) (imul_nn (625202299/1000000000) (6255035779/10000000000) pt102.1 hd14.1 (by norm_num)) (imul_px (-30269983/1250000000) (30269983/1250000000) pt102.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (7604315369/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999088149/2500000000) := sin_encl2 _ (1833/2048) (iadd (7604315369/10000000000) (1999088149/2500000000) (imul_nn (7798454983/10000000000) (3901106491/5000000000) pt102.2 hd14.1 (by norm_num)) (imul_px (-97069807/5000000000) (97069807/5000000000) pt102.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3004931563/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6497195643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (7604315369/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1999088149/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1479053157/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1736449513/10000000000) := imul_nn (1479053157/10000000000) (1736449513/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (1871454711/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1068558139/5000000000) := imul_nn (1871454711/10000000000) (1068558139/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (659086603/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (8327896391/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3673932697/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1039636811/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-1040987049/2500000000) (-2471574761/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-160025492099/10000000000) (-4523492783/500000000) hT hI14 (by norm_num)
  have e3 := icmul (10353372099/5000000000) (12155146591/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-143482696097/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-68631137239/10000000000) := iadd (-143482696097/10000000000) (-68631137239/10000000000) (iadd (-32837888059/2000000000) (-92941430421/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (28677067419/2500000000) (181369097917/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (97465951/500000000) (3673932697/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (13100182977/5000000000) (7479906973/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (81114709087/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (153219412943/10000000000) := isub (81114709087/10000000000) (153219412943/10000000000) (isub (111034336979/10000000000) (179419778897/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-868224757/10000000000) (-693306167/10000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (2035689721/500000000) (23271594247/5000000000) hT hi14 (by norm_num)
  have hY := iadd (39845569663/10000000000) (45849882327/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (321770363/100000000) (18908633523/5000000000) hT hr14 (by norm_num)
  have v2 := imul_py (-1068558139/10000000000) (-175448879/2000000000) hM hi14 (by norm_num)
  have hYI := isub (6610856139/2000000000) (7777165037/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-296605450337/625000000) (-1183803273267/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (6805781489/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-412032311833/5000000000) (-175090796859/2500000000) hw hr14 (by norm_num)
  have g2 := imul_nn (0) (2908949281/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-412032311833/5000000000) (-139490847631/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (2363579191/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-507104268847/5000000000) (-886173685061/10000000000) hw hi14 (by norm_num)
  have hZI := isub (886173685061/10000000000) (203314423377/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-171312783831/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-362130607/39062500) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (66946639857/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (71371648551/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (362130607/39062500)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (362130607/39062500)) hPR2 (by norm_num) (by norm_num)
  have hdI : (66946639857/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (1/2) (17/32) (2051709/94208) (2241951/8388608) (362130607/39062500) (66946639857/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (2051709/94208) ≤ t) (h4 : t ≤ (513477/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2051709/94208) ≤ t ∧ t ≤ (513477/23552) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (711068154338777027463/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (177957567416417679909/11776000000000000000) := imul_nn (711068154338777027463/47104000000000000000) (177957567416417679909/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2652199/1048576) (2669529/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5197/2048) (8665/1048576) (by norm_num) hx2
  have hc2r : (-8277664719/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091760023/5000000000) := cos_encl2 _ (5197/2048) (isub (-8277664719/10000000000) (-4091760023/5000000000) (imul_py (-257210403/312500000) (-8230451869/10000000000) pt103.1 hd2.1 (by norm_num)) (imul_px (-46931823/10000000000) (46931823/10000000000) pt103.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (701392803/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (574736711/1000000000) := sin_encl2 _ (5197/2048) (iadd (701392803/1250000000) (574736711/1000000000) (imul_nn (567915781/1000000000) (1419837931/2500000000) pt103.2 hd2.1 (by norm_num)) (imul_nx (-34007693/5000000000) (34007693/5000000000) pt103.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8277664719/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4091760023/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (701392803/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (574736711/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1463298559/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5662625907/10000000000) := imul_px (-1463298559/2500000000) (-5662625907/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1941328443/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (254000201/625000000) := imul_nn (1941328443/5000000000) (254000201/625000000) hp2 hs2 (by norm_num)
  have hS2 : (1036701441/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4337374093/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1941328443/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (254000201/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1127016360084523553601/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (564112142148891599523/23552000000000000000) := imul_nn (1127016360084523553601/47104000000000000000) (564112142148891599523/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2661543/524288) (2675033/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10423/2048) (6745/524288) (by norm_num) hx3
  have hc3r : (111284199/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (950158513/2500000000) := cos_encl2 _ (10423/2048) (isub (111284199/312500000) (950158513/2500000000) (imul_nn (1840355949/5000000000) (1840508261/5000000000) pt104.1 hd3.1 (by norm_num)) (imul_nx (-11961753/1000000000) (11961753/1000000000) pt104.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9345212049/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4624864779/5000000000) := sin_encl2 _ (10423/2048) (iadd (-9345212049/10000000000) (-4624864779/5000000000) (imul_py (-4648927763/5000000000) (-9297086081/10000000000) pt104.2 hd3.1 (by norm_num)) (imul_px (-47356523/10000000000) (47356523/10000000000) pt104.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (111284199/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (950158513/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9345212049/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4624864779/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (993305209/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1097148867/5000000000) := imul_nn (993305209/5000000000) (1097148867/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5395462267/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-51601017/100000000) := imul_px (-5395462267/10000000000) (-51601017/100000000) hp3 hs3 (by norm_num)
  have hS3 : (3066708091/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6531671827/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1512805381/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-274024621/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1422136308678508099611/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35591513483260737603/1177600000000000000) := imul_nn (1422136308678508099611/47104000000000000000) (35591513483260737603/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2652047/524288) (2669169/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (10393/2048) (8561/524288) (by norm_num) hx4
  have hc4r : (3391267807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1848557247/5000000000) := cos_encl2 _ (10393/2048) (isub (3391267807/10000000000) (1848557247/5000000000) (imul_nn (3543954887/10000000000) (1772213707/5000000000) pt105.1 hd4.1 (by norm_num)) (imul_nx (-3817177/250000000) (3817177/250000000) pt105.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2352163373/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1858330863/2000000000) := sin_encl2 _ (10393/2048) (iadd (-2352163373/2500000000) (-1858330863/2000000000) (imul_py (-2337694301/2500000000) (-9349530603/10000000000) pt105.2 hd4.1 (by norm_num)) (imul_px (-904317/156250000) (904317/156250000) pt105.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3391267807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1848557247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2352163373/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1858330863/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (64949763/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (231069711/1250000000) := imul_nn (64949763/400000000) (231069711/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-1176081967/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-13902681/31250000) := imul_px (-1176081967/2500000000) (-13902681/31250000) hp4 hs4 (by norm_num)
  have hS4 : (7757160257/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1676045903/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-6217133249/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1386239101/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (3302098249880340632403/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (82640935096338136023/2355200000000000000) := imul_nn (3302098249880340632403/94208000000000000000) (82640935096338136023/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1905695/524288) (1925601/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7483/2048) (9953/524288) (by norm_num) hx5
  have hc5r : (-4404823823/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4310996783/5000000000) := cos_encl2 _ (7483/2048) (isub (-4404823823/5000000000) (-4310996783/5000000000) (imul_py (-8716605943/10000000000) (-8715035269/10000000000) pt106.1 hd5.1 (by norm_num)) (imul_nx (-93041703/10000000000) (93041703/10000000000) pt106.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-40532597/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4734742157/10000000000) := sin_encl2 _ (7483/2048) (iadd (-40532597/80000000) (-4734742157/10000000000) (imul_py (-1225274991/2500000000) (-2450108409/5000000000) pt106.2 hd5.1 (by norm_num)) (imul_nx (-165474661/10000000000) (165474661/10000000000) pt106.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4404823823/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4310996783/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-40532597/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4734742157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3939795727/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3666736539/10000000000) := imul_px (-3939795727/10000000000) (-3666736539/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1132920967/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2013577479/10000000000) := imul_px (-1132920967/5000000000) (-2013577479/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (381736453/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (294593311/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-8482975183/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7558533883/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (3676169028848507199789/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (184005455396254198353/4710400000000000000) := imul_nn (3676169028848507199789/94208000000000000000) (184005455396254198353/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1386971/1048576) (1431077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (43/32) (22053/1048576) (by norm_num) hx6
  have hc6r : (1022796187/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2455922613/10000000000) := cos_encl2 _ (43/32) (isub (1022796187/5000000000) (2455922613/10000000000) (imul_nn (2250508577/10000000000) (225100641/1000000000) pt107.1 hd6.1 (by norm_num)) (imul_px (-204916203/10000000000) (204916203/10000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (2423464643/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9790696951/10000000000) := sin_encl2 _ (43/32) (iadd (2423464643/2500000000) (9790696951/10000000000) (imul_nn (9741200343/10000000000) (487167759/500000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-47341771/10000000000) (47341771/10000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1022796187/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2455922613/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (2423464643/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9790696951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (789634457/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (501313269/5000000000) := imul_nn (789634457/10000000000) (501313269/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (467749883/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1998518303/5000000000) := imul_nn (467749883/1250000000) (1998518303/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4606998987/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2858059757/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4740976119/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3561497277/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (3992441366006210883711/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (249795026401733115327/5888000000000000000) := imul_nn (3992441366006210883711/94208000000000000000) (249795026401733115327/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4907219/1048576) (4954925/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (9631/2048) (23853/1048576) (by norm_num) hx7
  have hc7r : (-324990189/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (129973281/10000000000) := cos_encl2 _ (9631/2048) (isub (-324990189/10000000000) (129973281/10000000000) (imul_py (-97521071/10000000000) (-97495837/10000000000) pt108.1 hd7.1 (by norm_num)) (imul_nx (-113734559/5000000000) (113734559/5000000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-62510893/62500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2498679707/2500000000) := sin_encl2 _ (9631/2048) (iadd (-62510893/62500000) (-2498679707/2500000000) (imul_py (-9999524471/10000000000) (-9996937237/10000000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-2218409/10000000000) (2218409/10000000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-324990189/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (129973281/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-62510893/62500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2498679707/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-15354349/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (24562651/5000000000) := imul_px (-15354349/1250000000) (24562651/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1890152453/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-710954867/2000000000) := imul_px (-1890152453/5000000000) (-710954867/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (896832839/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (360327801/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-340851241/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1779067903/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (4266408926036476291809/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1067745404497594657779/23552000000000000000) := imul_nn (4266408926036476291809/94208000000000000000) (1067745404497594657779/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (171025/131072) (177391/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1361/1024) (3183/131072) (by norm_num) hx8
  have hc8r : (431398781/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1314634901/5000000000) := cos_encl2 _ (1361/1024) (isub (431398781/2000000000) (1314634901/5000000000) (imul_nn (95711159/400000000) (598371183/2500000000) pt109.1 hd8.1 (by norm_num)) (imul_px (-23578507/1000000000) (23578507/1000000000) pt109.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9648350103/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4883730777/5000000000) := sin_encl2 _ (1361/1024) (iadd (9648350103/10000000000) (4883730777/5000000000) (imul_nn (1941294871/2000000000) (4854668651/5000000000) pt109.2 hd8.1 (by norm_num)) (imul_px (-14531063/2500000000) (14531063/2500000000) pt109.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (431398781/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (1314634901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9648350103/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4883730777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (714631537/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (92958763/1000000000) := imul_nn (714631537/10000000000) (92958763/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (1598292711/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3453320547/10000000000) := imul_nn (1598292711/5000000000) (3453320547/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1299698933/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3347416223/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5324695603/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-732590213/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1127016360084999550089/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1128224284297327744947/23552000000000000000) := imul_nn (1127016360084999550089/23552000000000000000) (1128224284297327744947/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (507217/131072) (513967/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (3989/1024) (3375/131072) (by norm_num) hx9
  have hc9r : (-933299787/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-888934477/1250000000) := cos_encl2 _ (3989/1024) (isub (-933299787/1250000000) (-888934477/1250000000) (imul_py (-3645072719/5000000000) (-3643864337/5000000000) pt110.1 hd9.1 (by norm_num)) (imul_nx (-88126429/5000000000) (88126429/5000000000) pt110.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-879087191/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6654997419/10000000000) := sin_encl2 _ (3989/1024) (iadd (-879087191/1250000000) (-6654997419/10000000000) (imul_py (-6844982067/10000000000) (-85533911/125000000) pt110.2 hd9.1 (by norm_num)) (imul_nx (-187715461/10000000000) (187715461/10000000000) pt110.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-933299787/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-888934477/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-879087191/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6654997419/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2488800619/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2213187231/10000000000) := imul_px (-2488800619/10000000000) (-2213187231/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-586058407/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1035562497/5000000000) := imul_px (-586058407/2500000000) (-1035562497/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2709995113/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (896329043/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-7668929231/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-5734076059/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (472423455855980072499/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25702706212951343031/512000000000000000) := imul_nn (472423455855980072499/9420800000000000000) (25702706212951343031/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6463949/1048576) (6520371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1585/256) (28211/1048576) (by norm_num) hx10
  have hc10r : (9929650971/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1996514053/2000000000) := cos_encl2 _ (1585/256) (isub (9929650971/10000000000) (1996514053/2000000000) (imul_nn (622144291/625000000) (497895629/500000000) pt111.1 hd10.1 (by norm_num)) (imul_nx (-4931537/2000000000) (4931537/2000000000) pt111.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-592205683/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-324131097/5000000000) := sin_encl2 _ (1585/256) (iadd (-592205683/5000000000) (-324131097/5000000000) (imul_py (-916502629/10000000000) (-916170931/10000000000) pt111.2 hd10.1 (by norm_num)) (imul_px (-267908737/10000000000) (267908737/10000000000) pt111.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9929650971/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1996514053/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-592205683/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-324131097/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (182626477/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3156767361/10000000000) := imul_nn (182626477/625000000) (3156767361/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-74908787/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-190765763/10000000000) := imul_px (-74908787/2000000000) (-190765763/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1126403749/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (238700393/312500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-4021736583/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2962420911/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (2459891656127975257353/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1231264070991147167451/23552000000000000000) := imul_nn (2459891656127975257353/47104000000000000000) (1231264070991147167451/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2051709/1048576) (2110851/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4065/2048) (29571/1048576) (by norm_num) hx11
  have hc11r : (-535192247/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3763580327/10000000000) := cos_encl2 _ (4065/2048) (isub (-535192247/1250000000) (-3763580327/10000000000) (imul_py (-4023359099/10000000000) (-1005439801/2500000000) pt112.1 hd11.1 (by norm_num)) (imul_px (-258178877/10000000000) (258178877/10000000000) pt112.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1807563507/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9268384333/10000000000) := sin_encl2 _ (4065/2048) (iadd (1807563507/2000000000) (9268384333/10000000000) (imul_nn (9151280701/10000000000) (9154921167/10000000000) pt112.2 hd11.1 (by norm_num)) (imul_nx (-56731583/5000000000) (56731583/5000000000) pt112.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-535192247/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3763580327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1807563507/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9268384333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-258186559/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1052836881/10000000000) := imul_px (-258186559/2000000000) (-1052836881/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (316033763/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2794524153/10000000000) := imul_nn (316033763/1250000000) (2794524153/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (86821719/200000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1317115139/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2757601531/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-3130317669/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (5098305337527965240667/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1275942411813651410961/23552000000000000000) := imul_nn (5098305337527965240667/94208000000000000000) (1275942411813651410961/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (504843/131072) (512501/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (1987/512) (3829/131072) (by norm_num) hx12
  have hc12r : (-7586449171/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1797413427/2500000000) := cos_encl2 _ (1987/512) (isub (-7586449171/10000000000) (-1797413427/2500000000) (imul_py (-7389628011/10000000000) (-1846618717/2500000000) pt113.1 hd12.1 (by norm_num)) (imul_nx (-4920529/250000000) (4920529/250000000) pt113.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-6953335119/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3259357281/5000000000) := sin_encl2 _ (1987/512) (iadd (-6953335119/10000000000) (-3259357281/5000000000) (imul_py (-6737462273/10000000000) (-420911713/625000000) pt113.2 hd12.1 (by norm_num)) (imul_nx (-107936423/5000000000) (107936423/5000000000) pt113.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-7586449171/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1797413427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-6953335119/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3259357281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2190020553/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-480101083/2500000000) := imul_px (-2190020553/10000000000) (-480101083/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-2007256159/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1741192023/10000000000) := imul_px (-2007256159/10000000000) (-1741192023/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (2151065397/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4665171363/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-7522459221/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1217877423/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (5262529681246128113691/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (131704250122173616911/2355200000000000000) := imul_nn (5262529681246128113691/94208000000000000000) (131704250122173616911/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (45833/8192) (46327/8192) hx13r (by norm_num)
  have hd13 := dtrig _ (45/8) (247/8192) (by norm_num) hx13
  have hc13r : (1544601789/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (8095466051/10000000000) := cos_encl2 _ (45/8) (isub (1544601789/2000000000) (8095466051/10000000000) (imul_nn (7907439507/10000000000) (7911035489/10000000000) pt114.1 hd13.1 (by norm_num)) (imul_nx (-92215281/5000000000) (92215281/5000000000) pt114.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1588837759/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2937756773/5000000000) := sin_encl2 _ (45/8) (iadd (-1588837759/2500000000) (-2937756773/5000000000) (imul_py (-2446729/4000000) (-3057021041/5000000000) pt114.2 hd13.1 (by norm_num)) (imul_px (-29816067/1250000000) (29816067/1250000000) pt114.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (1544601789/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (8095466051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1588837759/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2937756773/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (158159/800000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (2245279509/10000000000) := imul_nn (158159/800000) (2245279509/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-88132909/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1504053267/10000000000) := imul_px (-88132909/500000000) (-1504053267/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (4128052897/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (863806359/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-9285117401/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-6375562959/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-863806359/2500000000) (-387004959/2000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-50608167329/2500000000) (-5554008111/400000000) hT hI13 (by norm_num)
  have e3 := icmul (2056067/800000) (29188633617/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-45046764313/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-111596593953/10000000000) := iadd (-45046764313/2500000000) (-111596593953/10000000000) (iadd (-6433996711/312500000) (-14078522757/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (22475700793/2500000000) (18832570389/1250000000) hT hS13 (by norm_num)
  have f2 := imul_nx (2988545137/10000000000) (4642558701/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-1145727817/500000000) (-19552692471/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (52406468471/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (34117314863/2000000000) := isub (52406468471/5000000000) (34117314863/2000000000) (isub (85260244471/10000000000) (5906880719/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-224527951/2000000000) (-92671289/1000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-38429196429/10000000000) (-4094503153/1250000000) hT hi13 (by norm_num)
  have hY := iadd (-4943979523/1250000000) (-16841369057/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (43055823779/10000000000) (48951230743/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (88128121/1250000000) (88132909/1000000000) hM hi13 (by norm_num)
  have hYI := isub (42174494689/10000000000) (1929848231/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-594482464333/1250000000) (-4745374705391/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (13626151707/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-533911718251/5000000000) (-938154647537/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-2401824777/10000000000) (0) hwi hi13 (by norm_num)
  have hZ := iadd (-1070225261279/10000000000) (-938154647537/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (1529725961/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (356864816439/5000000000) (838295502899/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-838295502899/10000000000) (-177667545239/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-170206106537/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-12229310963/1250000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (18829036233/2500000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (18117968611/1250000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12229310963/1250000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (12229310963/1250000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (18829036233/2500000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (1/2) (17/32) (513477/23552) (4653165/16777216) (12229310963/1250000000) (18829036233/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1024755/47104) ≤ t) (h4 : t ≤ (513477/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1024755/47104) ≤ t ∧ t ≤ (513477/23552) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (71030603901375239157/4710400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (177957567416417679909/11776000000000000000) := imul_nn (71030603901375239157/4710400000000000000) (177957567416417679909/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2635151/1048576) (2669169/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1295/512) (17009/1048576) (by norm_num) hx2
  have hc2r : (-8276536911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4044500063/5000000000) := cos_encl2 _ (1295/512) (isub (-8276536911/10000000000) (-4044500063/5000000000) (imul_py (-4091653411/5000000000) (-1636446043/2000000000) pt115.1 hd2.1 (by norm_num)) (imul_px (-93230089/10000000000) (93230089/10000000000) pt115.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1122795769/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5880218593/10000000000) := sin_encl2 _ (1295/512) (iadd (1122795769/2000000000) (5880218593/10000000000) (imul_nn (2873360323/5000000000) (718434599/1250000000) pt115.2 hd2.1 (by norm_num)) (imul_nx (-132741801/10000000000) (132741801/10000000000) pt115.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8276536911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4044500063/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1122795769/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5880218593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-35793699/62500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5477285239/10000000000) := imul_px (-35793699/62500000) (-5477285239/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (190069001/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (254302949/625000000) := imul_nn (190069001/500000000) (254302949/625000000) hp2 hs2 (by norm_num)
  have hS2 : (26706301/62500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4522714761/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (190069001/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (254302949/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (112580843587313399139/4710400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (564112142148891599523/23552000000000000000) := imul_nn (112580843587313399139/4710400000000000000) (564112142148891599523/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (662035/131072) (668781/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (10397/2048) (3373/131072) (by norm_num) hx3
  have hc3r : (3321050403/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3803137683/10000000000) := cos_encl2 _ (10397/2048) (isub (3321050403/10000000000) (3803137683/10000000000) (imul_nn (222594013/625000000) (1781341939/5000000000) pt116.1 hd3.1 (by norm_num)) (imul_nx (-48090761/2000000000) (48090761/2000000000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1887103717/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9249060829/10000000000) := sin_encl2 _ (10397/2048) (iadd (-1887103717/2000000000) (-9249060829/10000000000) (imul_py (-1167979583/1250000000) (-37362971/40000000) pt116.2 hd3.1 (by norm_num)) (imul_px (-91681921/10000000000) (91681921/10000000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3321050403/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3803137683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1887103717/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9249060829/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1790171583/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2121639081/10000000000) := imul_nn (1790171583/10000000000) (2121639081/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-657968717/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4985593069/10000000000) := imul_px (-657968717/1250000000) (-4985593069/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6063179743/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3322176921/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-365592429/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-183349177/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (142061207802845780529/4710400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35591513483260737603/1177600000000000000) := imul_nn (142061207802845780529/4710400000000000000) (35591513483260737603/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2635151/524288) (2669169/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1295/256) (17009/524288) (by norm_num) hx4
  have hc4r : (3086344231/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1849237137/5000000000) := cos_encl2 _ (1295/256) (isub (3086344231/10000000000) (1849237137/5000000000) (imul_nn (1695758199/5000000000) (3393302107/10000000000) pt117.1 hd4.1 (by norm_num)) (imul_nx (-305172167/10000000000) (305172167/10000000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-951675903/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9291637171/10000000000) := sin_encl2 _ (1295/256) (iadd (-951675903/1000000000) (-9291637171/10000000000) (imul_py (-9406673207/10000000000) (-4700861497/5000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-110085823/10000000000) (110085823/10000000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3086344231/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1849237137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-951675903/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9291637171/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (707547309/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (442709023/2500000000) := imul_nn (707547309/5000000000) (442709023/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-455664123/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1065058267/2500000000) := imul_px (-455664123/1000000000) (-1065058267/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (7478274361/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4207594967/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3009505473/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5176978953/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (329855909591090009817/9420800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (82640935096338136023/2355200000000000000) := imul_nn (329855909591090009817/9420800000000000000) (82640935096338136023/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1886203/524288) (1925637/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7445/2048) (19717/524288) (by norm_num) hx5
  have hc5r : (-4492120781/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2155402153/2500000000) := cos_encl2 _ (7445/2048) (isub (-4492120781/5000000000) (-2155402153/2500000000) (imul_py (-1761207737/2000000000) (-8799811489/10000000000) pt118.1 hd5.1 (by norm_num)) (imul_nx (-178202877/10000000000) (178202877/10000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5069702099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404010449/10000000000) := sin_encl2 _ (7445/2048) (iadd (-5069702099/10000000000) (-4404010449/10000000000) (imul_py (-2369265851/5000000000) (-2367590423/5000000000) pt118.2 hd5.1 (by norm_num)) (imul_nx (-331170397/10000000000) (331170397/10000000000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4492120781/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2155402153/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5069702099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404010449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-764159/2000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3486723361/10000000000) := imul_px (-764159/2000000) (-3486723361/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-539007447/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-178105581/1000000000) := imul_px (-539007447/2500000000) (-178105581/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (3657479361/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4928466573/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4087520367/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6958034763/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (367222894977567676071/9420800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (184005455396254198353/4710400000000000000) := imul_nn (367222894977567676071/9420800000000000000) (184005455396254198353/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (335779/262144) (357725/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (2709/2048) (10973/262144) (by norm_num) hx6
  have hc6r : (1023570489/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2860843467/10000000000) := cos_encl2 _ (2709/2048) (isub (1023570489/5000000000) (2860843467/10000000000) (imul_nn (2452916811/10000000000) (1227533817/5000000000) pt119.1 hd6.1 (by norm_num)) (imul_px (-405775833/10000000000) (405775833/10000000000) pt119.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1916538057/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9796714653/10000000000) := sin_encl2 _ (2709/2048) (iadd (1916538057/2000000000) (9796714653/10000000000) (imul_nn (9685456159/10000000000) (9693948779/10000000000) pt119.2 hd6.1 (by norm_num)) (imul_px (-51382937/5000000000) (51382937/5000000000) pt119.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1023570489/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2860843467/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1916538057/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9796714653/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (747201107/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2208673/20000000) := imul_nn (747201107/10000000000) (2208673/20000000) hp6 hc6 (by norm_num)
  have hi6 : (3497656913/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (472713279/1250000000) := imul_nn (3497656913/10000000000) (472713279/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1101170117/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6032803073/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4677383821/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3176328531/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (398816230958844030429/9420800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (249795026401733115327/5888000000000000000) := imul_nn (398816230958844030429/9420800000000000000) (249795026401733115327/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4859155/1048576) (4954861/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (599/128) (47853/1048576) (by norm_num) hx7
  have hc7r : (-391537151/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (129501727/10000000000) := cos_encl2 _ (599/128) (isub (-391537151/5000000000) (129501727/10000000000) (imul_py (-326956523/10000000000) (-81654013/2500000000) pt120.1 hd7.1 (by norm_num)) (imul_nx (-456117779/10000000000) (456117779/10000000000) pt120.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-10009574589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249233119/250000000) := sin_encl2 _ (599/128) (iadd (-10009574589/10000000000) (-249233119/250000000) (imul_py (-9994653543/10000000000) (-4992122903/5000000000) pt120.2 hd7.1 (by norm_num)) (imul_nx (-7460523/5000000000) (7460523/5000000000) pt120.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-391537151/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (129501727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-10009574589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-249233119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-69628141/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (9211861/2000000000) := imul_px (-69628141/2500000000) (9211861/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3560060997/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1668276119/5000000000) := imul_px (-3560060997/10000000000) (-1668276119/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (128942747/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3039431189/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4118722409/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-6512880769/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (426183623408632438851/9420800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1067745404497594657779/23552000000000000000) := imul_nn (426183623408632438851/9420800000000000000) (1067745404497594657779/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1317017/1048576) (1419111/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (167/128) (51047/1048576) (by norm_num) hx8
  have hc8r : (1078494653/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (193717437/625000000) := cos_encl2 _ (167/128) (isub (1078494653/5000000000) (193717437/625000000) (imul_nn (328334503/1250000000) (1314896137/5000000000) pt121.1 hd8.1 (by norm_num)) (imul_px (-234843359/5000000000) (234843359/5000000000) pt121.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9508558153/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1955207813/2000000000) := sin_encl2 _ (167/128) (iadd (9508558153/10000000000) (1955207813/2000000000) (imul_nn (9636582261/10000000000) (9648014957/10000000000) pt121.2 hd8.1 (by norm_num)) (imul_px (-32006027/2500000000) (32006027/2500000000) pt121.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1078494653/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (193717437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9508558153/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1955207813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (669668223/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1026886273/10000000000) := imul_nn (669668223/10000000000) (1026886273/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (590413613/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3238892841/10000000000) := imul_nn (590413613/2000000000) (3238892841/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4795836127/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7105748651/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5285376753/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-409248491/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (112580843587360947771/2355200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1128224284297327744947/23552000000000000000) := imul_nn (112580843587360947771/2355200000000000000) (1128224284297327744947/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4004163/1048576) (4112061/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3963/1024) (53949/1048576) (by norm_num) hx9
  have hc9r : (-7804112223/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1777290693/2500000000) := cos_encl2 _ (3963/1024) (isub (-7804112223/10000000000) (-1777290693/2500000000) (imul_py (-466348459/625000000) (-7451699651/10000000000) pt122.1 hd9.1 (by norm_num)) (imul_nx (-342536879/10000000000) (342536879/10000000000) pt122.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3520795339/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3132493099/5000000000) := sin_encl2 _ (3963/1024) (iadd (-3520795339/5000000000) (-3132493099/5000000000) (imul_py (-66576943/100000000) (-415555161/625000000) pt122.2 hd9.1 (by norm_num)) (imul_nx (-191948189/5000000000) (191948189/5000000000) pt122.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-7804112223/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1777290693/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3520795339/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3132493099/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1214373677/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-8262601/40000000) := imul_px (-1214373677/5000000000) (-8262601/40000000) hp9 hc9 (by norm_num)
  have hi9 : (-2191440133/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1820364889/10000000000) := imul_px (-2191440133/10000000000) (-1820364889/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2367088773/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5040098401/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3738408443/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-5094352817/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (47191711739403088761/942080000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25702706212951343031/512000000000000000) := imul_nn (47191711739403088761/942080000000000000) (25702706212951343031/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6407629/1048576) (6520371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12625/2048) (56371/1048576) (by norm_num) hx10
  have hc10r : (9851734931/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4996669831/5000000000) := cos_encl2 _ (12625/2048) (isub (9851734931/10000000000) (4996669831/5000000000) (imul_nn (9915362851/10000000000) (4964855871/5000000000) pt123.1 hd10.1 (by norm_num)) (imul_nx (-795349/125000000) (795349/125000000) pt123.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3434763/20000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-162009257/2500000000) := sin_encl2 _ (12625/2048) (iadd (-3434763/20000000) (-162009257/2500000000) (imul_py (-1183564417/10000000000) (-1181854111/10000000000) pt123.2 hd10.1 (by norm_num)) (imul_px (-533817083/10000000000) (533817083/10000000000) pt123.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9851734931/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4996669831/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3434763/20000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-162009257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2697816809/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (735192111/2500000000) := imul_nn (2697816809/10000000000) (735192111/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-126344683/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1419677/80000000) := imul_px (-126344683/2500000000) (-1419677/80000000) hp10 hs10 (by norm_num)
  have hS10 : (2532452791/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1596173369/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3991097809/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2635906221/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (245725517027553447867/4710400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1231264070991147167451/23552000000000000000) := imul_nn (245725517027553447867/4710400000000000000) (1231264070991147167451/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1993341/1048576) (2110851/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (58755/1048576) (by norm_num) hx11
  have hc11r : (-1071521923/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1621033053/5000000000) := cos_encl2 _ (501/256) (isub (-1071521923/2500000000) (-1621033053/5000000000) (imul_py (-3013627/8000000) (-235070003/625000000) pt124.1 hd11.1 (by norm_num)) (imul_px (-259526971/5000000000) (259526971/5000000000) pt124.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4518859287/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9474418103/10000000000) := sin_encl2 _ (501/256) (iadd (4518859287/5000000000) (9474418103/10000000000) (imul_nn (9248797283/10000000000) (4631669697/5000000000) pt124.2 hd11.1 (by norm_num)) (imul_nx (-211078709/10000000000) (211078709/10000000000) pt124.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1071521923/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1621033053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4518859287/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9474418103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1199006163/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-105183661/1250000000) := imul_px (-1199006163/10000000000) (-105183661/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2345714853/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (265040907/1000000000) := imul_nn (2345714853/10000000000) (265040907/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (3865899419/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7139397557/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1127296153/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-655350843/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (509284102780508348913/9420800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1275942411813651410961/23552000000000000000) := imul_nn (509284102780508348913/9420800000000000000) (1275942411813651410961/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (497291/131072) (512501/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (7889/2048) (7605/131072) (by norm_num) hx12
  have hc12r : (-1591807461/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-449341629/625000000) := cos_encl2 _ (7889/2048) (isub (-1591807461/2000000000) (-449341629/625000000) (imul_py (-3790315867/5000000000) (-1513574327/2000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-378405571/10000000000) (378405571/10000000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-6961651261/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1517748371/2500000000) := sin_encl2 _ (7889/2048) (iadd (-6961651261/10000000000) (-1517748371/2500000000) (imul_py (-1630452823/2500000000) (-6510833453/10000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-439839969/10000000000) (439839969/10000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1591807461/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-449341629/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-6961651261/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1517748371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1062957091/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-22210941/125000000) := imul_px (-1062957091/5000000000) (-22210941/125000000) hp12 hc12 (by norm_num)
  have hi12 : (-929752719/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1500444977/10000000000) := imul_px (-929752719/5000000000) (-1500444977/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1739985237/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (5362522277/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-7495986203/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-4121848349/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (525688935760907225649/9420800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (131704250122173616911/2355200000000000000) := imul_nn (525688935760907225649/9420800000000000000) (131704250122173616911/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (45345/8192) (46327/8192) hx13r (by norm_num)
  have hd13 := dtrig _ (11459/2048) (491/8192) (by norm_num) hx13
  have hc13r : (3665453731/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2026485579/2500000000) := cos_encl2 _ (11459/2048) (isub (3665453731/5000000000) (2026485579/2500000000) (imul_nn (1542297353/2000000000) (7725363013/10000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-380579303/10000000000) (380579303/10000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3406368703/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58752693/100000000) := sin_encl2 _ (11459/2048) (iadd (-3406368703/5000000000) (-58752693/100000000) (imul_py (-1587426501/2500000000) (-3169150351/5000000000) pt126.2 hd13.1 (by norm_num)) (imul_px (-231515701/5000000000) (231515701/5000000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (3665453731/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (2026485579/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3406368703/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-58752693/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1732065717/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (2075015763/10000000000) := imul_nn (1732065717/10000000000) (2075015763/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1743972133/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-277628727/2000000000) := imul_px (-1743972133/10000000000) (-277628727/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (1736025477/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (185938451/250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-144374349/156250000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-344374499/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp76 rp77 h1 h2
  have hx14r : (6760967984522306229/117760000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (169386905054914110063/2944000000000000000) := imul_nn (6760967984522306229/117760000000000000) (169386905054914110063/2944000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (226607/262144) (259025/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1897/2048) (16209/262144) (by norm_num) hx14
  have hc14r : (1375609567/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (6502480977/10000000000) := cos_encl2 _ (1897/2048) (isub (1375609567/2500000000) (6502480977/10000000000) (imul_nn (1499179227/2500000000) (6008202337/10000000000) pt127.1 hd14.1 (by norm_num)) (imul_px (-6178483/125000000) (6178483/125000000) pt127.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1901764677/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2091335853/2500000000) := sin_encl2 _ (1897/2048) (iadd (1901764677/2500000000) (2091335853/2500000000) (imul_nn (7978560447/10000000000) (7993841673/10000000000) pt127.2 hd14.1 (by norm_num)) (imul_px (-371501739/10000000000) (371501739/10000000000) pt127.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1375609567/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6502480977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1901764677/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2091335853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (311743863/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (400072617/2500000000) := imul_nn (311743863/2500000000) (400072617/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (430982367/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1029374739/5000000000) := imul_nn (430982367/2500000000) (1029374739/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (2359513203/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2259457127/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1879007217/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1725621253/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp79 rp80 h1 h2
  have hx15r : (555017596765906592721/9420800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (5431724582468041143/92000000000000000) := imul_nn (555017596765906592721/9420800000000000000) (5431724582468041143/92000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (2480289/1048576) (2613087/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (2487/1024) (66399/1048576) (by norm_num) hx15
  have hc15r : (-797894627/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3567746817/5000000000) := cos_encl2 _ (2487/1024) (isub (-797894627/1000000000) (-3567746817/5000000000) (imul_py (-7564803299/10000000000) (-1509927321/2000000000) pt128.1 hd15.1 (by norm_num)) (imul_px (-414142971/10000000000) (414142971/10000000000) pt128.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (6048025861/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (140383813/200000000) := sin_encl2 _ (2487/1024) (iadd (6048025861/10000000000) (140383813/200000000) (imul_nn (6527052059/10000000000) (1635041113/2500000000) pt128.2 hd15.1 (by norm_num)) (imul_nx (-239513099/5000000000) (239513099/5000000000) pt128.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-797894627/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3567746817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (6048025861/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (140383813/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-118311609/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1555508653/10000000000) := imul_px (-118311609/625000000) (-1555508653/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (329611273/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (41632151/250000000) := imul_nn (329611273/2500000000) (41632151/250000000) hp15 hs15 (by norm_num)
  have hS15 : (1413020331/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1496463971/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-193674493/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-892978233/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-3507337433/10000000000) (-1236392789/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-135118746797/10000000000) (-38853766523/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-354934827/125000000) (-4666525959/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-16702087039/1000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-63422789107/10000000000) := iadd (-16702087039/1000000000) (-63422789107/10000000000) (iadd (-13862608423/1000000000) (-2505634957/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6148096337/1000000000) (81564180371/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (781355953/10000000000) (581023479/2000000000) hM hI15 (by norm_num)
  have f3 := icmul (988833819/500000000) (124896453/50000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (268772443/80000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (142570328409/10000000000) := isub (268772443/80000000) (142570328409/10000000000) (isub (2343033839/400000000) (162347004789/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (136107007/2000000000) (221834267/2500000000) hM hr15 (by norm_num)
  have u2 := imul_nn (14341491171/5000000000) (36306304347/10000000000) hT hi15 (by norm_num)
  have hY := iadd (29363517377/10000000000) (7438728283/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-41270577483/10000000000) (-8460084439/2500000000) hT hr15 (by norm_num)
  have v2 := imul_py (-48787677/625000000) (-576819727/10000000000) hM hi15 (by norm_num)
  have hYI := isub (-10173439439/2500000000) (-8264933731/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2377920091707/5000000000) (-2367596780909/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1699621781/1250000000) (13626151707/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (736563455903/10000000000) (180054753359/2000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (448171599/2500000000) (1134572011/2500000000) hwi hi15 (by norm_num)
  have hZ := iadd (738356142299/10000000000) (904812054839/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2579411093/5000000000) (-2115021109/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-24749482081/312500000) (-156077317781/2500000000) hw hi15 (by norm_num)
  have hZI := isub (309575224469/5000000000) (789868405483/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-18151571253/1000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-73077814157/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (53566147553/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (20913170637/1250000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (73077814157/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (73077814157/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (53566147553/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (17/32) (9/16) (513477/23552) (1990177/8388608) (73077814157/10000000000) (53566147553/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (255639/11776) ≤ t) (h4 : t ≤ (1024755/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (255639/11776) ≤ t ∧ t ≤ (1024755/47104) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp129 rp130 h1 h2
  have hx2r : (88597726045462889973/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (71030603901561744567/4710400000000000000) := imul_nn (88597726045462889973/5888000000000000000) (71030603901561744567/4710400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2601303/1048576) (2635433/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2557/1024) (17065/1048576) (by norm_num) hx2
  have hc2r : (-8091648059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493439387/625000000) := cos_encl2 _ (2557/1024) (isub (-8091648059/10000000000) (-493439387/625000000) (imul_py (-1998467109/2500000000) (-1598561963/2000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-97779623/10000000000) (97779623/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5877275243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6138262559/10000000000) := sin_encl2 _ (2557/1024) (iadd (5877275243/10000000000) (6138262559/10000000000) (imul_nn (6007371073/10000000000) (6008166729/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-13009583/1000000000) (13009583/1000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8091648059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-493439387/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5877275243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6138262559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-17122127/31250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-261569519/500000000) := imul_px (-17122127/31250000) (-261569519/500000000) hp2 hc2 (by norm_num)
  have hi2 : (973597327/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4156388823/10000000000) := imul_nn (973597327/2500000000) (4156388823/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14127873/31250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (238430481/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (973597327/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4156388823/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp131 rp132 h1 h2
  have hx3r : (140424073431294358371/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (225161687175000014049/9420800000000000000) := imul_nn (140424073431294358371/5888000000000000000) (225161687175000014049/9420800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5242501/1048576) (5296507/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2573/512) (27003/1048576) (by norm_num) hx3
  have hc3r : (2833128571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831041731/2500000000) := cos_encl2 _ (2573/512) (isub (2833128571/10000000000) (831041731/2500000000) (imul_nn (1539068623/5000000000) (3079158249/10000000000) pt42.1 hd3.1 (by norm_num)) (imul_nx (-9800347/400000000) (9800347/400000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9593430727/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4715843301/5000000000) := sin_encl2 _ (2573/512) (iadd (-9593430727/10000000000) (-4715843301/5000000000) (imul_py (-1902827207/2000000000) (-4755490647/5000000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-19823673/2500000000) (19823673/2500000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2833128571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (831041731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9593430727/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4715843301/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (737811517/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1791852497/10000000000) := imul_nn (737811517/5000000000) (1791852497/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1292806077/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2456227039/5000000000) := imul_px (-1292806077/2500000000) (-2456227039/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2998271197/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6560462117/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-255367/2000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-151213051/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp133 rp134 h1 h2
  have hx4r : (177195452091044652081/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (14206120780303249089/471040000000000000) := imul_nn (177195452091044652081/5888000000000000000) (14206120780303249089/471040000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2601303/524288) (2635433/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2557/512) (17065/524288) (by norm_num) hx4
  have hc4r : (2466258723/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3093041489/10000000000) := cos_encl2 _ (2557/512) (isub (2466258723/10000000000) (3093041489/10000000000) (imul_nn (1389456849/5000000000) (1390193257/5000000000) pt45.1 hd4.1 (by norm_num)) (imul_nx (-12506199/400000000) (12506199/400000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-303006169/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-594382003/625000000) := sin_encl2 _ (2557/512) (iadd (-303006169/312500000) (-594382003/625000000) (imul_py (-9605698873/10000000000) (-9600610583/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-18099707/2000000000) (18099707/2000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2466258723/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3093041489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-303006169/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-594382003/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (108284269/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (709083123/5000000000) := imul_nn (108284269/1000000000) (709083123/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2222863793/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-130485541/312500000) := imul_px (-2222863793/5000000000) (-130485541/312500000) hp4 hs4 (by norm_num)
  have hS4 : (1769846271/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7978628363/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2861281293/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4931602567/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp135 rp136 h1 h2
  have hx5r : (411435098496502378713/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (32985590959146363549/942080000000000000) := imul_nn (411435098496502378713/11776000000000000000) (32985590959146363549/942080000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1846783/524288) (1886209/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7291/2048) (19713/524288) (by norm_num) hx5
  have hc5r : (-580620203/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1795577187/2000000000) := cos_encl2 _ (7291/2048) (isub (-580620203/625000000) (-1795577187/2000000000) (imul_py (-4568566973/5000000000) (-9130675237/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-76394651/5000000000) (76394651/5000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4407144657/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-464645969/1250000000) := sin_encl2 _ (7291/2048) (iadd (-4407144657/10000000000) (-464645969/1250000000) (imul_py (-507949051/1250000000) (-4060720001/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-343552249/10000000000) (343552249/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-580620203/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1795577187/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4407144657/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-464645969/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3757003797/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1726356421/5000000000) := imul_px (-3757003797/10000000000) (-1726356421/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1782324651/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-714773663/5000000000) := imul_px (-1782324651/10000000000) (-714773663/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3322381287/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4525915521/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7504887237/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6361149893/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp137 rp138 h1 h2
  have hx6r : (458043598953751985319/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (73444578995588301339/1884160000000000000) := imul_nn (458043598953751985319/11776000000000000000) (73444578995588301339/1884160000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (627703/524288) (671753/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1269/1024) (22025/524288) (by norm_num) hx6
  have hc6r : (1427446449/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (228262363/625000000) := cos_encl2 _ (1269/1024) (isub (1427446449/5000000000) (228262363/625000000) (imul_nn (1626054633/5000000000) (10171817/31250000) pt51.1 hd6.1 (by norm_num)) (imul_px (-24826023/625000000) (24826023/625000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9310343723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (479608323/500000000) := sin_encl2 _ (1269/1024) (iadd (9310343723/10000000000) (479608323/500000000) (imul_nn (944708339/1000000000) (9455426793/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-136739667/10000000000) (136739667/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1427446449/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (228262363/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9310343723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (479608323/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (492643059/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (266608749/2000000000) := imul_nn (492643059/5000000000) (266608749/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (1606601851/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (437639819/1250000000) := imul_nn (1606601851/5000000000) (437639819/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (861533481/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2929479633/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-858336707/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2860031341/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp139 rp140 h1 h2
  have hx7r : (497450524594112393181/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (99704057739804516501/2355200000000000000) := imul_nn (497450524594112393181/11776000000000000000) (99704057739804516501/2355200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4763947/1048576) (4859605/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4699/1024) (47829/1048576) (by norm_num) hx7
  have hc7r : (-842368399/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12158437/156250000) := cos_encl2 _ (4699/1024) (isub (-842368399/5000000000) (-12158437/156250000) (imul_py (-1232079241/10000000000) (-49231901/400000000) pt54.1 hd7.1 (by norm_num)) (imul_nx (-452657557/10000000000) (452657557/10000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-998000797/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971457199/2000000000) := sin_encl2 _ (4699/1024) (iadd (-998000797/1000000000) (-1971457199/2000000000) (imul_py (-9923808783/10000000000) (-4956742591/5000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-56199187/10000000000) (56199187/10000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-842368399/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-12158437/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-998000797/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1971457199/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-281925681/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-245064599/10000000000) := imul_px (-281925681/5000000000) (-245064599/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-334013069/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-3104418159/10000000000) := imul_px (-334013069/1000000000) (-3104418159/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3743816043/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5613894667/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-305272569/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-11928899/20000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp141 rp142 h1 h2
  have hx8r : (531586356273252572739/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (426183623409006679377/9420800000000000000) := imul_nn (531586356273252572739/11776000000000000000) (426183623409006679377/9420800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1215033/1048576) (1317319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2473/2048) (51143/1048576) (by norm_num) hx8
  have hc8r : (3093257581/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004648727/5000000000) := cos_encl2 _ (2473/2048) (isub (3093257581/10000000000) (2004648727/5000000000) (imul_nn (887291061/2500000000) (3553390791/10000000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-455906663/10000000000) (455906663/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1145368039/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2380171739/2500000000) := sin_encl2 _ (2473/2048) (iadd (1145368039/1250000000) (2380171739/2500000000) (imul_nn (4668128281/5000000000) (4673687353/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_px (-693249/40000000) (693249/40000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3093257581/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2004648727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1145368039/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2380171739/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (899924663/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1244745013/10000000000) := imul_nn (899924663/10000000000) (1244745013/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2665784973/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (184739779/625000000) := imul_nn (2665784973/10000000000) (184739779/625000000) hp8 hs8 (by norm_num)
  have hS8 : (2321870353/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (21433249/31250000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1241507313/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-752153259/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp143 rp144 h1 h2
  have hx9r : (140424073431353666619/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (450323374349818236561/9420800000000000000) := imul_nn (140424073431353666619/2944000000000000000) (450323374349818236561/9420800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3896605/1048576) (4004579/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1929/512) (53987/1048576) (by norm_num) hx9
  have hc9r : (-2101378971/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7791465801/10000000000) := cos_encl2 _ (1929/512) (isub (-2101378971/2500000000) (-7791465801/10000000000) (imul_py (-2025965323/2500000000) (-8093120393/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-4713353/156250000) (4713353/156250000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-784524653/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169811271/312500000) := sin_encl2 _ (1929/512) (iadd (-784524653/1250000000) (-169811271/312500000) (imul_py (-5858961697/10000000000) (-5851196199/10000000000) pt60.2 hd9.1 (by norm_num)) (imul_nx (-417235527/10000000000) (417235527/10000000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2101378971/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7791465801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-784524653/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-169811271/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2442323289/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2113671091/10000000000) := imul_px (-2442323289/10000000000) (-2113671091/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-364724851/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1474126419/10000000000) := imul_px (-364724851/2000000000) (-1474126419/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2201417417/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4744968589/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6789653507/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-896547891/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp145 rp146 h1 h2
  have hx10r : (58863055058766564729/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (10259067769443598653/204800000000000000) := imul_nn (58863055058766564729/1177600000000000000) (10259067769443598653/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6294925/1048576) (6407795/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12405/2048) (56435/1048576) (by norm_num) hx10
  have hc10r : (120135407/125000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1233276263/1250000000) := cos_encl2 _ (12405/2048) (isub (120135407/125000000) (1233276263/1250000000) (imul_nn (9731463929/10000000000) (1949115747/2000000000) pt63.1 hd10.1 (by norm_num)) (imul_nx (-120631369/10000000000) (120631369/10000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1382936551/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-214200111/1250000000) := sin_encl2 _ (12405/2048) (iadd (-1382936551/5000000000) (-214200111/1250000000) (imul_py (-2241360109/10000000000) (-2238113881/10000000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-524512993/10000000000) (524512993/10000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (120135407/125000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1233276263/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1382936551/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-214200111/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (489824781/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1350891829/5000000000) := imul_nn (489824781/2000000000) (1350891829/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-757412489/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-436676101/10000000000) := imul_px (-757412489/10000000000) (-436676101/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2325270661/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7446752247/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1886766499/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1229853889/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp147 rp148 h1 h2
  have hx11r : (306497774821331615163/5888000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (491451034055481751113/9420800000000000000) := imul_nn (306497774821331615163/5888000000000000000) (491451034055481751113/9420800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1876071/1048576) (1993625/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3779/2048) (58777/1048576) (by norm_num) hx11
  have hc11r : (-3249439921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-86641917/400000000) := cos_encl2 _ (3779/2048) (isub (-3249439921/10000000000) (-86641917/400000000) (imul_py (-677468143/2500000000) (-1352807637/5000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-539567349/10000000000) (539567349/10000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1182350919/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9777728859/10000000000) := sin_encl2 _ (3779/2048) (iadd (1182350919/1250000000) (9777728859/10000000000) (imul_nn (4805353431/5000000000) (9625829349/10000000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-15189951/1000000000) (15189951/1000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3249439921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-86641917/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1182350919/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9777728859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-843384111/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-260802007/5000000000) := imul_px (-843384111/10000000000) (-260802007/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (569441681/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2537785391/10000000000) := imul_nn (569441681/2500000000) (2537785391/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3807157211/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6925148233/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-658662409/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-476326033/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp149 rp150 h1 h2
  have hx12r : (635239051044914998257/11776000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (509284102780883409243/9420800000000000000) := imul_nn (635239051044914998257/11776000000000000000) (509284102780883409243/9420800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (30127/8192) (31081/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (7651/2048) (477/8192) (by norm_num) hx12
  have hc12r : (-2152927389/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3972824371/5000000000) := cos_encl2 _ (7651/2048) (isub (-2152927389/2500000000) (-3972824371/5000000000) (imul_py (-8285702207/10000000000) (-8271656091/10000000000) pt69.1 hd12.1 (by norm_num)) (imul_nx (-326007349/10000000000) (326007349/10000000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-6081307623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106904221/10000000000) := sin_encl2 _ (7651/2048) (iadd (-6081307623/10000000000) (-5106904221/10000000000) (imul_py (-2799425787/5000000000) (-558936027/1000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-482456049/10000000000) (482456049/10000000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2152927389/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3972824371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-6081307623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-5106904221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1064192539/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-72681731/400000000) := imul_px (-1064192539/5000000000) (-72681731/400000000) hp12 hc12 (by norm_num)
  have hi12 : (-187874491/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-116786763/1000000000) := imul_px (-187874491/1250000000) (-116786763/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (1678772133/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2554052479/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-8465369/12500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-709899559/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp151 rp152 h1 h2
  have hx13r : (655701088791870067761/11776000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (52568893576128249093/942080000000000000) := imul_nn (655701088791870067761/11776000000000000000) (52568893576128249093/942080000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5678721/1048576) (5804415/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5607/1024) (62847/1048576) (by norm_num) hx13
  have hc13r : (6466824053/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3672732113/5000000000) := cos_encl2 _ (5607/1024) (isub (6466824053/10000000000) (3672732113/5000000000) (imul_nn (862492047/1250000000) (6912351903/10000000000) pt72.1 hd13.1 (by norm_num)) (imul_nx (-433112323/10000000000) (433112323/10000000000) pt72.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7640594331/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6799023413/10000000000) := sin_encl2 _ (5607/1024) (iadd (-7640594331/10000000000) (-6799023413/10000000000) (imul_py (-7226298581/10000000000) (-7213319163/10000000000) pt72.2 hd13.1 (by norm_num)) (imul_px (-1657183/40000000) (1657183/40000000) pt72.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (6466824053/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3672732113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7640594331/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6799023413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1410220131/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (867753609/5000000000) := imul_nn (1410220131/10000000000) (867753609/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1805237383/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-296532567/2000000000) := imul_px (-1805237383/10000000000) (-296532567/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (386124033/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (427725761/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-8577532583/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-503216063/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp153 rp154 h1 h2
  have hx14r : (8433074708565939381/147200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (67609679845269996069/1177600000000000000) := imul_nn (8433074708565939381/147200000000000000) (67609679845269996069/1177600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (48563/65536) (56653/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (411/512) (4045/65536) (by norm_num) hx14
  have hc14r : (6490253191/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (7391365151/10000000000) := cos_encl2 _ (411/512) (isub (6490253191/10000000000) (7391365151/10000000000) (imul_nn (277367699/400000000) (6947425867/10000000000) pt75.1 hd14.1 (by norm_num)) (imul_px (-110984821/2500000000) (110984821/2500000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (6750076631/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1524278457/2000000000) := sin_encl2 _ (411/512) (iadd (6750076631/10000000000) (1524278457/2000000000) (imul_nn (3589442137/5000000000) (3596292321/5000000000) pt75.2 hd14.1 (by norm_num)) (imul_px (-428807643/10000000000) (428807643/10000000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6490253191/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7391365151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (6750076631/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1524278457/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (677201251/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (418762673/2500000000) := imul_nn (677201251/5000000000) (418762673/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (352155779/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1727180049/10000000000) := imul_nn (352155779/2500000000) (1727180049/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (2221697383/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2129665717/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-7168909467/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3304980581/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp155 rp156 h1 h2
  have hx15r : (692283245359327817169/11776000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2168037487368290109/36800000000000000) := imul_nn (692283245359327817169/11776000000000000000) (2168037487368290109/36800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (2347725/1048576) (2480435/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (4715/2048) (66355/1048576) (by norm_num) hx15
  have hc15r : (-7150434587/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239035337/2000000000) := cos_encl2 _ (4715/2048) (isub (-7150434587/10000000000) (-1239035337/2000000000) (imul_py (-6679492631/10000000000) (-6666118641/10000000000) pt78.1 hd15.1 (by norm_num)) (imul_px (-117735489/2500000000) (117735489/2500000000) pt78.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (7004481917/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (7864753511/10000000000) := sin_encl2 _ (4715/2048) (iadd (7004481917/10000000000) (7864753511/10000000000) (imul_nn (7427167287/10000000000) (7442068141/10000000000) pt78.2 hd15.1 (by norm_num)) (imul_nx (-42268537/1000000000) (42268537/1000000000) pt78.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-7150434587/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239035337/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (7004481917/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (7864753511/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-389691963/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1240935481/10000000000) := imul_px (-389691963/2500000000) (-1240935481/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (1403044753/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (428621673/2500000000) := imul_nn (1403044753/10000000000) (428621673/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1442313457/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (7277727387/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-2882932357/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1590493889/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-796001433/2500000000) (-1171879683/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-125437302459/10000000000) (-3452719661/1000000000) hT hI15 (by norm_num)
  have e3 := icmul (-1169075889/500000000) (-3722806443/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-152002825971/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-13578277127/2500000000) := iadd (-152002825971/10000000000) (-13578277127/2500000000) (iadd (-128621308191/10000000000) (-35699076293/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (31310425427/5000000000) (15832811499/1000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (323069071/5000000000) (2522565813/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (4209134259/2000000000) (1285865019/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (34380984661/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (136636305553/10000000000) := isub (34380984661/10000000000) (136636305553/10000000000) (isub (60098285041/10000000000) (9855123553/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (504130039/10000000000) (85245117/1250000000) hM hr15 (by norm_num)
  have u2 := imul_nn (30457961753/10000000000) (37298930241/10000000000) hT hi15 (by norm_num)
  have hY := iadd (1935130737/625000000) (37980891177/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-33911242149/10000000000) (-26938816697/10000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-93760991/1250000000) (-56998693/1000000000) hM hi15 (by norm_num)
  have hYI := isub (-33341255219/10000000000) (-26188728769/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4735466999319/10000000000) (-942972793103/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1356779679/500000000) (20395461373/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (585084198289/10000000000) (29525974891/400000000) hw hr15 (by norm_num)
  have g2 := imul_nn (3807245219/10000000000) (6993549421/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (147222860877/2500000000) (23285716303/312500000) g1 g2 (by norm_num)
  have g3 := imul_px (-6358357903/10000000000) (-3367352087/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-405944757537/5000000000) (-82689564349/1250000000) hw hi15 (by norm_num)
  have hZI := isub (655158156889/10000000000) (808522162987/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-16772165243/1000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-13130894301/2000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (51115116583/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (78899361479/5000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13130894301/2000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (13130894301/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (51115116583/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (9/16) (19/32) (1024755/47104) (1828685/8388608) (13130894301/2000000000) (51115116583/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (255639/11776) ≤ t) (h4 : t ≤ (1024755/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (255639/11776) ≤ t ∧ t ≤ (1024755/47104) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp157 rp158 h1 h2
  have hx2r : (88597726045462889973/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (71030603901561744567/4710400000000000000) := imul_nn (88597726045462889973/5888000000000000000) (71030603901561744567/4710400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2601303/1048576) (2635433/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2557/1024) (17065/1048576) (by norm_num) hx2
  have hc2r : (-8091648059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493439387/625000000) := cos_encl2 _ (2557/1024) (isub (-8091648059/10000000000) (-493439387/625000000) (imul_py (-1998467109/2500000000) (-1598561963/2000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-97779623/10000000000) (97779623/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5877275243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6138262559/10000000000) := sin_encl2 _ (2557/1024) (iadd (5877275243/10000000000) (6138262559/10000000000) (imul_nn (6007371073/10000000000) (6008166729/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-13009583/1000000000) (13009583/1000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8091648059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-493439387/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5877275243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6138262559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2680837681/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1023858493/2000000000) := imul_px (-2680837681/5000000000) (-1023858493/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (3810940571/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2033663037/5000000000) := imul_nn (3810940571/10000000000) (2033663037/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2319162319/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (976141507/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3810940571/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2033663037/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp159 rp160 h1 h2
  have hx3r : (140424073431294358371/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (225161687175000014049/9420800000000000000) := imul_nn (140424073431294358371/5888000000000000000) (225161687175000014049/9420800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5242501/1048576) (5296507/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2573/512) (27003/1048576) (by norm_num) hx3
  have hc3r : (2833128571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831041731/2500000000) := cos_encl2 _ (2573/512) (isub (2833128571/10000000000) (831041731/2500000000) (imul_nn (1539068623/5000000000) (3079158249/10000000000) pt42.1 hd3.1 (by norm_num)) (imul_nx (-9800347/400000000) (9800347/400000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9593430727/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4715843301/5000000000) := sin_encl2 _ (2573/512) (iadd (-9593430727/10000000000) (-4715843301/5000000000) (imul_py (-1902827207/2000000000) (-4755490647/5000000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-19823673/2500000000) (19823673/2500000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2833128571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (831041731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9593430727/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4715843301/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (285164423/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (69255171/400000000) := imul_nn (285164423/2000000000) (69255171/400000000) hp3 hc3 (by norm_num)
  have hi3 : (-2498350341/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2373331637/5000000000) := imul_px (-2498350341/5000000000) (-2373331637/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (6064146753/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (661208681/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1185760111/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1698343/25000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp161 rp162 h1 h2
  have hx4r : (177195452091044652081/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (14206120780303249089/471040000000000000) := imul_nn (177195452091044652081/5888000000000000000) (14206120780303249089/471040000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2601303/524288) (2635433/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2557/512) (17065/524288) (by norm_num) hx4
  have hc4r : (2466258723/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3093041489/10000000000) := cos_encl2 _ (2557/512) (isub (2466258723/10000000000) (3093041489/10000000000) (imul_nn (1389456849/5000000000) (1390193257/5000000000) pt45.1 hd4.1 (by norm_num)) (imul_nx (-12506199/400000000) (12506199/400000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-303006169/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-594382003/625000000) := sin_encl2 _ (2557/512) (iadd (-303006169/312500000) (-594382003/625000000) (imul_py (-9605698873/10000000000) (-9600610583/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-18099707/2000000000) (18099707/2000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2466258723/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3093041489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-303006169/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-594382003/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1036933707/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (339510167/2500000000) := imul_nn (1036933707/10000000000) (339510167/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-4257243379/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1999254103/5000000000) := imul_px (-4257243379/10000000000) (-1999254103/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (355054023/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3985063739/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-544300349/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2338922703/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp163 rp164 h1 h2
  have hx5r : (411435098496502378713/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (32985590959146363549/942080000000000000) := imul_nn (411435098496502378713/11776000000000000000) (32985590959146363549/942080000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1846783/524288) (1886209/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7291/2048) (19713/524288) (by norm_num) hx5
  have hc5r : (-580620203/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1795577187/2000000000) := cos_encl2 _ (7291/2048) (isub (-580620203/625000000) (-1795577187/2000000000) (imul_py (-4568566973/5000000000) (-9130675237/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-76394651/5000000000) (76394651/5000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4407144657/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-464645969/1250000000) := sin_encl2 _ (7291/2048) (iadd (-4407144657/10000000000) (-464645969/1250000000) (imul_py (-507949051/1250000000) (-4060720001/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-343552249/10000000000) (343552249/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-580620203/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1795577187/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4407144657/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-464645969/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3572718833/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1641676841/5000000000) := imul_px (-3572718833/10000000000) (-1641676841/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-423724941/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1359426541/10000000000) := imul_px (-423724941/2500000000) (-1359426541/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3528361627/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1171693449/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3568951627/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6037271947/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp165 rp166 h1 h2
  have hx6r : (458043598953751985319/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (73444578995588301339/1884160000000000000) := imul_nn (458043598953751985319/11776000000000000000) (73444578995588301339/1884160000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (627703/524288) (671753/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1269/1024) (22025/524288) (by norm_num) hx6
  have hc6r : (1427446449/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (228262363/625000000) := cos_encl2 _ (1269/1024) (isub (1427446449/5000000000) (228262363/625000000) (imul_nn (1626054633/5000000000) (10171817/31250000) pt51.1 hd6.1 (by norm_num)) (imul_px (-24826023/625000000) (24826023/625000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9310343723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (479608323/500000000) := sin_encl2 _ (1269/1024) (iadd (9310343723/10000000000) (479608323/500000000) (imul_nn (944708339/1000000000) (9455426793/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-136739667/10000000000) (136739667/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1427446449/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (228262363/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9310343723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (479608323/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (931633473/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1260454609/10000000000) := imul_nn (931633473/10000000000) (1260454609/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (607646463/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1655234883/5000000000) := imul_nn (607646463/2000000000) (1655234883/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (44599951/100000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1189445681/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4099670939/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2726802181/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp167 rp168 h1 h2
  have hx7r : (497450524594112393181/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (99704057739804516501/2355200000000000000) := imul_nn (497450524594112393181/11776000000000000000) (99704057739804516501/2355200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4763947/1048576) (4859605/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4699/1024) (47829/1048576) (by norm_num) hx7
  have hc7r : (-842368399/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12158437/156250000) := cos_encl2 _ (4699/1024) (isub (-842368399/5000000000) (-12158437/156250000) (imul_py (-1232079241/10000000000) (-49231901/400000000) pt54.1 hd7.1 (by norm_num)) (imul_nx (-452657557/10000000000) (452657557/10000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-998000797/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971457199/2000000000) := sin_encl2 _ (4699/1024) (iadd (-998000797/1000000000) (-1971457199/2000000000) (imul_py (-9923808783/10000000000) (-4956742591/5000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-56199187/10000000000) (56199187/10000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-842368399/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-12158437/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-998000797/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1971457199/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-132646361/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-115303163/5000000000) := imul_px (-132646361/2500000000) (-115303163/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3143070751/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1460632153/5000000000) := imul_px (-3143070751/10000000000) (-1460632153/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (491176207/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5716622079/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-724274169/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5648066487/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp169 rp170 h1 h2
  have hx8r : (531586356273252572739/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (426183623409006679377/9420800000000000000) := imul_nn (531586356273252572739/11776000000000000000) (426183623409006679377/9420800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1215033/1048576) (1317319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2473/2048) (51143/1048576) (by norm_num) hx8
  have hc8r : (3093257581/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004648727/5000000000) := cos_encl2 _ (2473/2048) (isub (3093257581/10000000000) (2004648727/5000000000) (imul_nn (887291061/2500000000) (3553390791/10000000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-455906663/10000000000) (455906663/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1145368039/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2380171739/2500000000) := sin_encl2 _ (2473/2048) (iadd (1145368039/1250000000) (2380171739/2500000000) (imul_nn (4668128281/5000000000) (4673687353/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_px (-693249/40000000) (693249/40000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3093257581/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2004648727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1145368039/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2380171739/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (52706549/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1166430297/10000000000) := imul_nn (52706549/625000000) (1166430297/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1249031899/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2769866253/10000000000) := imul_nn (1249031899/5000000000) (2769866253/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (119317861/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (860381547/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1186169473/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1439100117/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp171 rp172 h1 h2
  have hx9r : (140424073431353666619/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (450323374349818236561/9420800000000000000) := imul_nn (140424073431353666619/2944000000000000000) (450323374349818236561/9420800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3896605/1048576) (4004579/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1929/512) (53987/1048576) (by norm_num) hx9
  have hc9r : (-2101378971/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7791465801/10000000000) := cos_encl2 _ (1929/512) (isub (-2101378971/2500000000) (-7791465801/10000000000) (imul_py (-2025965323/2500000000) (-8093120393/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-4713353/156250000) (4713353/156250000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-784524653/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169811271/312500000) := sin_encl2 _ (1929/512) (iadd (-784524653/1250000000) (-169811271/312500000) (imul_py (-5858961697/10000000000) (-5851196199/10000000000) pt60.2 hd9.1 (by norm_num)) (imul_nx (-417235527/10000000000) (417235527/10000000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2101378971/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7791465801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-784524653/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-169811271/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2280253281/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-986705129/5000000000) := imul_px (-2280253281/10000000000) (-986705129/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-851305233/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-27526101/200000000) := imul_px (-851305233/5000000000) (-27526101/200000000) hp9 hs9 (by norm_num)
  have hS9 : (2492461159/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2454821059/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3223644179/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1063626321/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp173 rp174 h1 h2
  have hx10r : (58863055058766564729/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (10259067769443598653/204800000000000000) := imul_nn (58863055058766564729/1177600000000000000) (10259067769443598653/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6294925/1048576) (6407795/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12405/2048) (56435/1048576) (by norm_num) hx10
  have hc10r : (120135407/125000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1233276263/1250000000) := cos_encl2 _ (12405/2048) (isub (120135407/125000000) (1233276263/1250000000) (imul_nn (9731463929/10000000000) (1949115747/2000000000) pt63.1 hd10.1 (by norm_num)) (imul_nx (-120631369/10000000000) (120631369/10000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1382936551/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-214200111/1250000000) := sin_encl2 _ (12405/2048) (iadd (-1382936551/5000000000) (-214200111/1250000000) (imul_py (-2241360109/10000000000) (-2238113881/10000000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-524512993/10000000000) (524512993/10000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (120135407/125000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1233276263/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1382936551/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-214200111/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (569771477/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (502840917/2000000000) := imul_nn (569771477/2500000000) (502840917/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-176206739/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-406358513/10000000000) := imul_px (-176206739/2500000000) (-406358513/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4771547067/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7423846703/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3576057657/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-4660863797/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp175 rp176 h1 h2
  have hx11r : (306497774821331615163/5888000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (491451034055481751113/9420800000000000000) := imul_nn (306497774821331615163/5888000000000000000) (491451034055481751113/9420800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1876071/1048576) (1993625/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3779/2048) (58777/1048576) (by norm_num) hx11
  have hc11r : (-3249439921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-86641917/400000000) := cos_encl2 _ (3779/2048) (isub (-3249439921/10000000000) (-86641917/400000000) (imul_py (-677468143/2500000000) (-1352807637/5000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-539567349/10000000000) (539567349/10000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1182350919/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9777728859/10000000000) := sin_encl2 _ (3779/2048) (iadd (1182350919/1250000000) (9777728859/10000000000) (imul_nn (4805353431/5000000000) (9625829349/10000000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-15189951/1000000000) (15189951/1000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3249439921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-86641917/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1182350919/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9777728859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-6113247/78125000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-483946483/10000000000) := imul_px (-6113247/78125000) (-483946483/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2113321919/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (470913767/2000000000) := imul_nn (2113321919/10000000000) (470913767/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (3989051451/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (346995011/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1007758679/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1153147481/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp177 rp178 h1 h2
  have hx12r : (635239051044914998257/11776000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (509284102780883409243/9420800000000000000) := imul_nn (635239051044914998257/11776000000000000000) (509284102780883409243/9420800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (30127/8192) (31081/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (7651/2048) (477/8192) (by norm_num) hx12
  have hc12r : (-2152927389/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3972824371/5000000000) := cos_encl2 _ (7651/2048) (isub (-2152927389/2500000000) (-3972824371/5000000000) (imul_py (-8285702207/10000000000) (-8271656091/10000000000) pt69.1 hd12.1 (by norm_num)) (imul_nx (-326007349/10000000000) (326007349/10000000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-6081307623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106904221/10000000000) := sin_encl2 _ (7651/2048) (iadd (-6081307623/10000000000) (-5106904221/10000000000) (imul_py (-2799425787/5000000000) (-558936027/1000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-482456049/10000000000) (482456049/10000000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2152927389/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3972824371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-6081307623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-5106904221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-984681669/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-840641371/5000000000) := imul_px (-984681669/5000000000) (-840641371/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1390699977/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-270152577/2500000000) := imul_px (-1390699977/10000000000) (-270152577/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (2019688113/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2629308739/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1607373343/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-338690527/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp179 rp180 h1 h2
  have hx13r : (655701088791870067761/11776000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (52568893576128249093/942080000000000000) := imul_nn (655701088791870067761/11776000000000000000) (52568893576128249093/942080000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5678721/1048576) (5804415/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5607/1024) (62847/1048576) (by norm_num) hx13
  have hc13r : (6466824053/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3672732113/5000000000) := cos_encl2 _ (5607/1024) (isub (6466824053/10000000000) (3672732113/5000000000) (imul_nn (862492047/1250000000) (6912351903/10000000000) pt72.1 hd13.1 (by norm_num)) (imul_nx (-433112323/10000000000) (433112323/10000000000) pt72.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7640594331/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6799023413/10000000000) := sin_encl2 _ (5607/1024) (iadd (-7640594331/10000000000) (-6799023413/10000000000) (imul_py (-7226298581/10000000000) (-7213319163/10000000000) pt72.2 hd13.1 (by norm_num)) (imul_px (-1657183/40000000) (1657183/40000000) pt72.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (6466824053/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3672732113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7640594331/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6799023413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1301595691/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1601827357/10000000000) := imul_nn (1301595691/10000000000) (1601827357/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1666186459/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-684229191/5000000000) := imul_px (-1666186459/10000000000) (-684229191/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (830320951/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1372088967/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-8095679831/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-1188840913/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-557411143/2000000000) (-622740713/5000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-88061400149/5000000000) (-103231692309/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (16920743983/10000000000) (20823755641/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-16198911203/1000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-41826709047/5000000000) := iadd (-16198911203/1000000000) (-41826709047/5000000000) (iadd (-178909856013/10000000000) (-20895434747/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2884000239/400000000) (18656258351/1250000000) hT hS13 (by norm_num)
  have f2 := imul_nx (1783261369/10000000000) (822217483/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (-21660423967/10000000000) (-8894979483/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (86601095009/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (84563614703/5000000000) := isub (86601095009/10000000000) (84563614703/5000000000) (isub (68811136043/10000000000) (147466805439/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-162685591/2500000000) (-30506149/625000000) hM hr13 (by norm_num)
  have u2 := imul_px (-18124075501/5000000000) (-7426786097/2500000000) hT hi13 (by norm_num)
  have hY := iadd (-18449446683/5000000000) (-7548810693/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (28255657341/10000000000) (17424004259/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (513171893/10000000000) (676888249/10000000000) hM hi13 (by norm_num)
  have hYI := isub (6894692273/2500000000) (274678693/80000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4735408405569/10000000000) (-942961074353/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4070339037/1000000000) (27193948497/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-758530673061/10000000000) (-613677035579/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-9062037751/10000000000) (-1392522393/2500000000) hwi hi13 (by norm_num)
  have hZ := iadd (-191898177703/2500000000) (-619247125151/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5297935751/10000000000) (871200213/1000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (645201493049/10000000000) (1232823963/15625000) hw hi13 (by norm_num)
  have hZI := isub (-783709400569/10000000000) (-636489490919/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-151811956739/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-8646688033/1250000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (64409898487/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (151257784021/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8646688033/1250000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (8646688033/1250000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (64409898487/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (19/32) (5/8) (1024755/47104) (914653/4194304) (8646688033/1250000000) (64409898487/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (1024755/47104) ≤ t) (h4 : t ≤ (513477/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1024755/47104) ≤ t ∧ t ≤ (513477/23552) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp129 rp130 h1 h2
  have hx2r : (71030603901375239157/4710400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (177957567416417679909/11776000000000000000) := imul_nn (71030603901375239157/4710400000000000000) (177957567416417679909/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2635151/1048576) (2669169/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1295/512) (17009/1048576) (by norm_num) hx2
  have hc2r : (-8276536911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4044500063/5000000000) := cos_encl2 _ (1295/512) (isub (-8276536911/10000000000) (-4044500063/5000000000) (imul_py (-4091653411/5000000000) (-1636446043/2000000000) pt115.1 hd2.1 (by norm_num)) (imul_px (-93230089/10000000000) (93230089/10000000000) pt115.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1122795769/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5880218593/10000000000) := sin_encl2 _ (1295/512) (iadd (1122795769/2000000000) (5880218593/10000000000) (imul_nn (2873360323/5000000000) (718434599/1250000000) pt115.2 hd2.1 (by norm_num)) (imul_nx (-132741801/10000000000) (132741801/10000000000) pt115.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8276536911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4044500063/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1122795769/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5880218593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-140106851/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5359918381/10000000000) := imul_px (-140106851/250000000) (-5359918381/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3719924333/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (796332011/2000000000) := imul_nn (3719924333/10000000000) (796332011/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (109893149/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4640081619/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3719924333/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (796332011/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp131 rp132 h1 h2
  have hx3r : (112580843587313399139/4710400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (564112142148891599523/23552000000000000000) := imul_nn (112580843587313399139/4710400000000000000) (564112142148891599523/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (662035/131072) (668781/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (10397/2048) (3373/131072) (by norm_num) hx3
  have hc3r : (3321050403/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3803137683/10000000000) := cos_encl2 _ (10397/2048) (isub (3321050403/10000000000) (3803137683/10000000000) (imul_nn (222594013/625000000) (1781341939/5000000000) pt116.1 hd3.1 (by norm_num)) (imul_nx (-48090761/2000000000) (48090761/2000000000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1887103717/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9249060829/10000000000) := sin_encl2 _ (10397/2048) (iadd (-1887103717/2000000000) (-9249060829/10000000000) (imul_py (-1167979583/1250000000) (-37362971/40000000) pt116.2 hd3.1 (by norm_num)) (imul_px (-91681921/10000000000) (91681921/10000000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3321050403/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3803137683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1887103717/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9249060829/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1729755057/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2050035967/10000000000) := imul_nn (1729755057/10000000000) (2050035967/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5086103653/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-602166777/1250000000) := imul_px (-5086103653/10000000000) (-602166777/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (6125481017/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3345058793/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-34154483/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-835674161/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp133 rp134 h1 h2
  have hx4r : (142061207802845780529/4710400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35591513483260737603/1177600000000000000) := imul_nn (142061207802845780529/4710400000000000000) (35591513483260737603/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2635151/524288) (2669169/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1295/256) (17009/524288) (by norm_num) hx4
  have hc4r : (3086344231/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1849237137/5000000000) := cos_encl2 _ (1295/256) (isub (3086344231/10000000000) (1849237137/5000000000) (imul_nn (1695758199/5000000000) (3393302107/10000000000) pt117.1 hd4.1 (by norm_num)) (imul_nx (-305172167/10000000000) (305172167/10000000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-951675903/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9291637171/10000000000) := sin_encl2 _ (1295/256) (iadd (-951675903/1000000000) (-9291637171/10000000000) (imul_py (-9406673207/10000000000) (-4700861497/5000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-110085823/10000000000) (110085823/10000000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3086344231/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1849237137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-951675903/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9291637171/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (338774807/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1695758493/10000000000) := imul_nn (338774807/2500000000) (1695758493/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-43634547/100000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-40796131/100000000) := imul_px (-43634547/100000000) (-40796131/100000000) hp4 hs4 (by norm_num)
  have hS4 : (1496116049/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8385876079/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-286481701/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4915287261/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp135 rp136 h1 h2
  have hx5r : (329855909591090009817/9420800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (82640935096338136023/2355200000000000000) := imul_nn (329855909591090009817/9420800000000000000) (82640935096338136023/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1886203/524288) (1925637/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7445/2048) (19717/524288) (by norm_num) hx5
  have hc5r : (-4492120781/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2155402153/2500000000) := cos_encl2 _ (7445/2048) (isub (-4492120781/5000000000) (-2155402153/2500000000) (imul_py (-1761207737/2000000000) (-8799811489/10000000000) pt118.1 hd5.1 (by norm_num)) (imul_nx (-178202877/10000000000) (178202877/10000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5069702099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404010449/10000000000) := sin_encl2 _ (7445/2048) (iadd (-5069702099/10000000000) (-4404010449/10000000000) (imul_py (-2369265851/5000000000) (-2367590423/5000000000) pt118.2 hd5.1 (by norm_num)) (imul_nx (-331170397/10000000000) (331170397/10000000000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4492120781/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2155402153/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5069702099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404010449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3633380897/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3315695809/10000000000) := imul_px (-3633380897/10000000000) (-3315695809/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2050274209/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1693693097/10000000000) := imul_px (-2050274209/10000000000) (-1693693097/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (961799837/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (507018027/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7779908229/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3304490179/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp137 rp138 h1 h2
  have hx6r : (367222894977567676071/9420800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (184005455396254198353/4710400000000000000) := imul_nn (367222894977567676071/9420800000000000000) (184005455396254198353/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (335779/262144) (357725/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (2709/2048) (10973/262144) (by norm_num) hx6
  have hc6r : (1023570489/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2860843467/10000000000) := cos_encl2 _ (2709/2048) (isub (1023570489/5000000000) (2860843467/10000000000) (imul_nn (2452916811/10000000000) (1227533817/5000000000) pt119.1 hd6.1 (by norm_num)) (imul_px (-405775833/10000000000) (405775833/10000000000) pt119.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1916538057/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9796714653/10000000000) := sin_encl2 _ (2709/2048) (iadd (1916538057/2000000000) (9796714653/10000000000) (imul_nn (9685456159/10000000000) (9693948779/10000000000) pt119.2 hd6.1 (by norm_num)) (imul_px (-51382937/5000000000) (51382937/5000000000) pt119.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1023570489/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2860843467/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1916538057/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9796714653/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (28260529/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1044201243/10000000000) := imul_nn (28260529/400000000) (1044201243/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (330719647/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3575778169/10000000000) := imul_nn (330719647/1000000000) (3575778169/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4553712573/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6114381513/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4472711759/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3033202189/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp139 rp140 h1 h2
  have hx7r : (398816230958844030429/9420800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (249795026401733115327/5888000000000000000) := imul_nn (398816230958844030429/9420800000000000000) (249795026401733115327/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4859155/1048576) (4954861/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (599/128) (47853/1048576) (by norm_num) hx7
  have hc7r : (-391537151/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (129501727/10000000000) := cos_encl2 _ (599/128) (isub (-391537151/5000000000) (129501727/10000000000) (imul_py (-326956523/10000000000) (-81654013/2500000000) pt120.1 hd7.1 (by norm_num)) (imul_nx (-456117779/10000000000) (456117779/10000000000) pt120.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-10009574589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249233119/250000000) := sin_encl2 _ (599/128) (iadd (-10009574589/10000000000) (-249233119/250000000) (imul_py (-9994653543/10000000000) (-4992122903/5000000000) pt120.2 hd7.1 (by norm_num)) (imul_nx (-7460523/5000000000) (7460523/5000000000) pt120.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-391537151/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (129501727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-10009574589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-249233119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-65520251/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (43341919/10000000000) := imul_px (-65520251/2500000000) (43341919/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-335002611/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-784925811/2500000000) := imul_px (-335002611/1000000000) (-784925811/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (4291631569/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (769715429/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7822737869/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-6172905433/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp141 rp142 h1 h2
  have hx8r : (426183623408632438851/9420800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1067745404497594657779/23552000000000000000) := imul_nn (426183623408632438851/9420800000000000000) (1067745404497594657779/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1317017/1048576) (1419111/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (167/128) (51047/1048576) (by norm_num) hx8
  have hc8r : (1078494653/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (193717437/625000000) := cos_encl2 _ (167/128) (isub (1078494653/5000000000) (193717437/625000000) (imul_nn (328334503/1250000000) (1314896137/5000000000) pt121.1 hd8.1 (by norm_num)) (imul_px (-234843359/5000000000) (234843359/5000000000) pt121.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9508558153/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1955207813/2000000000) := sin_encl2 _ (167/128) (iadd (9508558153/10000000000) (1955207813/2000000000) (imul_nn (9636582261/10000000000) (9648014957/10000000000) pt121.2 hd8.1 (by norm_num)) (imul_px (-32006027/2500000000) (32006027/2500000000) pt121.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1078494653/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (193717437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9508558153/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1955207813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (125507031/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (96227857/1000000000) := imul_nn (125507031/2000000000) (96227857/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (2766334769/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (151755713/500000000) := imul_nn (2766334769/10000000000) (151755713/500000000) hp8 hs8 (by norm_num)
  have hS8 : (1229791681/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3560001001/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-50564031/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3137791173/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp143 rp144 h1 h2
  have hx9r : (112580843587360947771/2355200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1128224284297327744947/23552000000000000000) := imul_nn (112580843587360947771/2355200000000000000) (1128224284297327744947/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4004163/1048576) (4112061/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3963/1024) (53949/1048576) (by norm_num) hx9
  have hc9r : (-7804112223/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1777290693/2500000000) := cos_encl2 _ (3963/1024) (isub (-7804112223/10000000000) (-1777290693/2500000000) (imul_py (-466348459/625000000) (-7451699651/10000000000) pt122.1 hd9.1 (by norm_num)) (imul_nx (-342536879/10000000000) (342536879/10000000000) pt122.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3520795339/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3132493099/5000000000) := sin_encl2 _ (3963/1024) (iadd (-3520795339/5000000000) (-3132493099/5000000000) (imul_py (-66576943/100000000) (-415555161/625000000) pt122.2 hd9.1 (by norm_num)) (imul_nx (-191948189/5000000000) (191948189/5000000000) pt122.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-7804112223/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1777290693/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3520795339/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3132493099/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1133789127/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1928575729/10000000000) := imul_px (-1133789127/5000000000) (-1928575729/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-255752311/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-53111477/312500000) := imul_px (-255752311/1250000000) (-53111477/312500000) hp9 hs9 (by norm_num)
  have hS9 : (265158847/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5191426273/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1775605397/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4837358437/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp145 rp146 h1 h2
  have hx10r : (47191711739403088761/942080000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25702706212951343031/512000000000000000) := imul_nn (47191711739403088761/942080000000000000) (25702706212951343031/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6407629/1048576) (6520371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12625/2048) (56371/1048576) (by norm_num) hx10
  have hc10r : (9851734931/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4996669831/5000000000) := cos_encl2 _ (12625/2048) (isub (9851734931/10000000000) (4996669831/5000000000) (imul_nn (9915362851/10000000000) (4964855871/5000000000) pt123.1 hd10.1 (by norm_num)) (imul_nx (-795349/125000000) (795349/125000000) pt123.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3434763/20000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-162009257/2500000000) := sin_encl2 _ (12625/2048) (iadd (-3434763/20000000) (-162009257/2500000000) (imul_py (-1183564417/10000000000) (-1181854111/10000000000) pt123.2 hd10.1 (by norm_num)) (imul_px (-533817083/10000000000) (533817083/10000000000) pt123.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9851734931/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4996669831/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3434763/20000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-162009257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1255256471/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2736597083/10000000000) := imul_nn (1255256471/5000000000) (2736597083/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-470291351/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-20642371/1250000000) := imul_px (-470291351/10000000000) (-20642371/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1290525353/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1982005839/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7572712939/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1000499481/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp147 rp148 h1 h2
  have hx11r : (245725517027553447867/4710400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1231264070991147167451/23552000000000000000) := imul_nn (245725517027553447867/4710400000000000000) (1231264070991147167451/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1993341/1048576) (2110851/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (58755/1048576) (by norm_num) hx11
  have hc11r : (-1071521923/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1621033053/5000000000) := cos_encl2 _ (501/256) (isub (-1071521923/2500000000) (-1621033053/5000000000) (imul_py (-3013627/8000000) (-235070003/625000000) pt124.1 hd11.1 (by norm_num)) (imul_px (-259526971/5000000000) (259526971/5000000000) pt124.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4518859287/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9474418103/10000000000) := sin_encl2 _ (501/256) (iadd (4518859287/5000000000) (9474418103/10000000000) (imul_nn (9248797283/10000000000) (4631669697/5000000000) pt124.2 hd11.1 (by norm_num)) (imul_nx (-211078709/10000000000) (211078709/10000000000) pt124.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1071521923/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1621033053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4518859287/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9474418103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1112443481/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-156143793/2000000000) := imul_px (-1112443481/10000000000) (-156143793/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1088182361/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2459061833/10000000000) := imul_nn (1088182361/5000000000) (2459061833/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4049657931/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7147304391/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5396348217/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-635858893/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp149 rp150 h1 h2
  have hx12r : (509284102780508348913/9420800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1275942411813651410961/23552000000000000000) := imul_nn (509284102780508348913/9420800000000000000) (1275942411813651410961/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (497291/131072) (512501/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (7889/2048) (7605/131072) (by norm_num) hx12
  have hc12r : (-1591807461/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-449341629/625000000) := cos_encl2 _ (7889/2048) (isub (-1591807461/2000000000) (-449341629/625000000) (imul_py (-3790315867/5000000000) (-1513574327/2000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-378405571/10000000000) (378405571/10000000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-6961651261/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1517748371/2500000000) := sin_encl2 _ (7889/2048) (iadd (-6961651261/10000000000) (-1517748371/2500000000) (imul_py (-1630452823/2500000000) (-6510833453/10000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-439839969/10000000000) (439839969/10000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1591807461/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-449341629/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-6961651261/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1517748371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-39341541/200000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-205514543/1250000000) := imul_px (-39341541/200000000) (-205514543/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-1720572967/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-277667897/2000000000) := imul_px (-1720572967/10000000000) (-277667897/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (2082580881/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (5503188047/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-222403787/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-3931775057/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp151 rp152 h1 h2
  have hx13r : (525688935760907225649/9420800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (131704250122173616911/2355200000000000000) := imul_nn (525688935760907225649/9420800000000000000) (131704250122173616911/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (45345/8192) (46327/8192) hx13r (by norm_num)
  have hd13 := dtrig _ (11459/2048) (491/8192) (by norm_num) hx13
  have hc13r : (3665453731/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2026485579/2500000000) := cos_encl2 _ (11459/2048) (isub (3665453731/5000000000) (2026485579/2500000000) (imul_nn (1542297353/2000000000) (7725363013/10000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-380579303/10000000000) (380579303/10000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3406368703/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58752693/100000000) := sin_encl2 _ (11459/2048) (iadd (-3406368703/5000000000) (-58752693/100000000) (imul_py (-1587426501/2500000000) (-3169150351/5000000000) pt126.2 hd13.1 (by norm_num)) (imul_px (-231515701/5000000000) (231515701/5000000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (3665453731/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (2026485579/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3406368703/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-58752693/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (799325387/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (383036959/2000000000) := imul_nn (799325387/5000000000) (383036959/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-80482013/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1281219803/10000000000) := imul_px (-80482013/500000000) (-1281219803/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (736246331/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3709186421/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-2181640361/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-260649743/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-3245538119/10000000000) (-1495500359/10000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-38051024037/2000000000) (-11340953099/1000000000) hT hI13 (by norm_num)
  have e3 := icmul (10391230031/5000000000) (4979480467/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-86359099121/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-45003814507/5000000000) := iadd (-86359099121/5000000000) (-45003814507/5000000000) (iadd (-1511723893/78125000) (-114905031349/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3203431169/400000000) (80867099011/5000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (2117779161/10000000000) (477233829/1250000000) hM hI13 (by norm_num)
  have f3 := icmul (-1046266169/500000000) (-16655857439/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (5807735377/625000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (180541742241/10000000000) := isub (5807735377/625000000) (180541742241/10000000000) (isub (76267908593/10000000000) (159616418861/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-209473337/2500000000) (-162362969/2500000000) hM hr13 (by norm_num)
  have u2 := imul_px (-17546561901/5000000000) (-6968285067/2500000000) hT hi13 (by norm_num)
  have hY := iadd (-718620343/200000000) (-1782662009/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (695578029/200000000) (20877278851/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (65061943/1250000000) (352108807/5000000000) hM hi13 (by norm_num)
  have hYI := isub (8518670959/2500000000) (20617031079/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2377900560457/5000000000) (-2367577249659/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1699621781/625000000) (40878455121/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-455411899741/5000000000) (-378492920267/5000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-6579960713/10000000000) (-3484142533/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (-183480752039/2000000000) (-760469983067/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4347362681/10000000000) (782897957/1000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (606677371479/10000000000) (382756447639/5000000000) hw hi13 (by norm_num)
  have hZI := isub (-761165532597/10000000000) (-598848391909/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-32867539101/2000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-38458464011/5000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (33713734359/5000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (7983281429/500000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (38458464011/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (38458464011/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (33713734359/5000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (9/16) (19/32) (513477/23552) (990985/4194304) (38458464011/5000000000) (33713734359/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

end RB2_H2_c6
end EM

#print axioms EM.RB2_H2_c6.tile0
#print axioms EM.RB2_H2_c6.tile1
#print axioms EM.RB2_H2_c6.tile2
#print axioms EM.RB2_H2_c6.tile3
#print axioms EM.RB2_H2_c6.tile4
#print axioms EM.RB2_H2_c6.tile5
#print axioms EM.RB2_H2_c6.tile6
#print axioms EM.RB2_H2_c6.tile7
