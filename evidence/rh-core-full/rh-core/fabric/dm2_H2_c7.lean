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
namespace RB2_H2_c7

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

theorem pt0 : ((-4091653411/5000000000) ≤ Real.cos (1295/512) ∧ Real.cos (1295/512) ≤ (-8183306821/10000000000)) ∧ ((5747476791/10000000000) ≤ Real.sin (1295/512) ∧ Real.sin (1295/512) ≤ (718434599/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3562683877/10000000000) ≤ Real.cos (10397/2048) ∧ Real.cos (10397/2048) ≤ (1781341939/5000000000)) ∧ ((-1167979583/1250000000) ≤ Real.sin (10397/2048) ∧ Real.sin (10397/2048) ≤ (-9343836663/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1696651053/5000000000) ≤ Real.cos (1295/256) ∧ Real.cos (1295/256) ≤ (3393302107/10000000000)) ∧ ((-9406673207/10000000000) ≤ Real.sin (1295/256) ∧ Real.sin (1295/256) ≤ (-4703336603/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1761207737/2000000000) ≤ Real.cos (7445/2048) ∧ Real.cos (7445/2048) ≤ (-2201509671/2500000000)) ∧ ((-2369265851/5000000000) ≤ Real.sin (7445/2048) ∧ Real.sin (7445/2048) ≤ (-4738531701/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((2455067633/10000000000) ≤ Real.cos (2709/2048) ∧ Real.cos (2709/2048) ≤ (1227533817/5000000000)) ∧ ((4846974389/5000000000) ≤ Real.sin (2709/2048) ∧ Real.sin (2709/2048) ≤ (9693948779/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-326956523/10000000000) ≤ Real.cos (599/128) ∧ Real.cos (599/128) ≤ (-163478261/5000000000)) ∧ ((-9994653543/10000000000) ≤ Real.sin (599/128) ∧ Real.sin (599/128) ≤ (-4997326771/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((2629792273/10000000000) ≤ Real.cos (167/128) ∧ Real.cos (167/128) ≤ (1314896137/5000000000)) ∧ ((2412003739/2500000000) ≤ Real.sin (167/128) ∧ Real.sin (167/128) ≤ (9648014957/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-466348459/625000000) ≤ Real.cos (3963/1024) ∧ Real.cos (3963/1024) ≤ (-7461575343/10000000000)) ∧ ((-66576943/100000000) ≤ Real.sin (3963/1024) ∧ Real.sin (3963/1024) ≤ (-6657694299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9929711741/10000000000) ≤ Real.cos (12625/2048) ∧ Real.cos (12625/2048) ≤ (4964855871/5000000000)) ∧ ((-1183564417/10000000000) ≤ Real.sin (12625/2048) ∧ Real.sin (12625/2048) ≤ (-9246597/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-3013627/8000000) ≤ Real.cos (501/256) ∧ Real.cos (501/256) ≤ (-3767033749/10000000000)) ∧ ((9263339393/10000000000) ≤ Real.sin (501/256) ∧ Real.sin (501/256) ≤ (4631669697/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 20 32 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 19 32 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-3790315867/5000000000) ≤ Real.cos (7889/2048) ∧ Real.cos (7889/2048) ≤ (-7580631733/10000000000)) ∧ ((-1630452823/2500000000) ≤ Real.sin (7889/2048) ∧ Real.sin (7889/2048) ≤ (-6521811291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 20 32 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 19 32 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-8364247159/10000000000) ≤ Real.cos (2623/1024) ∧ Real.cos (2623/1024) ≤ (-4182123579/5000000000)) ∧ ((5480818321/10000000000) ≤ Real.sin (2623/1024) ∧ Real.sin (2623/1024) ≤ (2740409161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((4036846813/10000000000) ≤ Real.cos (5251/1024) ∧ Real.cos (5251/1024) ≤ (2018423407/5000000000)) ∧ ((-9148981791/10000000000) ≤ Real.sin (5251/1024) ∧ Real.sin (5251/1024) ≤ (-914898179/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((999150619/2500000000) ≤ Real.cos (10493/2048) ∧ Real.cos (10493/2048) ≤ (3996602477/10000000000)) ∧ ((-4583316721/5000000000) ≤ Real.sin (10493/2048) ∧ Real.sin (10493/2048) ≤ (-9166633441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-2106293647/2500000000) ≤ Real.cos (7599/2048) ∧ Real.cos (7599/2048) ≤ (-8425174587/10000000000)) ∧ ((-5386690373/10000000000) ≤ Real.sin (7599/2048) ∧ Real.sin (7599/2048) ≤ (-1346672593/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((65521921/400000000) ≤ Real.cos (45/32) ∧ Real.cos (45/32) ≤ (819024013/5000000000)) ∧ ((9864927707/10000000000) ≤ Real.sin (45/32) ∧ Real.sin (45/32) ≤ (2466231927/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((290430593/5000000000) ≤ Real.cos (4885/1024) ∧ Real.cos (4885/1024) ≤ (580861187/10000000000)) ∧ ((-9983115761/10000000000) ≤ Real.sin (4885/1024) ∧ Real.sin (4885/1024) ≤ (-124788947/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((1681383801/10000000000) ≤ Real.cos (2871/2048) ∧ Real.cos (2871/2048) ≤ (840691901/5000000000)) ∧ ((9857634021/10000000000) ≤ Real.sin (2871/2048) ∧ Real.sin (2871/2048) ≤ (4928817011/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-3370452587/5000000000) ≤ Real.cos (1017/256) ∧ Real.cos (1017/256) ≤ (-6740905173/10000000000)) ∧ ((-7386487491/10000000000) ≤ Real.sin (1017/256) ∧ Real.sin (1017/256) ≤ (-738648749/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((2499842847/2500000000) ≤ Real.cos (12845/2048) ∧ Real.cos (12845/2048) ≤ (9999371389/10000000000)) ∧ ((-87597/7812500) ≤ Real.sin (12845/2048) ∧ Real.sin (12845/2048) ≤ (-112124159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2388572551/5000000000) ≤ Real.cos (4237/2048) ∧ Real.cos (4237/2048) ≤ (-4777145101/10000000000)) ∧ ((4392575687/5000000000) ≤ Real.sin (4237/2048) ∧ Real.sin (4237/2048) ≤ (70281211/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-677330013/1000000000) ≤ Real.cos (8127/2048) ∧ Real.cos (8127/2048) ≤ (-6773300129/10000000000)) ∧ ((-919599143/1250000000) ≤ Real.sin (8127/2048) ∧ Real.sin (8127/2048) ≤ (-7356793143/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((4213973829/5000000000) ≤ Real.cos (1463/256) ∧ Real.cos (1463/256) ≤ (8427947659/10000000000)) ∧ ((-5382350627/10000000000) ≤ Real.sin (1463/256) ∧ Real.sin (1463/256) ≤ (-2691175313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 17 32 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 16 32 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((2490819483/5000000000) ≤ Real.cos (2149/2048) ∧ Real.cos (2149/2048) ≤ (4981638967/10000000000)) ∧ ((135481701/156250000) ≤ Real.sin (2149/2048) ∧ Real.sin (2149/2048) ≤ (1734165773/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 17 32 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 16 32 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-8329288533/10000000000) ≤ Real.cos (5233/2048) ∧ Real.cos (5233/2048) ≤ (-2082322133/2500000000)) ∧ ((345862557/625000000) ≤ Real.sin (5233/2048) ∧ Real.sin (5233/2048) ≤ (5533800913/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 17 32 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 16 32 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-1361828217/2000000000) ≤ Real.cos (8117/2048) ∧ Real.cos (8117/2048) ≤ (-1702285271/2500000000)) ∧ ((-7323632821/10000000000) ≤ Real.sin (8117/2048) ∧ Real.sin (8117/2048) ≤ (-366181641/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 17 32 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 16 32 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 18 32 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 17 32 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 18 32 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 17 32 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((-8539043727/10000000000) ≤ Real.cos (5313/2048) ∧ Real.cos (5313/2048) ≤ (-4269521863/5000000000)) ∧ ((2602149699/5000000000) ≤ Real.sin (5313/2048) ∧ Real.sin (5313/2048) ≤ (5204299399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((4500400959/10000000000) ≤ Real.cos (10607/2048) ∧ Real.cos (10607/2048) ≤ (14063753/31250000)) ∧ ((-4465041747/5000000000) ≤ Real.sin (10607/2048) ∧ Real.sin (10607/2048) ≤ (-8930083493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((4578713189/10000000000) ≤ Real.cos (10625/2048) ∧ Real.cos (10625/2048) ≤ (457871319/1000000000)) ∧ ((-8890184787/10000000000) ≤ Real.sin (10625/2048) ∧ Real.sin (10625/2048) ≤ (-4445092393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-3998347087/5000000000) ≤ Real.cos (7753/2048) ∧ Real.cos (7753/2048) ≤ (-7996694173/10000000000)) ∧ ((-6004405241/10000000000) ≤ Real.sin (7753/2048) ∧ Real.sin (7753/2048) ≤ (-150110131/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((402374179/5000000000) ≤ Real.cos (763/512) ∧ Real.cos (763/512) ≤ (804748359/10000000000)) ∧ ((9967566407/10000000000) ≤ Real.sin (763/512) ∧ Real.sin (763/512) ≤ (1245945801/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((93044977/625000000) ≤ Real.cos (9957/2048) ∧ Real.cos (9957/2048) ≤ (1488719633/10000000000)) ∧ ((-9888564803/10000000000) ≤ Real.sin (9957/2048) ∧ Real.sin (9957/2048) ≤ (-4944282401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((717112839/10000000000) ≤ Real.cos (1535/1024) ∧ Real.cos (1535/1024) ≤ (17927821/250000000)) ∧ ((2493563579/2500000000) ≤ Real.sin (1535/1024) ∧ Real.sin (1535/1024) ≤ (9974254317/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-5949421457/10000000000) ≤ Real.cos (4173/1024) ∧ Real.cos (4173/1024) ≤ (-371838841/625000000)) ∧ ((-401884263/500000000) ≤ Real.sin (4173/1024) ∧ Real.sin (4173/1024) ≤ (-8037685259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((622110733/625000000) ≤ Real.cos (197/2048) ∧ Real.cos (197/2048) ≤ (9953771729/10000000000)) ∧ ((960431351/10000000000) ≤ Real.sin (197/2048) ∧ Real.sin (197/2048) ≤ (120053919/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-1432898081/2500000000) ≤ Real.cos (4467/2048) ∧ Real.cos (4467/2048) ≤ (-5731592323/10000000000)) ∧ ((8194440153/10000000000) ≤ Real.sin (4467/2048) ∧ Real.sin (4467/2048) ≤ (4097220077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-293927443/500000000) ≤ Real.cos (2091/512) ∧ Real.cos (2091/512) ≤ (-5878548859/10000000000)) ∧ ((-404483199/500000000) ≤ Real.sin (2091/512) ∧ Real.sin (2091/512) ≤ (-8089663979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((2253045051/2500000000) ≤ Real.cos (5975/1024) ∧ Real.cos (5975/1024) ≤ (1802436041/2000000000)) ∧ ((-4333659881/10000000000) ≤ Real.sin (5975/1024) ∧ Real.sin (5975/1024) ≤ (-108341497/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((3879746041/10000000000) ≤ Real.cos (2401/2048) ∧ Real.cos (2401/2048) ≤ (1939873021/5000000000)) ∧ ((9216700637/10000000000) ≤ Real.sin (2401/2048) ∧ Real.sin (2401/2048) ≤ (4608350319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 19 32 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 18 32 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 19 32 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 18 32 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 10 16 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 9 16 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 10 16 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 9 16 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 10 16 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 9 16 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 10 16 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 9 16 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-4480368967/5000000000) ≤ Real.cos (1373/512) ∧ Real.cos (1373/512) ≤ (-8960737933/10000000000)) ∧ ((887810243/2000000000) ≤ Real.sin (1373/512) ∧ Real.sin (1373/512) ≤ (277440701/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 10 16 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 9 16 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1024755/47104) ≤ t) (h4 : t ≤ (513477/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1024755/47104) ≤ t ∧ t ≤ (513477/23552) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (71030603901375239157/4710400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (177957567416417679909/11776000000000000000) := imul_nn (71030603901375239157/4710400000000000000) (177957567416417679909/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2635151/1048576) (2669169/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1295/512) (17009/1048576) (by norm_num) hx2
  have hc2r : (-8276536911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4044500063/5000000000) := cos_encl2 _ (1295/512) (isub (-8276536911/10000000000) (-4044500063/5000000000) (imul_py (-4091653411/5000000000) (-1636446043/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-93230089/10000000000) (93230089/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1122795769/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5880218593/10000000000) := sin_encl2 _ (1295/512) (iadd (1122795769/2000000000) (5880218593/10000000000) (imul_nn (2873360323/5000000000) (718434599/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-132741801/10000000000) (132741801/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8276536911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4044500063/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1122795769/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5880218593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-342761633/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-655633297/1250000000) := imul_px (-342761633/625000000) (-655633297/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (3640214021/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3896341379/10000000000) := imul_nn (3640214021/10000000000) (3896341379/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (282238367/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (594366703/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3640214021/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3896341379/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (112580843587313399139/4710400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (564112142148891599523/23552000000000000000) := imul_nn (112580843587313399139/4710400000000000000) (564112142148891599523/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (662035/131072) (668781/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (10397/2048) (3373/131072) (by norm_num) hx3
  have hc3r : (3321050403/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3803137683/10000000000) := cos_encl2 _ (10397/2048) (isub (3321050403/10000000000) (3803137683/10000000000) (imul_nn (222594013/625000000) (1781341939/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-48090761/2000000000) (48090761/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1887103717/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9249060829/10000000000) := sin_encl2 _ (10397/2048) (iadd (-1887103717/2000000000) (-9249060829/10000000000) (imul_py (-1167979583/1250000000) (-37362971/40000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-91681921/10000000000) (91681921/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3321050403/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3803137683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1887103717/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9249060829/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (334275483/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (61901541/312500000) := imul_nn (334275483/2000000000) (61901541/312500000) hp3 hc3 (by norm_num)
  have hi3 : (-4914452763/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-232737681/500000000) := imul_px (-4914452763/10000000000) (-232737681/500000000) hp3 hs3 (by norm_num)
  have hS3 : (6187191287/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (841972867/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-637119371/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-758412241/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (142061207802845780529/4710400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35591513483260737603/1177600000000000000) := imul_nn (142061207802845780529/4710400000000000000) (35591513483260737603/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2635151/524288) (2669169/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1295/256) (17009/524288) (by norm_num) hx4
  have hc4r : (3086344231/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1849237137/5000000000) := cos_encl2 _ (1295/256) (isub (3086344231/10000000000) (1849237137/5000000000) (imul_nn (1695758199/5000000000) (3393302107/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-305172167/10000000000) (305172167/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-951675903/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9291637171/10000000000) := sin_encl2 _ (1295/256) (iadd (-951675903/1000000000) (-9291637171/10000000000) (imul_py (-9406673207/10000000000) (-4700861497/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-110085823/10000000000) (110085823/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3086344231/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1849237137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-951675903/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9291637171/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1297647459/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1623863919/10000000000) := imul_nn (1297647459/10000000000) (1623863919/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-130576831/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3906650867/10000000000) := imul_px (-130576831/312500000) (-3906650867/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3742419373/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1671929371/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2726348667/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1166265777/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (329855909591090009817/9420800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (82640935096338136023/2355200000000000000) := imul_nn (329855909591090009817/9420800000000000000) (82640935096338136023/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1886203/524288) (1925637/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7445/2048) (19717/524288) (by norm_num) hx5
  have hc5r : (-4492120781/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2155402153/2500000000) := cos_encl2 _ (7445/2048) (isub (-4492120781/5000000000) (-2155402153/2500000000) (imul_py (-1761207737/2000000000) (-8799811489/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-178202877/10000000000) (178202877/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5069702099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404010449/10000000000) := sin_encl2 _ (7445/2048) (iadd (-5069702099/10000000000) (-4404010449/10000000000) (imul_py (-2369265851/5000000000) (-2367590423/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-331170397/10000000000) (331170397/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4492120781/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2155402153/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5069702099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404010449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-691031953/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3153057477/10000000000) := imul_px (-691031953/2000000000) (-3153057477/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-487426529/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1610615687/10000000000) := imul_px (-487426529/2500000000) (-1610615687/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4029678981/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2603294689/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-148048069/200000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1255135759/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (367222894977567676071/9420800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (184005455396254198353/4710400000000000000) := imul_nn (367222894977567676071/9420800000000000000) (184005455396254198353/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (335779/262144) (357725/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (2709/2048) (10973/262144) (by norm_num) hx6
  have hc6r : (1023570489/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2860843467/10000000000) := cos_encl2 _ (2709/2048) (isub (1023570489/5000000000) (2860843467/10000000000) (imul_nn (2452916811/10000000000) (1227533817/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-405775833/10000000000) (405775833/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1916538057/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9796714653/10000000000) := sin_encl2 _ (2709/2048) (iadd (1916538057/2000000000) (9796714653/10000000000) (imul_nn (9685456159/10000000000) (9693948779/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-51382937/5000000000) (51382937/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1023570489/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2860843467/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1916538057/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9796714653/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (668040843/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (246835161/2500000000) := imul_nn (668040843/10000000000) (246835161/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3127106813/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (845265973/2500000000) := imul_nn (3127106813/10000000000) (845265973/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (293607489/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3096965011/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4275296637/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2894614903/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (398816230958844030429/9420800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (249795026401733115327/5888000000000000000) := imul_nn (398816230958844030429/9420800000000000000) (249795026401733115327/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4859155/1048576) (4954861/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (599/128) (47853/1048576) (by norm_num) hx7
  have hc7r : (-391537151/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (129501727/10000000000) := cos_encl2 _ (599/128) (isub (-391537151/5000000000) (129501727/10000000000) (imul_py (-326956523/10000000000) (-81654013/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-456117779/10000000000) (456117779/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-10009574589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249233119/250000000) := sin_encl2 _ (599/128) (iadd (-10009574589/10000000000) (-249233119/250000000) (imul_py (-9994653543/10000000000) (-4992122903/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7460523/5000000000) (7460523/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-391537151/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (129501727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-10009574589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-249233119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-49323767/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (40784847/10000000000) := imul_px (-49323767/2000000000) (40784847/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-630476473/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-46163557/156250000) := imul_px (-630476473/2000000000) (-46163557/156250000) hp7 hs7 (by norm_num)
  have hS7 : (4451100989/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6234714869/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3713839501/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5849082551/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (426183623408632438851/9420800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1067745404497594657779/23552000000000000000) := imul_nn (426183623408632438851/9420800000000000000) (1067745404497594657779/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1317017/1048576) (1419111/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (167/128) (51047/1048576) (by norm_num) hx8
  have hc8r : (1078494653/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (193717437/625000000) := cos_encl2 _ (167/128) (isub (1078494653/5000000000) (193717437/625000000) (imul_nn (328334503/1250000000) (1314896137/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-234843359/5000000000) (234843359/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9508558153/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1955207813/2000000000) := sin_encl2 _ (167/128) (iadd (9508558153/10000000000) (1955207813/2000000000) (imul_nn (9636582261/10000000000) (9648014957/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-32006027/2500000000) (32006027/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1078494653/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (193717437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9508558153/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1955207813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (588053/10000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (901735589/10000000000) := imul_nn (588053/10000000) (901735589/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1296143689/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (568831237/2000000000) := imul_nn (1296143689/5000000000) (568831237/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (5039153989/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3568225229/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-604423953/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1502463183/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (112580843587360947771/2355200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1128224284297327744947/23552000000000000000) := imul_nn (112580843587360947771/2355200000000000000) (1128224284297327744947/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4004163/1048576) (4112061/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3963/1024) (53949/1048576) (by norm_num) hx9
  have hc9r : (-7804112223/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1777290693/2500000000) := cos_encl2 _ (3963/1024) (isub (-7804112223/10000000000) (-1777290693/2500000000) (imul_py (-466348459/625000000) (-7451699651/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-342536879/10000000000) (342536879/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3520795339/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3132493099/5000000000) := sin_encl2 _ (3963/1024) (iadd (-3520795339/5000000000) (-3132493099/5000000000) (imul_py (-66576943/100000000) (-415555161/625000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-191948189/5000000000) (191948189/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-7804112223/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1777290693/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3520795339/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3132493099/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2117104143/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-360119523/2000000000) := imul_px (-2117104143/10000000000) (-360119523/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1910246851/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-793392947/5000000000) := imul_px (-1910246851/10000000000) (-793392947/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1461024923/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5335852843/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-269825539/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-229585613/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (47191711739403088761/942080000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25702706212951343031/512000000000000000) := imul_nn (47191711739403088761/942080000000000000) (25702706212951343031/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6407629/1048576) (6520371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12625/2048) (56371/1048576) (by norm_num) hx10
  have hc10r : (9851734931/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4996669831/5000000000) := cos_encl2 _ (12625/2048) (isub (9851734931/10000000000) (4996669831/5000000000) (imul_nn (9915362851/10000000000) (4964855871/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-795349/125000000) (795349/125000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3434763/20000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-162009257/2500000000) := sin_encl2 _ (12625/2048) (iadd (-3434763/20000000) (-162009257/2500000000) (imul_py (-1183564417/10000000000) (-1181854111/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-533817083/10000000000) (533817083/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9851734931/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4996669831/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3434763/20000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-162009257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2336212821/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2546600987/10000000000) := imul_nn (2336212821/10000000000) (2546600987/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-218820013/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-30734737/2000000000) := imul_px (-218820013/5000000000) (-30734737/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (5258262667/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (788245383/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7183278501/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-949077189/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (245725517027553447867/4710400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1231264070991147167451/23552000000000000000) := imul_nn (245725517027553447867/4710400000000000000) (1231264070991147167451/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1993341/1048576) (2110851/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (58755/1048576) (by norm_num) hx11
  have hc11r : (-1071521923/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1621033053/5000000000) := cos_encl2 _ (501/256) (isub (-1071521923/2500000000) (-1621033053/5000000000) (imul_py (-3013627/8000000) (-235070003/625000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-259526971/5000000000) (259526971/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4518859287/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9474418103/10000000000) := sin_encl2 _ (501/256) (iadd (4518859287/5000000000) (9474418103/10000000000) (imul_nn (9248797283/10000000000) (4631669697/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-211078709/10000000000) (211078709/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1071521923/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1621033053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4518859287/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9474418103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-8257041/80000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-724354467/10000000000) := imul_px (-8257041/80000000) (-724354467/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1009620349/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2281528759/10000000000) := imul_nn (1009620349/5000000000) (2281528759/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2113066271/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7158099363/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5164037803/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1231928593/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (509284102780508348913/9420800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1275942411813651410961/23552000000000000000) := imul_nn (509284102780508348913/9420800000000000000) (1275942411813651410961/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (497291/131072) (512501/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (7889/2048) (7605/131072) (by norm_num) hx12
  have hc12r : (-1591807461/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-449341629/625000000) := cos_encl2 _ (7889/2048) (isub (-1591807461/2000000000) (-449341629/625000000) (imul_py (-3790315867/5000000000) (-1513574327/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-378405571/10000000000) (378405571/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-6961651261/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1517748371/2500000000) := sin_encl2 _ (7889/2048) (iadd (-6961651261/10000000000) (-1517748371/2500000000) (imul_py (-1630452823/2500000000) (-6510833453/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-439839969/10000000000) (439839969/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1591807461/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-449341629/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-6961651261/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1517748371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1820107399/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1521276061/10000000000) := imul_px (-1820107399/10000000000) (-1521276061/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-398005201/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-128460959/1000000000) := imul_px (-398005201/2500000000) (-128460959/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (2406025143/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2818411651/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-6756058607/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-468558347/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-2289959467/10000000000) (-225564857/2500000000) hM hS12 (by norm_num)
  have e2 := imul_px (-575369247/39062500) (-81548489959/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-5460322197/2500000000) (-4563828183/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-171425775487/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-100706062119/10000000000) := iadd (-171425775487/10000000000) (-100706062119/10000000000) (iadd (-149584486699/10000000000) (-82450749387/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3271466191/625000000) (122893135133/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (1405675041/10000000000) (274464881/1000000000) hM hI12 (by norm_num)
  have f3 := icmul (-1194015603/625000000) (-385382877/250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (32507062663/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (7029585487/500000000) := isub (32507062663/5000000000) (7029585487/500000000) (isub (24799405123/5000000000) (30371865023/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (285239261/5000000000) (739418631/10000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-17354493597/5000000000) (-27946885623/10000000000) hT hi12 (by norm_num)
  have hY := iadd (-266707099/78125000) (-1700466687/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-39681695267/10000000000) (-33095602281/10000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (120432149/2500000000) (161689613/2500000000) hM hi12 (by norm_num)
  have hYI := isub (-40328453719/10000000000) (-33577330877/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1188935631791/2500000000) (-147971747049/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (8158184549/2000000000) (13626151707/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (720338804767/10000000000) (54099763509/625000000) hw hr12 (by norm_num)
  have g2 := imul_px (-8677246799/10000000000) (-2620020527/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (44478847373/625000000) (86035617509/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-9920423817/10000000000) (-6205425427/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (304137480493/5000000000) (189281026043/2500000000) hw hi12 (by norm_num)
  have hZI := isub (-767044527989/10000000000) (-614480386413/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-152879947839/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-38831056061/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19119023163/2500000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (31297742339/2000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (38831056061/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (38831056061/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (19119023163/2500000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (19/32) (5/8) (513477/23552) (3836687/16777216) (38831056061/5000000000) (19119023163/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (513477/23552) ≤ t) (h4 : t ≤ (1029153/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (513477/23552) ≤ t ∧ t ≤ (1029153/47104) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (177957567415950415839/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (356677250157861996801/23552000000000000000) := imul_nn (177957567415950415839/11776000000000000000) (356677250157861996801/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (667201/262144) (675775/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (2623/1024) (4287/262144) (by norm_num) hx2
  have hc2r : (-8453878309/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4136748769/5000000000) := cos_encl2 _ (2623/1024) (isub (-8453878309/10000000000) (-4136748769/5000000000) (imul_py (-8364247159/10000000000) (-522695543/625000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-1792623/200000000) (1792623/200000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5343299811/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1123520787/2000000000) := sin_encl2 _ (2623/1024) (iadd (5343299811/10000000000) (1123520787/2000000000) (imul_nn (342505339/625000000) (2740409161/5000000000) pt33.2 hd2.1 (by norm_num)) (imul_nx (-136785613/10000000000) (136785613/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8453878309/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4136748769/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5343299811/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1123520787/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5977796089/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-715610783/1250000000) := imul_px (-5977796089/10000000000) (-715610783/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (1848660953/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3972246773/10000000000) := imul_nn (1848660953/5000000000) (3972246773/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4022203911/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (534389217/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1848660953/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3972246773/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3r : (282056071073978278953/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1130640132720566327847/47104000000000000000) := imul_nn (282056071073978278953/11776000000000000000) (1130640132720566327847/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5350059/1048576) (5403989/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5251/1024) (26965/1048576) (by norm_num) hx3
  have hc3r : (3800238379/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (534015057/1250000000) := cos_encl2 _ (5251/1024) (isub (3800238379/10000000000) (534015057/1250000000) (imul_nn (4035512021/10000000000) (2018423407/5000000000) pt36.1 hd3.1 (by norm_num)) (imul_nx (-117636821/5000000000) (117636821/5000000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-185055853/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4521072901/5000000000) := sin_encl2 _ (5251/1024) (iadd (-185055853/200000000) (-4521072901/5000000000) (imul_py (-9148981791/10000000000) (-9145956661/10000000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-103810859/10000000000) (103810859/10000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3800238379/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (534015057/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-185055853/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4521072901/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1060010263/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (493302123/2000000000) := imul_nn (1060010263/5000000000) (493302123/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2671051943/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5044297959/10000000000) := imul_px (-2671051943/5000000000) (-5044297959/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6142224437/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6741624351/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-82239099/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-536025593/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (355915134832139598483/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (71335450031526704967/2355200000000000000) := imul_nn (355915134832139598483/11776000000000000000) (71335450031526704967/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5338329/1048576) (5406503/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10493/2048) (34087/1048576) (by norm_num) hx4
  have hc4r : (3696502773/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (268411903/625000000) := cos_encl2 _ (10493/2048) (isub (3696502773/10000000000) (268411903/625000000) (imul_nn (499311343/1250000000) (3996602477/10000000000) pt39.1 hd4.1 (by norm_num)) (imul_nx (-297987971/10000000000) (297987971/10000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4648277291/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9031868819/10000000000) := sin_encl2 _ (10493/2048) (iadd (-4648277291/5000000000) (-9031868819/10000000000) (imul_py (-4583316721/5000000000) (-9161789959/10000000000) pt39.2 hd4.1 (by norm_num)) (imul_px (-6496057/500000000) (6496057/500000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3696502773/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (268411903/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4648277291/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9031868819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1769891031/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (268411967/1250000000) := imul_nn (1769891031/10000000000) (268411967/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-1452587/3125000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4324472237/10000000000) := imul_px (-1452587/3125000) (-4324472237/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1978028867/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8888920087/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-314653019/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5396523423/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5r : (826409350962445291659/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (165635785589620726347/4710400000000000000) := imul_nn (826409350962445291659/23552000000000000000) (165635785589620726347/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3851191/1048576) (3930185/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7599/2048) (39497/1048576) (by norm_num) hx5
  have hc5r : (-8628076533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8216295723/10000000000) := cos_encl2 _ (7599/2048) (isub (-8628076533/10000000000) (-8216295723/10000000000) (imul_py (-2106293647/2500000000) (-2104799417/2500000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-40580389/2000000000) (40580389/2000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5704043737/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2532757813/5000000000) := sin_encl2 _ (7599/2048) (iadd (-5704043737/10000000000) (-2532757813/5000000000) (imul_py (-5386690373/10000000000) (-538286899/1000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-79338341/2500000000) (79338341/2500000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8628076533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8216295723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5704043737/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2532757813/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1929297313/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-873550633/2500000000) := imul_px (-1929297313/5000000000) (-873550633/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1275463449/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-430849573/2000000000) := imul_px (-1275463449/5000000000) (-430849573/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (2026760421/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1078943511/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4421993639/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-943846411/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp46 rp47 h1 h2
  have hx6r : (920027276980334409717/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (368798926607075286717/9420800000000000000) := imul_nn (920027276980334409717/23552000000000000000) (368798926607075286717/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1430571/1048576) (1518549/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (45/32) (43989/1048576) (by norm_num) hx6
  have hc6r : (1222761269/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (102594669/500000000) := cos_encl2 _ (45/32) (isub (1222761269/10000000000) (102594669/500000000) (imul_nn (1636606623/10000000000) (819024013/5000000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-206922677/5000000000) (206922677/5000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9787529009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986729151/2000000000) := sin_encl2 _ (45/32) (iadd (9787529009/10000000000) (1986729151/2000000000) (imul_nn (616015441/625000000) (2466231927/2500000000) pt45.2 hd6.1 (by norm_num)) (imul_px (-68718047/10000000000) (68718047/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1222761269/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (102594669/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9787529009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1986729151/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (472007249/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2617757/31250000) := imul_nn (472007249/10000000000) (2617757/31250000) hp6 hc6 (by norm_num)
  have hi6 : (944539373/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (405539523/1000000000) := imul_nn (944539373/2500000000) (405539523/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (4525528091/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1246479959/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2532914893/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1747688029/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7r : (999180105605995365783/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (500659816907909878803/11776000000000000000) := imul_nn (999180105605995365783/23552000000000000000) (500659816907909878803/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1238591/262144) (1262529/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4885/1024) (11969/262144) (by norm_num) hx7
  have hc7r : (62222761/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1036671401/10000000000) := cos_encl2 _ (4885/1024) (isub (62222761/5000000000) (1036671401/10000000000) (imul_nn (72531967/1250000000) (580861187/10000000000) pt48.1 hd7.1 (by norm_num)) (imul_nx (-227905107/5000000000) (227905107/5000000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-5004818393/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973094509/5000000000) := sin_encl2 _ (4885/1024) (iadd (-5004818393/5000000000) (-4973094509/5000000000) (imul_py (-9983115761/10000000000) (-9972710043/10000000000) pt48.2 hd7.1 (by norm_num)) (imul_px (-1060841/400000000) (1060841/400000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (62222761/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1036671401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-5004818393/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4973094509/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (44260949/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (97956277/2500000000) := imul_nn (44260949/10000000000) (97956277/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (-3783288523/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-3537513967/10000000000) := imul_px (-3783288523/10000000000) (-3537513967/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (57122363/125000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6624224903/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8849118309/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-281315601/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8r : (1067745404496657048777/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2140063500945345234231/47104000000000000000) := imul_nn (1067745404496657048777/23552000000000000000) (2140063500945345234231/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1419001/1048576) (1520903/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2871/2048) (50951/1048576) (by norm_num) hx8
  have hc8r : (600204969/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2160372747/10000000000) := cos_encl2 _ (2871/2048) (isub (600204969/5000000000) (2160372747/10000000000) (imul_nn (1679398883/10000000000) (840691901/5000000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-95797789/2000000000) (95797789/2000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9764297277/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9939333571/10000000000) := sin_encl2 _ (2871/2048) (iadd (9764297277/10000000000) (9939333571/10000000000) (imul_nn (4922998413/5000000000) (4928817011/5000000000) pt51.2 hd8.1 (by norm_num)) (imul_px (-81699549/10000000000) (81699549/10000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (600204969/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2160372747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9764297277/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9939333571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (4971333/125000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (763807419/10000000000) := imul_nn (4971333/125000000) (763807419/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1617499883/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1757043253/5000000000) := imul_nn (1617499883/5000000000) (1757043253/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (970214/1953125) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3694016161/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5614118543/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3518803519/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp55 rp56 h1 h2
  have hx9r : (282056071074097405617/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2261280265440219796983/47104000000000000000) := imul_nn (282056071074097405617/5888000000000000000) (2261280265440219796983/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (513965/131072) (527443/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (1017/256) (6739/131072) (by norm_num) hx9
  have hc9r : (-356033883/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-794027883/1250000000) := cos_encl2 _ (1017/256) (isub (-356033883/500000000) (-794027883/1250000000) (imul_py (-3370452587/5000000000) (-134639911/200000000) pt54.1 hd9.1 (by norm_num)) (imul_nx (-189886243/5000000000) (189886243/5000000000) pt54.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7733067691/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1406028877/2000000000) := sin_encl2 _ (1017/256) (iadd (-7733067691/10000000000) (-1406028877/2000000000) (imul_py (-7386487491/10000000000) (-1475344917/2000000000) pt54.2 hd9.1 (by norm_num)) (imul_nx (-1732901/50000000) (1732901/50000000) pt54.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-356033883/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-794027883/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7733067691/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1406028877/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-74173761/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-197689753/1000000000) := imul_px (-74173761/312500000) (-197689753/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-128884523/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-136742237/625000000) := imul_px (-128884523/500000000) (-136742237/625000000) hp9 hs9 (by norm_num)
  have hS9 : (81060479/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (676391849/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-8191809003/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-5706679311/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10r : (118232448579482314347/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51515486004587378859/1024000000000000000) := imul_nn (118232448579482314347/2355200000000000000) (51515486004587378859/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6520193/1048576) (6633087/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12845/2048) (56447/1048576) (by norm_num) hx10
  have hc10r : (4989423487/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10005407263/10000000000) := cos_encl2 _ (12845/2048) (isub (4989423487/5000000000) (10005407263/10000000000) (imul_nn (312027589/312500000) (9999371389/10000000000) pt57.1 hd10.1 (by norm_num)) (imul_nx (-3017937/5000000000) (3017937/5000000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-325205431/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (85265001/2000000000) := sin_encl2 _ (12845/2048) (iadd (-325205431/5000000000) (85265001/2000000000) (imul_py (-87597/7812500) (-111961697/10000000000) pt57.2 hd10.1 (by norm_num)) (imul_px (-269143351/5000000000) (269143351/5000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4989423487/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (10005407263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-325205431/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (85265001/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (587300133/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3163989057/10000000000) := imul_nn (587300133/2000000000) (3163989057/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-20567807/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (134815867/10000000000) := imul_px (-20567807/1000000000) (134815867/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (5530435993/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8575123849/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-8397487073/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1392965861/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp61 rp62 h1 h2
  have hx11r : (615632035495104009009/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2467801113687179914239/47104000000000000000) := imul_nn (615632035495104009009/11776000000000000000) (2467801113687179914239/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (263807/131072) (278529/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (4237/2048) (7361/131072) (by norm_num) hx11
  have hc11r : (-658814871/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2138118907/5000000000) := cos_encl2 _ (4237/2048) (isub (-658814871/1250000000) (-2138118907/5000000000) (imul_py (-2388572551/5000000000) (-29810073/62500000) pt60.1 hd11.1 (by norm_num)) (imul_px (-246686933/5000000000) (246686933/5000000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8503013101/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2263358929/2500000000) := sin_encl2 _ (4237/2048) (iadd (8503013101/10000000000) (2263358929/2500000000) (imul_nn (4385648721/5000000000) (70281211/80000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-268284341/10000000000) (268284341/10000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-658814871/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2138118907/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8503013101/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2263358929/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-99320119/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-598124723/5000000000) := imul_px (-99320119/625000000) (-598124723/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (95146483/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (68242867/250000000) := imul_nn (95146483/400000000) (68242867/250000000) hp11 hs11 (by norm_num)
  have hS11 : (3941314089/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7378874403/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-3009412499/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-710537191/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp64 rp65 h1 h2
  have hx12r : (1275942411812711748051/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2557349133350188597629/47104000000000000000) := imul_nn (1275942411812711748051/23552000000000000000) (2557349133350188597629/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (2049995/524288) (2111029/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (8127/2048) (30517/524288) (by norm_num) hx12
  have hc12r : (-7201513739/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6333612537/10000000000) := cos_encl2 _ (8127/2048) (isub (-7201513739/10000000000) (-6333612537/10000000000) (imul_py (-677330013/1000000000) (-3380913073/5000000000) pt63.1 hd12.1 (by norm_num)) (imul_nx (-428213609/10000000000) (428213609/10000000000) pt63.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-7751043633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6950080233/10000000000) := sin_encl2 _ (8127/2048) (iadd (-7751043633/10000000000) (-6950080233/10000000000) (imul_py (-919599143/1250000000) (-3672165361/5000000000) pt63.2 hd12.1 (by norm_num)) (imul_nx (-394250489/10000000000) (394250489/10000000000) pt63.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-7201513739/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-6333612537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-7751043633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-6950080233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2078899199/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1691750041/10000000000) := imul_px (-2078899199/10000000000) (-1691750041/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-223753491/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1856412663/10000000000) := imul_px (-223753491/1000000000) (-1856412663/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (186241489/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2843562181/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2064089977/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-4698561427/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13r : (1317042501220795992723/23552000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (263972532608053222179/4710400000000000000) := imul_nn (1317042501220795992723/23552000000000000000) (263972532608053222179/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2964741/524288) (3027707/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (1463/256) (31483/524288) (by norm_num) hx13
  have hc13r : (1617909491/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (8751152739/10000000000) := cos_encl2 _ (1463/256) (isub (1617909491/2000000000) (8751152739/10000000000) (imul_nn (1682550507/2000000000) (8427947659/10000000000) pt66.1 hd13.1 (by norm_num)) (imul_nx (-8080127/250000000) (8080127/250000000) pt66.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-5888440937/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-973311247/2000000000) := sin_encl2 _ (1463/256) (iadd (-5888440937/10000000000) (-973311247/2000000000) (imul_py (-5382350627/10000000000) (-1074529309/2000000000) pt66.2 hd13.1 (by norm_num)) (imul_px (-50609031/1000000000) (50609031/1000000000) pt66.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (1617909491/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (8751152739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-5888440937/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-973311247/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (12942603/62500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (2427134373/10000000000) := imul_nn (12942603/62500000) (2427134373/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-408290137/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-155721703/1250000000) := imul_px (-408290137/2500000000) (-155721703/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (393323137/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1622851747/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1236190057/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-5944335051/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp70 rp71 h1 h2
  have hx14r : (16938690505479652383/294400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (339499220993306459907/5888000000000000000) := imul_nn (16938690505479652383/294400000000000000) (339499220993306459907/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (517807/524288) (582481/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2149/2048) (32337/524288) (by norm_num) hx14
  have hc14r : (4437364671/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (5516437767/10000000000) := cos_encl2 _ (2149/2048) (isub (4437364671/10000000000) (5516437767/10000000000) (imul_nn (4972163471/10000000000) (4981638967/10000000000) pt69.1 hd14.1 (by norm_num)) (imul_px (-1336997/25000000) (1336997/25000000) pt69.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (8347079027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8978086059/10000000000) := sin_encl2 _ (2149/2048) (iadd (8347079027/10000000000) (8978086059/10000000000) (imul_nn (8654336221/10000000000) (1734165773/2000000000) pt69.2 hd14.1 (by norm_num)) (imul_px (-153628597/5000000000) (153628597/5000000000) pt69.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4437364671/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5516437767/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (8347079027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (8978086059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (546027263/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1474330803/10000000000) := imul_nn (546027263/5000000000) (1474330803/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (2054252041/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (599873931/2500000000) := imul_nn (2054252041/10000000000) (599873931/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (628160737/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (4794294769/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1567053683/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3544839327/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp73 rp74 h1 h2
  have hx15r : (1390521493110877329267/23552000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (10886710893030714027/184000000000000000) := imul_nn (1390521493110877329267/23552000000000000000) (10886710893030714027/184000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (653213/262144) (686435/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (5233/2048) (16611/262144) (by norm_num) hx15
  have hc15r : (-867994301/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-995239/1250000) := cos_encl2 _ (5233/2048) (isub (-867994301/1000000000) (-995239/1250000) (imul_py (-8329288533/10000000000) (-8312566477/10000000000) pt72.1 hd15.1 (by norm_num)) (imul_px (-350654477/10000000000) (350654477/10000000000) pt72.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (499489797/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (37884963/62500000) := sin_encl2 _ (5233/2048) (iadd (499489797/1000000000) (37884963/62500000) (imul_nn (5522691137/10000000000) (5533800913/10000000000) pt72.2 hd15.1 (by norm_num)) (imul_nx (-527793167/10000000000) (527793167/10000000000) pt72.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-867994301/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-995239/1250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (499489797/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (37884963/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-2241152919/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1888942031/10000000000) := imul_px (-2241152919/10000000000) (-1888942031/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (592512999/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (1565097749/10000000000) := imul_nn (592512999/5000000000) (1565097749/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2784132977/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (7699647507/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-6650242417/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-989870789/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp76 rp77 h1 h2
  have hx16r : (711830269664516936817/11776000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (713354500315039606857/11776000000000000000) := imul_nn (711830269664516936817/11776000000000000000) (713354500315039606857/11776000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (4087805/1048576) (4224003/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (8117/2048) (68099/1048576) (by norm_num) hx16
  have hc16r : (-7284769053/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6319153461/10000000000) := cos_encl2 _ (8117/2048) (isub (-7284769053/10000000000) (-6319153461/10000000000) (imul_py (-1361828217/2000000000) (-6794781429/10000000000) pt75.1 hd16.1 (by norm_num)) (imul_nx (-7431687/156250000) (7431687/156250000) pt75.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-3106339/4000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3432986743/5000000000) := sin_encl2 _ (8117/2048) (iadd (-3106339/4000000) (-3432986743/5000000000) (imul_py (-7323632821/10000000000) (-1461637633/2000000000) pt75.2 hd16.1 (by norm_num)) (imul_nx (-442214679/10000000000) (442214679/10000000000) pt75.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-7284769053/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-6319153461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-3106339/4000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-3432986743/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-455298283/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1448671291/10000000000) := imul_px (-455298283/2500000000) (-1448671291/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-1941462801/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-787015123/5000000000) := imul_px (-1941462801/10000000000) (-787015123/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (192587969/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (781372027/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-4295852609/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-222110739/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-781372027/2500000000) (-112844513/2500000000) hM hS16 (by norm_num)
  have e2 := imul_px (-187716100549/10000000000) (-9684846801/1250000000) hT hI16 (by norm_num)
  have e3 := icmul (-455298283/156250000) (-1448671291/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-219980678769/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-25277223279/2500000000) := iadd (-219980678769/10000000000) (-25277223279/2500000000) (iadd (-190841588657/10000000000) (-3896507623/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1049693153/500000000) (68287310267/5000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (832915271/5000000000) (4295852609/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-1941462801/625000000) (-787015123/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (41882494387/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (20746524351/1250000000) := isub (41882494387/10000000000) (20746524351/1250000000) (isub (16698010451/10000000000) (16863598749/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (679064667/10000000000) (455298283/5000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-2651131361/625000000) (-34316759877/10000000000) hT hi16 (by norm_num)
  have hY := iadd (-41739037109/10000000000) (-33406163311/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-19895193353/5000000000) (-6316740731/2000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (737826677/10000000000) (970731401/10000000000) hM hi16 (by norm_num)
  have hYI := isub (-40761118107/10000000000) (-8080382583/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4776237424051/10000000000) (-4755547214663/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (6827664583/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (688922472287/10000000000) (869845079349/10000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-1325565681/5000000000) (0) hwi hi16 (by norm_num)
  have hZ := iadd (27450853637/400000000) (869845079349/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-248689917/1000000000) (0) hwi hr16 (by norm_num)
  have g4 := imul_nx (46783594701/625000000) (463644364377/5000000000) hw hi16 (by norm_num)
  have hZI := isub (-232443906981/2500000000) (-46783594701/625000000) g3 g4 (by norm_num)
  have hPR2 : (-99851633607/5000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-75708931439/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (53200678157/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (182454120971/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (75708931439/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (75708931439/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (53200678157/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (1/2) (17/32) (1029153/47104) (2097153/8388608) (75708931439/10000000000) (53200678157/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (513477/23552) ≤ t) (h4 : t ≤ (1029153/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (513477/23552) ≤ t ∧ t ≤ (1029153/47104) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2r : (177957567415950415839/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (356677250157861996801/23552000000000000000) := imul_nn (177957567415950415839/11776000000000000000) (356677250157861996801/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (667201/262144) (675775/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (2623/1024) (4287/262144) (by norm_num) hx2
  have hc2r : (-8453878309/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4136748769/5000000000) := cos_encl2 _ (2623/1024) (isub (-8453878309/10000000000) (-4136748769/5000000000) (imul_py (-8364247159/10000000000) (-522695543/625000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-1792623/200000000) (1792623/200000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5343299811/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1123520787/2000000000) := sin_encl2 _ (2623/1024) (iadd (5343299811/10000000000) (1123520787/2000000000) (imul_nn (342505339/625000000) (2740409161/5000000000) pt33.2 hd2.1 (by norm_num)) (imul_nx (-136785613/10000000000) (136785613/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8453878309/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4136748769/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5343299811/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1123520787/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5849704123/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5602213529/10000000000) := imul_px (-5849704123/10000000000) (-5602213529/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (144723831/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (777425927/2000000000) := imul_nn (144723831/400000000) (777425927/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (4150295877/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4397786471/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (144723831/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (777425927/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp80 rp81 h1 h2
  have hx3r : (282056071073978278953/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1130640132720566327847/47104000000000000000) := imul_nn (282056071073978278953/11776000000000000000) (1130640132720566327847/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5350059/1048576) (5403989/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5251/1024) (26965/1048576) (by norm_num) hx3
  have hc3r : (3800238379/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (534015057/1250000000) := cos_encl2 _ (5251/1024) (isub (3800238379/10000000000) (534015057/1250000000) (imul_nn (4035512021/10000000000) (2018423407/5000000000) pt36.1 hd3.1 (by norm_num)) (imul_nx (-117636821/5000000000) (117636821/5000000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-185055853/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4521072901/5000000000) := sin_encl2 _ (5251/1024) (iadd (-185055853/200000000) (-4521072901/5000000000) (imul_py (-9148981791/10000000000) (-9145956661/10000000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-103810859/10000000000) (103810859/10000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3800238379/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (534015057/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-185055853/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4521072901/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1024235999/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1191634181/5000000000) := imul_nn (1024235999/5000000000) (1191634181/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5161813251/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-974811611/2000000000) := imul_px (-5161813251/10000000000) (-974811611/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (49590143/80000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6781054833/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-385929369/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-49346421/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (355915134832139598483/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (71335450031526704967/2355200000000000000) := imul_nn (355915134832139598483/11776000000000000000) (71335450031526704967/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5338329/1048576) (5406503/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10493/2048) (34087/1048576) (by norm_num) hx4
  have hc4r : (3696502773/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (268411903/625000000) := cos_encl2 _ (10493/2048) (isub (3696502773/10000000000) (268411903/625000000) (imul_nn (499311343/1250000000) (3996602477/10000000000) pt39.1 hd4.1 (by norm_num)) (imul_nx (-297987971/10000000000) (297987971/10000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4648277291/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9031868819/10000000000) := sin_encl2 _ (10493/2048) (iadd (-4648277291/5000000000) (-9031868819/10000000000) (imul_py (-4583316721/5000000000) (-9161789959/10000000000) pt39.2 hd4.1 (by norm_num)) (imul_px (-6496057/500000000) (6496057/500000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3696502773/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (268411903/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4648277291/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9031868819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1694853453/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2056257581/10000000000) := imul_nn (1694853453/10000000000) (2056257581/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2225603473/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4141128791/10000000000) := imul_px (-2225603473/5000000000) (-4141128791/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (493351333/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4418656207/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2997462211/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5128057211/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp84 rp85 h1 h2
  have hx5r : (826409350962445291659/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (165635785589620726347/4710400000000000000) := imul_nn (826409350962445291659/23552000000000000000) (165635785589620726347/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3851191/1048576) (3930185/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7599/2048) (39497/1048576) (by norm_num) hx5
  have hc5r : (-8628076533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8216295723/10000000000) := cos_encl2 _ (7599/2048) (isub (-8628076533/10000000000) (-8216295723/10000000000) (imul_py (-2106293647/2500000000) (-2104799417/2500000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-40580389/2000000000) (40580389/2000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5704043737/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2532757813/5000000000) := sin_encl2 _ (7599/2048) (iadd (-5704043737/10000000000) (-2532757813/5000000000) (imul_py (-5386690373/10000000000) (-538286899/1000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-79338341/2500000000) (79338341/2500000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8628076533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8216295723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5704043737/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2532757813/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1834663029/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-166140401/500000000) := imul_px (-1834663029/5000000000) (-166140401/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-2425800959/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2048579617/10000000000) := imul_px (-2425800959/10000000000) (-2048579617/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (422429527/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2757252197/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-8420725381/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1794159207/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp86 rp87 h1 h2
  have hx6r : (920027276980334409717/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (368798926607075286717/9420800000000000000) := imul_nn (920027276980334409717/23552000000000000000) (368798926607075286717/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1430571/1048576) (1518549/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (45/32) (43989/1048576) (by norm_num) hx6
  have hc6r : (1222761269/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (102594669/500000000) := cos_encl2 _ (45/32) (isub (1222761269/10000000000) (102594669/500000000) (imul_nn (1636606623/10000000000) (819024013/5000000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-206922677/5000000000) (206922677/5000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9787529009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986729151/2000000000) := sin_encl2 _ (45/32) (iadd (9787529009/10000000000) (1986729151/2000000000) (imul_nn (616015441/625000000) (2466231927/2500000000) pt45.2 hd6.1 (by norm_num)) (imul_px (-68718047/10000000000) (68718047/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1222761269/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (102594669/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9787529009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1986729151/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (111576167/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (99008421/1250000000) := imul_nn (111576167/2500000000) (99008421/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (223276407/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (153382563/400000000) := imul_nn (223276407/625000000) (153382563/400000000) hp6 hs6 (by norm_num)
  have hS6 : (2335299969/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3153285881/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4848302869/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3342072753/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp88 rp89 h1 h2
  have hx7r : (999180105605995365783/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (500659816907909878803/11776000000000000000) := imul_nn (999180105605995365783/23552000000000000000) (500659816907909878803/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1238591/262144) (1262529/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4885/1024) (11969/262144) (by norm_num) hx7
  have hc7r : (62222761/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1036671401/10000000000) := cos_encl2 _ (4885/1024) (isub (62222761/5000000000) (1036671401/10000000000) (imul_nn (72531967/1250000000) (580861187/10000000000) pt48.1 hd7.1 (by norm_num)) (imul_nx (-227905107/5000000000) (227905107/5000000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-5004818393/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973094509/5000000000) := sin_encl2 _ (4885/1024) (iadd (-5004818393/5000000000) (-4973094509/5000000000) (imul_py (-9983115761/10000000000) (-9972710043/10000000000) pt48.2 hd7.1 (by norm_num)) (imul_px (-1060841/400000000) (1060841/400000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (62222761/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1036671401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-5004818393/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4973094509/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (41649659/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2304427/62500000) := imul_nn (41649659/10000000000) (2304427/62500000) hp7 hc7 (by norm_num)
  have hi7 : (-3560083119/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-26630473/80000000) := imul_px (-3560083119/10000000000) (-26630473/80000000) hp7 hs7 (by norm_num)
  have hS7 : (4712249597/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3337640041/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-2102096497/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3335440939/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp90 rp91 h1 h2
  have hx8r : (1067745404496657048777/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2140063500945345234231/47104000000000000000) := imul_nn (1067745404496657048777/23552000000000000000) (2140063500945345234231/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1419001/1048576) (1520903/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2871/2048) (50951/1048576) (by norm_num) hx8
  have hc8r : (600204969/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2160372747/10000000000) := cos_encl2 _ (2871/2048) (isub (600204969/5000000000) (2160372747/10000000000) (imul_nn (1679398883/10000000000) (840691901/5000000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-95797789/2000000000) (95797789/2000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9764297277/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9939333571/10000000000) := sin_encl2 _ (2871/2048) (iadd (9764297277/10000000000) (9939333571/10000000000) (imul_nn (4922998413/5000000000) (4928817011/5000000000) pt51.2 hd8.1 (by norm_num)) (imul_px (-81699549/10000000000) (81699549/10000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (600204969/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2160372747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9764297277/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9939333571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (186342229/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (715751623/10000000000) := imul_nn (186342229/5000000000) (715751623/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (3031465939/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3292993833/10000000000) := imul_nn (3031465939/10000000000) (3292993833/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1016986811/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1478206341/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5376920049/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-675577609/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp92 rp93 h1 h2
  have hx9r : (282056071074097405617/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2261280265440219796983/47104000000000000000) := imul_nn (282056071074097405617/5888000000000000000) (2261280265440219796983/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (513965/131072) (527443/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (1017/256) (6739/131072) (by norm_num) hx9
  have hc9r : (-356033883/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-794027883/1250000000) := cos_encl2 _ (1017/256) (isub (-356033883/500000000) (-794027883/1250000000) (imul_py (-3370452587/5000000000) (-134639911/200000000) pt54.1 hd9.1 (by norm_num)) (imul_nx (-189886243/5000000000) (189886243/5000000000) pt54.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7733067691/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1406028877/2000000000) := sin_encl2 _ (1017/256) (iadd (-7733067691/10000000000) (-1406028877/2000000000) (imul_py (-7386487491/10000000000) (-1475344917/2000000000) pt54.2 hd9.1 (by norm_num)) (imul_nx (-1732901/50000000) (1732901/50000000) pt54.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-356033883/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-794027883/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7733067691/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1406028877/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-554013273/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1845712579/10000000000) := imul_px (-554013273/2500000000) (-1845712579/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-601659329/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-408538107/2000000000) := imul_px (-601659329/2500000000) (-408538107/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (2868880963/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2772659563/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1556711473/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-271028929/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp94 rp95 h1 h2
  have hx10r : (118232448579482314347/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51515486004587378859/1024000000000000000) := imul_nn (118232448579482314347/2355200000000000000) (51515486004587378859/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6520193/1048576) (6633087/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12845/2048) (56447/1048576) (by norm_num) hx10
  have hc10r : (4989423487/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10005407263/10000000000) := cos_encl2 _ (12845/2048) (isub (4989423487/5000000000) (10005407263/10000000000) (imul_nn (312027589/312500000) (9999371389/10000000000) pt57.1 hd10.1 (by norm_num)) (imul_nx (-3017937/5000000000) (3017937/5000000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-325205431/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (85265001/2000000000) := sin_encl2 _ (12845/2048) (iadd (-325205431/5000000000) (85265001/2000000000) (imul_py (-87597/7812500) (-111961697/10000000000) pt57.2 hd10.1 (by norm_num)) (imul_px (-269143351/5000000000) (269143351/5000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4989423487/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (10005407263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-325205431/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (85265001/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (13663127/50000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2944319611/10000000000) := imul_nn (13663127/50000000) (2944319611/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-47849563/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (12545587/1000000000) := imul_px (-47849563/2500000000) (12545587/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (5601506363/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8489638737/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7974955617/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-529512271/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp96 rp97 h1 h2
  have hx11r : (615632035495104009009/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2467801113687179914239/47104000000000000000) := imul_nn (615632035495104009009/11776000000000000000) (2467801113687179914239/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (263807/131072) (278529/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (4237/2048) (7361/131072) (by norm_num) hx11
  have hc11r : (-658814871/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2138118907/5000000000) := cos_encl2 _ (4237/2048) (isub (-658814871/1250000000) (-2138118907/5000000000) (imul_py (-2388572551/5000000000) (-29810073/62500000) pt60.1 hd11.1 (by norm_num)) (imul_px (-246686933/5000000000) (246686933/5000000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8503013101/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2263358929/2500000000) := sin_encl2 _ (4237/2048) (iadd (8503013101/10000000000) (2263358929/2500000000) (imul_nn (4385648721/5000000000) (70281211/80000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-268284341/10000000000) (268284341/10000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-658814871/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2138118907/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8503013101/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2263358929/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1474394641/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-554942847/5000000000) := imul_px (-1474394641/10000000000) (-554942847/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2206933527/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1266320943/5000000000) := imul_nn (2206933527/10000000000) (1266320943/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2063555861/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7379753043/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-576802209/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-345310103/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp98 rp99 h1 h2
  have hx12r : (1275942411812711748051/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2557349133350188597629/47104000000000000000) := imul_nn (1275942411812711748051/23552000000000000000) (2557349133350188597629/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (2049995/524288) (2111029/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (8127/2048) (30517/524288) (by norm_num) hx12
  have hc12r : (-7201513739/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6333612537/10000000000) := cos_encl2 _ (8127/2048) (isub (-7201513739/10000000000) (-6333612537/10000000000) (imul_py (-677330013/1000000000) (-3380913073/5000000000) pt63.1 hd12.1 (by norm_num)) (imul_nx (-428213609/10000000000) (428213609/10000000000) pt63.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-7751043633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6950080233/10000000000) := sin_encl2 _ (8127/2048) (iadd (-7751043633/10000000000) (-6950080233/10000000000) (imul_py (-919599143/1250000000) (-3672165361/5000000000) pt63.2 hd12.1 (by norm_num)) (imul_nx (-394250489/10000000000) (394250489/10000000000) pt63.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-7201513739/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-6333612537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-7751043633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-6950080233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1923574373/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-156535123/1000000000) := imul_px (-1923574373/10000000000) (-156535123/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-2070357627/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1717711113/10000000000) := imul_px (-2070357627/10000000000) (-1717711113/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (2203537349/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (5814401813/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-7838379717/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-4480191937/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp100 rp101 h1 h2
  have hx13r : (1317042501220795992723/23552000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (263972532608053222179/4710400000000000000) := imul_nn (1317042501220795992723/23552000000000000000) (263972532608053222179/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2964741/524288) (3027707/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (1463/256) (31483/524288) (by norm_num) hx13
  have hc13r : (1617909491/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (8751152739/10000000000) := cos_encl2 _ (1463/256) (isub (1617909491/2000000000) (8751152739/10000000000) (imul_nn (1682550507/2000000000) (8427947659/10000000000) pt66.1 hd13.1 (by norm_num)) (imul_nx (-8080127/250000000) (8080127/250000000) pt66.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-5888440937/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-973311247/2000000000) := sin_encl2 _ (1463/256) (iadd (-5888440937/10000000000) (-973311247/2000000000) (imul_py (-5382350627/10000000000) (-1074529309/2000000000) pt66.2 hd13.1 (by norm_num)) (imul_px (-50609031/1000000000) (50609031/1000000000) pt66.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (1617909491/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (8751152739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-5888440937/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-973311247/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (955654391/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (560045309/2500000000) := imul_nn (955654391/5000000000) (560045309/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1507364263/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1149816071/10000000000) := imul_px (-1507364263/10000000000) (-1149816071/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (4114846131/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (8054583049/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-467287199/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-703751001/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp102 rp103 h1 h2
  have hx14r : (16938690505479652383/294400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (339499220993306459907/5888000000000000000) := imul_nn (16938690505479652383/294400000000000000) (339499220993306459907/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (517807/524288) (582481/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2149/2048) (32337/524288) (by norm_num) hx14
  have hc14r : (4437364671/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (5516437767/10000000000) := cos_encl2 _ (2149/2048) (isub (4437364671/10000000000) (5516437767/10000000000) (imul_nn (4972163471/10000000000) (4981638967/10000000000) pt69.1 hd14.1 (by norm_num)) (imul_px (-1336997/25000000) (1336997/25000000) pt69.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (8347079027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8978086059/10000000000) := sin_encl2 _ (2149/2048) (iadd (8347079027/10000000000) (8978086059/10000000000) (imul_nn (8654336221/10000000000) (1734165773/2000000000) pt69.2 hd14.1 (by norm_num)) (imul_px (-153628597/5000000000) (153628597/5000000000) pt69.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4437364671/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5516437767/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (8347079027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (8978086059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (502802989/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (13576207/100000000) := imul_nn (502802989/5000000000) (13576207/100000000) hp14 hc14 (by norm_num)
  have hi14 : (945817303/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (2209548261/10000000000) := imul_nn (945817303/5000000000) (2209548261/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (5120452109/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (9412203749/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3727054687/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3420459747/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-1102992627/2500000000) (-2240197797/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-81430653709/5000000000) (-74572325471/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (3519620923/2500000000) (95033449/50000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-76597397117/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-14451458367/2500000000) := iadd (-76597397117/5000000000) (-14451458367/2500000000) (iadd (-83636638963/5000000000) (-19203130817/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (111635291591/10000000000) (205642784581/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (1496451139/10000000000) (349411377/1000000000) hM hI14 (by norm_num)
  have f3 := icmul (6620721121/2500000000) (15466837827/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (77207502167/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (88831724479/5000000000) := isub (77207502167/10000000000) (88831724479/5000000000) (isub (108141177821/10000000000) (102073166721/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-9943511/156250000) (-87990523/2000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (5155140023/1250000000) (48275374097/10000000000) hT hi14 (by norm_num)
  have hY := iadd (1015118387/250000000) (23917710741/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (21924063381/10000000000) (5932402413/2000000000) hT hr14 (by norm_num)
  have v2 := imul_py (-258931437/2500000000) (-41379507/500000000) hM hi14 (by norm_num)
  have hYI := isub (22751653521/10000000000) (30697737813/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4776217892801/10000000000) (-4755527683413/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6813075853/5000000000) (27310658331/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-324214613949/5000000000) (-239109353349/5000000000) hw hr14 (by norm_num)
  have g2 := imul_nn (2577570011/10000000000) (6034421763/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-645851657887/10000000000) (-94436856987/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1370253961/10000000000) (3707751509/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-3297901231/31250000) (-899572073573/10000000000) hw hi14 (by norm_num)
  have hZI := isub (450471163767/5000000000) (1059036145429/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-90478430041/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-80918821951/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (67221385209/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (86295704389/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (80918821951/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (80918821951/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (67221385209/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (17/32) (9/16) (1029153/47104) (2064475/8388608) (80918821951/10000000000) (67221385209/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1029153/47104) ≤ t) (h4 : t ≤ (128919/5888)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1029153/47104) ≤ t ∧ t ≤ (128919/5888) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (356677250156925467571/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (44679920685361079223/2944000000000000000) := imul_nn (356677250156925467571/23552000000000000000) (44679920685361079223/2944000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2703095/1048576) (2737417/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5313/2048) (17161/1048576) (by norm_num) hx2
  have hc2r : (-8624217317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8452726561/10000000000) := cos_encl2 _ (5313/2048) (isub (-8624217317/10000000000) (-8452726561/10000000000) (imul_py (-8539043727/10000000000) (-8537900151/10000000000) pt104.1 hd2.1 (by norm_num)) (imul_px (-8517359/1000000000) (8517359/1000000000) pt104.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (506385239/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5344049431/10000000000) := sin_encl2 _ (5313/2048) (iadd (506385239/1000000000) (5344049431/10000000000) (imul_nn (2601801211/5000000000) (5204299399/10000000000) pt104.2 hd2.1 (by norm_num)) (imul_nx (-8734377/625000000) (8734377/625000000) pt104.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8624217317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8452726561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (506385239/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5344049431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3049121993/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1169780929/2000000000) := imul_px (-3049121993/5000000000) (-1169780929/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (875989231/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3778814483/10000000000) := imul_nn (875989231/2500000000) (3778814483/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1950878007/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (830219071/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (875989231/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3778814483/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3r : (565320066359346120117/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (141631997642918682081/5888000000000000000) := imul_nn (565320066359346120117/23552000000000000000) (141631997642918682081/5888000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2701919/524288) (2728865/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10607/2048) (13473/524288) (by norm_num) hx3
  have hc3r : (4269432309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (118247091/250000000) := cos_encl2 _ (10607/2048) (isub (4269432309/10000000000) (118247091/250000000) (imul_nn (4498914989/10000000000) (14063753/31250000) pt105.1 hd3.1 (by norm_num)) (imul_nx (-5737067/250000000) (5737067/250000000) pt105.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1809146697/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-550717807/625000000) := sin_encl2 _ (10607/2048) (iadd (-1809146697/2000000000) (-550717807/625000000) (imul_py (-4465041747/5000000000) (-8927134903/10000000000) pt105.2 hd3.1 (by norm_num)) (imul_px (-115649991/10000000000) (115649991/10000000000) pt105.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4269432309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (118247091/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1809146697/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-550717807/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (297720933/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (273080039/1000000000) := imul_nn (297720933/1250000000) (273080039/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5222558187/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-76806567/156250000) := imul_px (-5222558187/10000000000) (-76806567/156250000) hp3 hs3 (by norm_num)
  have hS3 : (3141761739/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1376379149/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1718601263/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-227361161/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (713354500314329491287/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (8935984137066491841/294400000000000000) := imul_nn (713354500314329491287/23552000000000000000) (8935984137066491841/294400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5405939/1048576) (5474061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10625/2048) (34061/1048576) (by norm_num) hx4
  have hc4r : (1339849/3125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (121687349/250000000) := cos_encl2 _ (10625/2048) (isub (1339849/3125000) (121687349/250000000) (imul_nn (457629757/1000000000) (457871319/1000000000) pt106.1 hd4.1 (by norm_num)) (imul_nx (-28878077/1000000000) (28878077/1000000000) pt106.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-903891559/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1747352747/2000000000) := sin_encl2 _ (10625/2048) (iadd (-903891559/1000000000) (-1747352747/2000000000) (imul_py (-8890184787/10000000000) (-4442747269/5000000000) pt106.2 hd4.1 (by norm_num)) (imul_px (-148730803/10000000000) (148730803/10000000000) pt106.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1339849/3125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (121687349/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-903891559/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1747352747/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2052869427/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2433747561/10000000000) := imul_nn (2052869427/10000000000) (2433747561/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4519458873/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1045793871/2500000000) := imul_px (-4519458873/10000000000) (-1045793871/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1667278581/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4657821653/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-779757517/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5319981289/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5r : (1656357855894331117551/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (20748712623320647581/588800000000000000) := imul_nn (1656357855894331117551/47104000000000000000) (20748712623320647581/588800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3929975/1048576) (4009097/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7753/2048) (39561/1048576) (by norm_num) hx5
  have hc5r : (-1644646047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7764466763/10000000000) := cos_encl2 _ (7753/2048) (isub (-1644646047/2000000000) (-7764466763/10000000000) (imul_py (-3998347087/5000000000) (-998875353/1250000000) pt107.1 hd5.1 (by norm_num)) (imul_nx (-226536061/10000000000) (226536061/10000000000) pt107.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1261221399/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2849215037/5000000000) := sin_encl2 _ (7753/2048) (iadd (-1261221399/2000000000) (-2849215037/5000000000) (imul_py (-6004405241/10000000000) (-1500032957/2500000000) pt107.2 hd5.1 (by norm_num)) (imul_nx (-150850877/5000000000) (150850877/5000000000) pt107.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1644646047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7764466763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1261221399/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2849215037/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3677541787/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-103189063/312500000) := imul_px (-3677541787/10000000000) (-103189063/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-2820177877/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-484682379/2000000000) := imul_px (-2820177877/10000000000) (-484682379/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (2329425559/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (601359329/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-9058238013/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-241981037/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp46 rp47 h1 h2
  have hx6r : (1843994633033499258513/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (46198367802705272091/1177600000000000000) := imul_nn (1843994633033499258513/47104000000000000000) (46198367802705272091/1177600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1518535/1048576) (1606713/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (763/512) (44089/1048576) (by norm_num) hx6
  have hc6r : (192467623/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (305962527/2500000000) := cos_encl2 _ (763/512) (isub (192467623/5000000000) (305962527/2500000000) (imul_nn (160807399/2000000000) (804748359/10000000000) pt108.1 hd6.1 (by norm_num)) (imul_px (-419101749/10000000000) (419101749/10000000000) pt108.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4962459313/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000701649/5000000000) := sin_encl2 _ (763/512) (iadd (4962459313/5000000000) (5000701649/5000000000) (imul_nn (2489688879/2500000000) (1245945801/1250000000) pt108.2 hd6.1 (by norm_num)) (imul_px (-3383689/1000000000) (3383689/1000000000) pt108.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (192467623/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (305962527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4962459313/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000701649/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (148591741/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (499634879/10000000000) := imul_nn (148591741/10000000000) (499634879/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3831192289/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (204152857/500000000) := imul_nn (3831192289/10000000000) (204152857/500000000) hp6 hs6 (by norm_num)
  have hS6 : (4807442859/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6513228169/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1306761431/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-915084011/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7r : (2002639267629761310987/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (62716197626544190869/1472000000000000000) := imul_nn (2002639267629761310987/47104000000000000000) (62716197626544190869/1472000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5050103/1048576) (5145865/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (9957/2048) (47881/1048576) (by norm_num) hx7
  have hc7r : (51781361/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1940259981/10000000000) := cos_encl2 _ (9957/2048) (isub (51781361/500000000) (1940259981/10000000000) (imul_nn (92947973/625000000) (1488719633/10000000000) pt109.1 hd7.1 (by norm_num)) (imul_nx (-112885087/2500000000) (112885087/2500000000) pt109.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9956544029/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9810276259/10000000000) := sin_encl2 _ (9957/2048) (iadd (-9956544029/10000000000) (-9810276259/10000000000) (imul_py (-9888564803/10000000000) (-1975651097/2000000000) pt109.2 hd7.1 (by norm_num)) (imul_px (-33989613/5000000000) (33989613/5000000000) pt109.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (51781361/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1940259981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9956544029/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9810276259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (368336631/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (733349619/10000000000) := imul_nn (368336631/10000000000) (733349619/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3763221339/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-87229363/250000000) := imul_px (-3763221339/10000000000) (-87229363/250000000) hp7 hs7 (by norm_num)
  have hS7 : (517577949/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1811644447/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8990267063/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1787377641/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8r : (2140063500943466000853/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (268079524111937644113/5888000000000000000) := imul_nn (2140063500943466000853/47104000000000000000) (268079524111937644113/5888000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (190111/131072) (202849/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1535/1024) (6369/131072) (by norm_num) hx8
  have hc8r : (231601121/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (600888977/5000000000) := cos_encl2 _ (1535/1024) (isub (231601121/10000000000) (600888977/5000000000) (imul_nn (143253247/2000000000) (17927821/250000000) pt110.1 hd8.1 (by norm_num)) (imul_px (-242332557/5000000000) (242332557/5000000000) pt110.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1985526663/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2502274997/2500000000) := sin_encl2 _ (1535/1024) (iadd (1985526663/2000000000) (2502274997/2500000000) (imul_nn (4981239493/5000000000) (9974254317/10000000000) pt110.2 hd8.1 (by norm_num)) (imul_px (-34845671/10000000000) (34845671/10000000000) pt110.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (231601121/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (600888977/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1985526663/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2502274997/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (3836577/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (424892843/10000000000) := imul_nn (3836577/500000000) (424892843/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (3289114469/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3538752669/10000000000) := imul_nn (3289114469/10000000000) (3538752669/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (525251103/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7671470631/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2850576297/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-722151579/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp55 rp56 h1 h2
  have hx9r : (565320066359584883613/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (283263995285723013009/5888000000000000000) := imul_nn (565320066359584883613/11776000000000000000) (283263995285723013009/5888000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2109639/524288) (2163513/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4173/1024) (26937/524288) (by norm_num) hx9
  have hc9r : (-6362383661/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2764303417/5000000000) := cos_encl2 _ (4173/1024) (isub (-6362383661/10000000000) (-2764303417/5000000000) (imul_py (-5949421457/10000000000) (-2970784519/5000000000) pt111.1 hd9.1 (by norm_num)) (imul_nx (-103240551/2500000000) (103240551/2500000000) pt111.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2085839031/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7721405757/10000000000) := sin_encl2 _ (4173/1024) (iadd (-2085839031/2500000000) (-7721405757/10000000000) (imul_py (-401884263/500000000) (-8027076621/10000000000) pt111.2 hd9.1 (by norm_num)) (imul_nx (-19104429/625000000) (19104429/625000000) pt111.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-6362383661/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2764303417/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2085839031/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7721405757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-424159113/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-860288523/5000000000) := imul_px (-424159113/2000000000) (-860288523/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-556224007/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2403005659/10000000000) := imul_px (-556224007/2000000000) (-2403005659/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (626343093/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1190178717/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-8482272629/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3006881777/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10r : (236971235620913813583/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6453194947909008957/128000000000000000) := imul_nn (236971235620913813583/4710400000000000000) (6453194947909008957/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (22161/524288) (78703/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (197/2048) (28271/524288) (by norm_num) hx10
  have hc10r : (4943755833/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (312673773/312500000) := cos_encl2 _ (197/2048) (isub (4943755833/5000000000) (312673773/312500000) (imul_nn (9939300673/10000000000) (9953771729/10000000000) pt112.1 hd10.1 (by norm_num)) (imul_px (-51789007/10000000000) (51789007/10000000000) pt112.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (422301269/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1497165133/10000000000) := sin_encl2 _ (197/2048) (iadd (422301269/10000000000) (1497165133/10000000000) (imul_nn (19180701/200000000) (120053919/1250000000) pt112.2 hd10.1 (by norm_num)) (imul_px (-536733781/10000000000) (536733781/10000000000) pt112.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4943755833/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (312673773/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (422301269/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1497165133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (363702899/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3164037589/10000000000) := imul_nn (363702899/1250000000) (3164037589/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (124271667/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (236722703/5000000000) := imul_nn (124271667/10000000000) (236722703/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (6041338657/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4557465587/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-4179000481/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1385079537/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp61 rp62 h1 h2
  have hx11r : (1233900556842648796701/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (309134260674008186697/5888000000000000000) := imul_nn (1233900556842648796701/23552000000000000000) (309134260674008186697/5888000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1114107/524288) (1172997/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4467/2048) (29445/524288) (by norm_num) hx11
  have hc11r : (-6191807493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5262337983/10000000000) := cos_encl2 _ (4467/2048) (isub (-6191807493/10000000000) (-5262337983/10000000000) (imul_py (-1432898081/2500000000) (-89414893/156250000) pt113.1 hd11.1 (by norm_num)) (imul_px (-460215169/10000000000) (460215169/10000000000) pt113.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (3929809937/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4258168579/5000000000) := sin_encl2 _ (4467/2048) (iadd (3929809937/5000000000) (4258168579/5000000000) (imul_nn (4090758439/5000000000) (4097220077/5000000000) pt113.2 hd11.1 (by norm_num)) (imul_nx (-80474251/2500000000) (80474251/2500000000) pt113.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-6191807493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5262337983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (3929809937/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4258168579/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-933450479/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-368026123/2500000000) := imul_px (-933450479/5000000000) (-368026123/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (439735409/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1283886653/5000000000) := imul_nn (439735409/2000000000) (1283886653/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (4174437699/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3821413341/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-6159323917/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1486272421/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp64 rp65 h1 h2
  have hx12r : (2557349133348305247639/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (320351680384134296667/5888000000000000000) := imul_nn (2557349133348305247639/47104000000000000000) (320351680384134296667/5888000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (4221447/1048576) (4343289/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2091/512) (60921/1048576) (by norm_num) hx12
  have hc12r : (-3174274287/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5398627713/10000000000) := cos_encl2 _ (2091/512) (isub (-3174274287/5000000000) (-5398627713/10000000000) (imul_py (-293927443/500000000) (-5868627427/10000000000) pt114.1 hd12.1 (by norm_num)) (imul_nx (-234999857/5000000000) (234999857/5000000000) pt114.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4215600287/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-120851159/156250000) := sin_encl2 _ (2091/512) (iadd (-4215600287/5000000000) (-120851159/156250000) (imul_py (-404483199/500000000) (-807601077/1000000000) pt114.2 hd12.1 (by norm_num)) (imul_nx (-170768297/5000000000) (170768297/5000000000) pt114.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-3174274287/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-5398627713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4215600287/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-120851159/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1832669217/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-461443/3200000) := imul_px (-1832669217/10000000000) (-461443/3200000) hp12 hc12 (by norm_num)
  have hi12 : (-97355177/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-64560297/312500000) := imul_px (-97355177/400000000) (-64560297/312500000) hp12 hs12 (by norm_num)
  have hS12 : (1170884241/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (6200817307/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-4296601671/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2519237173/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13r : (2639725326078647842647/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (33067070621469901317/588800000000000000) := imul_nn (2639725326078647842647/47104000000000000000) (33067070621469901317/588800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1513849/262144) (1545351/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (5975/1024) (15751/262144) (by norm_num) hx13
  have hc13r : (2183880721/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1854513889/2000000000) := cos_encl2 _ (5975/1024) (isub (2183880721/2500000000) (1854513889/2000000000) (imul_nn (2248978031/2500000000) (1802436041/2000000000) pt115.1 hd13.1 (by norm_num)) (imul_nx (-6509731/250000000) (6509731/250000000) pt115.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2437579701/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-473042197/1250000000) := sin_encl2 _ (5975/1024) (iadd (-2437579701/5000000000) (-473042197/1250000000) (imul_py (-4333659881/10000000000) (-4325837097/10000000000) pt115.2 hd13.1 (by norm_num)) (imul_px (-541499521/10000000000) (541499521/10000000000) pt115.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (2183880721/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (1854513889/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2437579701/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-473042197/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (2236177593/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1285874713/5000000000) := imul_nn (2236177593/10000000000) (1285874713/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-169015833/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-968740051/10000000000) := imul_px (-169015833/1250000000) (-968740051/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (183117843/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (8772566733/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-4972665003/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-6007214397/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp70 rp71 h1 h2
  have hx14r : (33949922099307078387/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (42528078984598087461/736000000000000000) := imul_nn (33949922099307078387/588800000000000000) (42528078984598087461/736000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (582309/524288) (647003/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2401/2048) (32347/524288) (by norm_num) hx14
  have hc14r : (3303719037/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4448388879/10000000000) := cos_encl2 _ (2401/2048) (isub (3303719037/10000000000) (4448388879/10000000000) (imul_nn (1936180937/5000000000) (1939873021/5000000000) pt116.1 hd14.1 (by norm_num)) (imul_px (-568642837/10000000000) (568642837/10000000000) pt116.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (447989507/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728034677/5000000000) := sin_encl2 _ (2401/2048) (iadd (447989507/500000000) (4728034677/5000000000) (imul_nn (1149894857/1250000000) (4608350319/5000000000) pt116.2 hd14.1 (by norm_num)) (imul_px (-59842179/2500000000) (59842179/2500000000) pt116.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3303719037/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4448388879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (447989507/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (4728034677/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (813059461/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1188882577/10000000000) := imul_nn (813059461/10000000000) (1188882577/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (6890759/31250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (2527242201/10000000000) := imul_nn (6890759/31250000) (2527242201/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (168468923/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (996144931/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3870143563/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-869993049/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-996144931/2000000000) (-505406769/2000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-21184402089/1250000000) (-15206453063/2000000000) hT hI14 (by norm_num)
  have e3 := icmul (5691416227/5000000000) (8322178039/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-163073108913/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-30957471541/5000000000) := iadd (-163073108913/10000000000) (-30957471541/5000000000) (iadd (-174455941367/10000000000) (-1963982479/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (117785528201/10000000000) (218108030503/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (815618483/5000000000) (3870143563/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (48235313/15625000) (17690695407/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (2454187307/312500000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (185606193217/10000000000) := isub (2454187307/312500000) (185606193217/10000000000) (isub (56957692319/5000000000) (216476793537/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-594441289/10000000000) (-190560811/5000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (48176938159/10000000000) (55334500223/10000000000) hT hi14 (by norm_num)
  have hY := iadd (4758249687/1000000000) (54953378601/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (17764151313/10000000000) (32538543/12500000) hT hr14 (by norm_num)
  have v2 := imul_py (-1263621101/10000000000) (-20672277/200000000) hM hi14 (by norm_num)
  have hYI := isub (18797765163/10000000000) (27294455501/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-299791170077/625000000) (-95518498481/200000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (13363776/9765625) hT h2s (by norm_num)
  have g1 := imul_py (-570266398149/10000000000) (-97077773613/2500000000) hw hr14 (by norm_num)
  have g2 := imul_nn (0) (691681253/2000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-570266398149/10000000000) (-384852688187/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (1626927151/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-121223183441/1000000000) (-1053111924919/10000000000) hw hi14 (by norm_num)
  have hZI := isub (1053111924919/10000000000) (1213858761561/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-193944241061/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-87996981327/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14231057887/2000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (22929082551/1250000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (87996981327/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (87996981327/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (14231057887/2000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (1/2) (17/32) (128919/5888) (2241951/8388608) (87996981327/10000000000) (14231057887/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1029153/47104) ≤ t) (h4 : t ≤ (128919/5888)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1029153/47104) ≤ t ∧ t ≤ (128919/5888) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2r : (356677250156925467571/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (44679920685361079223/2944000000000000000) := imul_nn (356677250156925467571/23552000000000000000) (44679920685361079223/2944000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2703095/1048576) (2737417/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5313/2048) (17161/1048576) (by norm_num) hx2
  have hc2r : (-8624217317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8452726561/10000000000) := cos_encl2 _ (5313/2048) (isub (-8624217317/10000000000) (-8452726561/10000000000) (imul_py (-8539043727/10000000000) (-8537900151/10000000000) pt104.1 hd2.1 (by norm_num)) (imul_px (-8517359/1000000000) (8517359/1000000000) pt104.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (506385239/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5344049431/10000000000) := sin_encl2 _ (5313/2048) (iadd (506385239/1000000000) (5344049431/10000000000) (imul_nn (2601801211/5000000000) (5204299399/10000000000) pt104.2 hd2.1 (by norm_num)) (imul_nx (-8734377/625000000) (8734377/625000000) pt104.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8624217317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8452726561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (506385239/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5344049431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5967571067/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5723574447/10000000000) := imul_px (-5967571067/10000000000) (-5723574447/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1714437107/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3697842203/10000000000) := imul_nn (1714437107/5000000000) (3697842203/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4032428933/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4276425553/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1714437107/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3697842203/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp80 rp81 h1 h2
  have hx3r : (565320066359346120117/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (141631997642918682081/5888000000000000000) := imul_nn (565320066359346120117/23552000000000000000) (141631997642918682081/5888000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2701919/524288) (2728865/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10607/2048) (13473/524288) (by norm_num) hx3
  have hc3r : (4269432309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (118247091/250000000) := cos_encl2 _ (10607/2048) (isub (4269432309/10000000000) (118247091/250000000) (imul_nn (4498914989/10000000000) (14063753/31250000) pt105.1 hd3.1 (by norm_num)) (imul_nx (-5737067/250000000) (5737067/250000000) pt105.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1809146697/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-550717807/625000000) := sin_encl2 _ (10607/2048) (iadd (-1809146697/2000000000) (-550717807/625000000) (imul_py (-4465041747/5000000000) (-8927134903/10000000000) pt105.2 hd3.1 (by norm_num)) (imul_px (-115649991/10000000000) (115649991/10000000000) pt105.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4269432309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (118247091/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1809146697/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-550717807/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (460277049/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1319319311/5000000000) := imul_nn (460277049/2000000000) (1319319311/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5046302099/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-7599557/16000000) := imul_px (-5046302099/10000000000) (-7599557/16000000) hp3 hs3 (by norm_num)
  have hS3 : (3166907089/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (276602567/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-323485577/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-525940461/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (713354500314329491287/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (8935984137066491841/294400000000000000) := imul_nn (713354500314329491287/23552000000000000000) (8935984137066491841/294400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5405939/1048576) (5474061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10625/2048) (34061/1048576) (by norm_num) hx4
  have hc4r : (1339849/3125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (121687349/250000000) := cos_encl2 _ (10625/2048) (isub (1339849/3125000) (121687349/250000000) (imul_nn (457629757/1000000000) (457871319/1000000000) pt106.1 hd4.1 (by norm_num)) (imul_nx (-28878077/1000000000) (28878077/1000000000) pt106.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-903891559/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1747352747/2000000000) := sin_encl2 _ (10625/2048) (iadd (-903891559/1000000000) (-1747352747/2000000000) (imul_py (-8890184787/10000000000) (-4442747269/5000000000) pt106.2 hd4.1 (by norm_num)) (imul_px (-148730803/10000000000) (148730803/10000000000) pt106.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1339849/3125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (121687349/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-903891559/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1747352747/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1965834493/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1165282403/5000000000) := imul_nn (1965834493/10000000000) (1165282403/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4327848937/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4005822557/10000000000) := imul_px (-4327848937/10000000000) (-4005822557/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8299648671/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9245628981/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2972638411/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5057703479/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp84 rp85 h1 h2
  have hx5r : (1656357855894331117551/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (20748712623320647581/588800000000000000) := imul_nn (1656357855894331117551/47104000000000000000) (20748712623320647581/588800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3929975/1048576) (4009097/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7753/2048) (39561/1048576) (by norm_num) hx5
  have hc5r : (-1644646047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7764466763/10000000000) := cos_encl2 _ (7753/2048) (isub (-1644646047/2000000000) (-7764466763/10000000000) (imul_py (-3998347087/5000000000) (-998875353/1250000000) pt107.1 hd5.1 (by norm_num)) (imul_nx (-226536061/10000000000) (226536061/10000000000) pt107.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1261221399/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2849215037/5000000000) := sin_encl2 _ (7753/2048) (iadd (-1261221399/2000000000) (-2849215037/5000000000) (imul_py (-6004405241/10000000000) (-1500032957/2500000000) pt107.2 hd5.1 (by norm_num)) (imul_nx (-150850877/5000000000) (150850877/5000000000) pt107.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1644646047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7764466763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1261221399/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2849215037/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3497154073/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1570040399/5000000000) := imul_px (-3497154073/10000000000) (-1570040399/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2681844863/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-576135213/2500000000) := imul_px (-2681844863/10000000000) (-576135213/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (2401247299/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6105548183/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1725424337/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7362244331/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp86 rp87 h1 h2
  have hx6r : (1843994633033499258513/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (46198367802705272091/1177600000000000000) := imul_nn (1843994633033499258513/47104000000000000000) (46198367802705272091/1177600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1518535/1048576) (1606713/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (763/512) (44089/1048576) (by norm_num) hx6
  have hc6r : (192467623/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (305962527/2500000000) := cos_encl2 _ (763/512) (isub (192467623/5000000000) (305962527/2500000000) (imul_nn (160807399/2000000000) (804748359/10000000000) pt108.1 hd6.1 (by norm_num)) (imul_px (-419101749/10000000000) (419101749/10000000000) pt108.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4962459313/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000701649/5000000000) := sin_encl2 _ (763/512) (iadd (4962459313/5000000000) (5000701649/5000000000) (imul_nn (2489688879/2500000000) (1245945801/1250000000) pt108.2 hd6.1 (by norm_num)) (imul_px (-3383689/1000000000) (3383689/1000000000) pt108.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (192467623/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (305962527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4962459313/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000701649/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (70250179/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (236213963/5000000000) := imul_nn (70250179/5000000000) (236213963/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (905642341/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (965179923/2500000000) := imul_nn (905642341/2500000000) (965179923/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1235748739/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6577976109/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5004552321/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3501524639/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp88 rp89 h1 h2
  have hx7r : (2002639267629761310987/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (62716197626544190869/1472000000000000000) := imul_nn (2002639267629761310987/47104000000000000000) (62716197626544190869/1472000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5050103/1048576) (5145865/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (9957/2048) (47881/1048576) (by norm_num) hx7
  have hc7r : (51781361/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1940259981/10000000000) := cos_encl2 _ (9957/2048) (isub (51781361/500000000) (1940259981/10000000000) (imul_nn (92947973/625000000) (1488719633/10000000000) pt109.1 hd7.1 (by norm_num)) (imul_nx (-112885087/2500000000) (112885087/2500000000) pt109.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9956544029/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9810276259/10000000000) := sin_encl2 _ (9957/2048) (iadd (-9956544029/10000000000) (-9810276259/10000000000) (imul_py (-9888564803/10000000000) (-1975651097/2000000000) pt109.2 hd7.1 (by norm_num)) (imul_px (-33989613/5000000000) (33989613/5000000000) pt109.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (51781361/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1940259981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9956544029/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9810276259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (346605653/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (345041831/5000000000) := imul_nn (346605653/10000000000) (345041831/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3541199853/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-3283321589/10000000000) := imul_px (-3541199853/10000000000) (-3283321589/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5289600609/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7268059771/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4272876087/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1696211557/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp90 rp91 h1 h2
  have hx8r : (2140063500943466000853/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (268079524111937644113/5888000000000000000) := imul_nn (2140063500943466000853/47104000000000000000) (268079524111937644113/5888000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (190111/131072) (202849/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1535/1024) (6369/131072) (by norm_num) hx8
  have hc8r : (231601121/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (600888977/5000000000) := cos_encl2 _ (1535/1024) (isub (231601121/10000000000) (600888977/5000000000) (imul_nn (143253247/2000000000) (17927821/250000000) pt110.1 hd8.1 (by norm_num)) (imul_px (-242332557/5000000000) (242332557/5000000000) pt110.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1985526663/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2502274997/2500000000) := sin_encl2 _ (1535/1024) (iadd (1985526663/2000000000) (2502274997/2500000000) (imul_nn (4981239493/5000000000) (9974254317/10000000000) pt110.2 hd8.1 (by norm_num)) (imul_px (-34845671/10000000000) (34845671/10000000000) pt110.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (231601121/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (600888977/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1985526663/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2502274997/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (14380777/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (79632047/2000000000) := imul_nn (14380777/2000000000) (79632047/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (3082175951/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3316108097/10000000000) := imul_nn (3082175951/10000000000) (3316108097/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2680752247/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3833110003/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5463576223/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3468738131/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp92 rp93 h1 h2
  have hx9r : (565320066359584883613/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (283263995285723013009/5888000000000000000) := imul_nn (565320066359584883613/11776000000000000000) (283263995285723013009/5888000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2109639/524288) (2163513/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4173/1024) (26937/524288) (by norm_num) hx9
  have hc9r : (-6362383661/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2764303417/5000000000) := cos_encl2 _ (4173/1024) (isub (-6362383661/10000000000) (-2764303417/5000000000) (imul_py (-5949421457/10000000000) (-2970784519/5000000000) pt111.1 hd9.1 (by norm_num)) (imul_nx (-103240551/2500000000) (103240551/2500000000) pt111.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2085839031/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7721405757/10000000000) := sin_encl2 _ (4173/1024) (iadd (-2085839031/2500000000) (-7721405757/10000000000) (imul_py (-401884263/500000000) (-8027076621/10000000000) pt111.2 hd9.1 (by norm_num)) (imul_nx (-19104429/625000000) (19104429/625000000) pt111.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-6362383661/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2764303417/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2085839031/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7721405757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-990030771/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1606401267/10000000000) := imul_px (-990030771/5000000000) (-1606401267/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2596567493/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1121772299/5000000000) := imul_px (-2596567493/10000000000) (-1121772299/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (422680369/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6059818739/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2015035929/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-5712282729/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp94 rp95 h1 h2
  have hx10r : (236971235620913813583/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6453194947909008957/128000000000000000) := imul_nn (236971235620913813583/4710400000000000000) (6453194947909008957/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (22161/524288) (78703/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (197/2048) (28271/524288) (by norm_num) hx10
  have hc10r : (4943755833/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (312673773/312500000) := cos_encl2 _ (197/2048) (isub (4943755833/5000000000) (312673773/312500000) (imul_nn (9939300673/10000000000) (9953771729/10000000000) pt112.1 hd10.1 (by norm_num)) (imul_px (-51789007/10000000000) (51789007/10000000000) pt112.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (422301269/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1497165133/10000000000) := sin_encl2 _ (197/2048) (iadd (422301269/10000000000) (1497165133/10000000000) (imul_nn (19180701/200000000) (120053919/1250000000) pt112.2 hd10.1 (by norm_num)) (imul_px (-536733781/10000000000) (536733781/10000000000) pt112.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4943755833/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (312673773/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (422301269/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1497165133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (108304559/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1472182387/5000000000) := imul_nn (108304559/400000000) (1472182387/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (57821869/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (110143759/2500000000) := imul_nn (57821869/5000000000) (110143759/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (6089056927/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (9004183513/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3972249989/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-5271707693/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp96 rp97 h1 h2
  have hx11r : (1233900556842648796701/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (309134260674008186697/5888000000000000000) := imul_nn (1233900556842648796701/23552000000000000000) (309134260674008186697/5888000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1114107/524288) (1172997/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4467/2048) (29445/524288) (by norm_num) hx11
  have hc11r : (-6191807493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5262337983/10000000000) := cos_encl2 _ (4467/2048) (isub (-6191807493/10000000000) (-5262337983/10000000000) (imul_py (-1432898081/2500000000) (-89414893/156250000) pt113.1 hd11.1 (by norm_num)) (imul_px (-460215169/10000000000) (460215169/10000000000) pt113.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (3929809937/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4258168579/5000000000) := sin_encl2 _ (4467/2048) (iadd (3929809937/5000000000) (4258168579/5000000000) (imul_nn (4090758439/5000000000) (4097220077/5000000000) pt113.2 hd11.1 (by norm_num)) (imul_nx (-80474251/2500000000) (80474251/2500000000) pt113.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-6191807493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5262337983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (3929809937/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4258168579/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-173211933/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-273165053/2000000000) := imul_px (-173211933/1000000000) (-273165053/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (407988519/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (595597983/2500000000) := imul_nn (407988519/2000000000) (595597983/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (4356937597/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (954794781/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5904557383/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2889315761/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp98 rp99 h1 h2
  have hx12r : (2557349133348305247639/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (320351680384134296667/5888000000000000000) := imul_nn (2557349133348305247639/47104000000000000000) (320351680384134296667/5888000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (4221447/1048576) (4343289/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2091/512) (60921/1048576) (by norm_num) hx12
  have hc12r : (-3174274287/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5398627713/10000000000) := cos_encl2 _ (2091/512) (isub (-3174274287/5000000000) (-5398627713/10000000000) (imul_py (-293927443/500000000) (-5868627427/10000000000) pt114.1 hd12.1 (by norm_num)) (imul_nx (-234999857/5000000000) (234999857/5000000000) pt114.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4215600287/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-120851159/156250000) := sin_encl2 _ (2091/512) (iadd (-4215600287/5000000000) (-120851159/156250000) (imul_py (-404483199/500000000) (-807601077/1000000000) pt114.2 hd12.1 (by norm_num)) (imul_nx (-170768297/5000000000) (170768297/5000000000) pt114.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-3174274287/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-5398627713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4215600287/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-120851159/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1695741449/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-266853979/2000000000) := imul_px (-1695741449/10000000000) (-266853979/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-2252032273/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1911573939/10000000000) := imul_px (-2252032273/10000000000) (-1911573939/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (665299037/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (6304088353/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1019573707/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-48008897/100000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp100 rp101 h1 h2
  have hx13r : (2639725326078647842647/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (33067070621469901317/588800000000000000) := imul_nn (2639725326078647842647/47104000000000000000) (33067070621469901317/588800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1513849/262144) (1545351/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (5975/1024) (15751/262144) (by norm_num) hx13
  have hc13r : (2183880721/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1854513889/2000000000) := cos_encl2 _ (5975/1024) (isub (2183880721/2500000000) (1854513889/2000000000) (imul_nn (2248978031/2500000000) (1802436041/2000000000) pt115.1 hd13.1 (by norm_num)) (imul_nx (-6509731/250000000) (6509731/250000000) pt115.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2437579701/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-473042197/1250000000) := sin_encl2 _ (5975/1024) (iadd (-2437579701/5000000000) (-473042197/1250000000) (imul_py (-4333659881/10000000000) (-4325837097/10000000000) pt115.2 hd13.1 (by norm_num)) (imul_px (-541499521/10000000000) (541499521/10000000000) pt115.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (2183880721/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (1854513889/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2437579701/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-473042197/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (2063932711/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (2373657129/10000000000) := imul_nn (2063932711/10000000000) (2373657129/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-623988687/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-447060709/5000000000) := imul_px (-623988687/5000000000) (-447060709/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (4725128859/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (4338872741/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-940456703/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-2847505559/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-813538639/2000000000) (-16537951/80000000) hM hS13 (by norm_num)
  have e2 := imul_px (-25739371963/1250000000) (-24885520453/2000000000) hT hI13 (by norm_num)
  have e3 := icmul (26831125243/10000000000) (30857542677/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-22893942957/1250000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-95637303463/10000000000) := iadd (-22893942957/1250000000) (-95637303463/10000000000) (iadd (-209982668899/10000000000) (-6324742307/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (25809275967/2500000000) (190001064843/10000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (622891841/2500000000) (1102097699/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (-8111852931/5000000000) (-5811789217/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (55226145753/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (203733203341/10000000000) := isub (55226145753/5000000000) (203733203341/10000000000) (isub (6176794567/625000000) (187509497479/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-55632589/500000000) (-902970561/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-13662363713/5000000000) (-9767617821/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-14218689603/5000000000) (-20438206203/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (45093888869/10000000000) (51971722727/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (9779453/250000000) (116997879/2000000000) hM hi13 (by norm_num)
  have hYI := isub (22254449737/5000000000) (51580544607/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2398319594991/5000000000) (-5969881741/12500000) hm hsq (by norm_num)
  have hwi := imul_nn (2731065833/2000000000) (26727552/9765625) hT h2s (by norm_num)
  have g1 := imul_py (-227711536171/2000000000) (-246428684121/2500000000) hw hr13 (by norm_num)
  have g2 := imul_px (-3415590929/10000000000) (-1220952227/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (-142746658973/1250000000) (-986935688711/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1409184027/5000000000) (6496465341/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (106755982551/2500000000) (299304859017/5000000000) hw hi13 (by norm_num)
  have hZI := isub (-29789567499/500000000) (-420527464863/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-180252782041/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-17549024937/2000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (80842843881/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (178783064727/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17549024937/2000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (17549024937/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (80842843881/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (17/32) (9/16) (128919/5888) (4294749/16777216) (17549024937/2000000000) (80842843881/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (513477/23552) ≤ t) (h4 : t ≤ (1029153/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (513477/23552) ≤ t ∧ t ≤ (1029153/47104) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp117 rp118 h1 h2
  have hx2r : (177957567415950415839/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (356677250157861996801/23552000000000000000) := imul_nn (177957567415950415839/11776000000000000000) (356677250157861996801/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (667201/262144) (675775/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (2623/1024) (4287/262144) (by norm_num) hx2
  have hc2r : (-8453878309/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4136748769/5000000000) := cos_encl2 _ (2623/1024) (isub (-8453878309/10000000000) (-4136748769/5000000000) (imul_py (-8364247159/10000000000) (-522695543/625000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-1792623/200000000) (1792623/200000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5343299811/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1123520787/2000000000) := sin_encl2 _ (2623/1024) (iadd (5343299811/10000000000) (1123520787/2000000000) (imul_nn (342505339/625000000) (2740409161/5000000000) pt33.2 hd2.1 (by norm_num)) (imul_nx (-136785613/10000000000) (136785613/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8453878309/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4136748769/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5343299811/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1123520787/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-357772303/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5482169717/10000000000) := imul_px (-357772303/625000000) (-5482169717/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (354056749/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3803836343/10000000000) := imul_nn (354056749/1000000000) (3803836343/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (267227697/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4517830283/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (354056749/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3803836343/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp119 rp120 h1 h2
  have hx3r : (282056071073978278953/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1130640132720566327847/47104000000000000000) := imul_nn (282056071073978278953/11776000000000000000) (1130640132720566327847/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5350059/1048576) (5403989/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5251/1024) (26965/1048576) (by norm_num) hx3
  have hc3r : (3800238379/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (534015057/1250000000) := cos_encl2 _ (5251/1024) (isub (3800238379/10000000000) (534015057/1250000000) (imul_nn (4035512021/10000000000) (2018423407/5000000000) pt36.1 hd3.1 (by norm_num)) (imul_nx (-117636821/5000000000) (117636821/5000000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-185055853/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4521072901/5000000000) := sin_encl2 _ (5251/1024) (iadd (-185055853/200000000) (-4521072901/5000000000) (imul_py (-9148981791/10000000000) (-9145956661/10000000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-103810859/10000000000) (103810859/10000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3800238379/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (534015057/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-185055853/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4521072901/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1979338087/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (575708883/2500000000) := imul_nn (1979338087/10000000000) (575708883/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-249380371/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-23547817/50000000) := imul_px (-249380371/500000000) (-23547817/50000000) hp3 hs3 (by norm_num)
  have hS3 : (6254981239/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1364133163/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-144703993/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-905727057/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp121 rp122 h1 h2
  have hx4r : (355915134832139598483/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (71335450031526704967/2355200000000000000) := imul_nn (355915134832139598483/11776000000000000000) (71335450031526704967/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5338329/1048576) (5406503/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10493/2048) (34087/1048576) (by norm_num) hx4
  have hc4r : (3696502773/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (268411903/625000000) := cos_encl2 _ (10493/2048) (isub (3696502773/10000000000) (268411903/625000000) (imul_nn (499311343/1250000000) (3996602477/10000000000) pt39.1 hd4.1 (by norm_num)) (imul_nx (-297987971/10000000000) (297987971/10000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4648277291/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9031868819/10000000000) := sin_encl2 _ (10493/2048) (iadd (-4648277291/5000000000) (-9031868819/10000000000) (imul_py (-4583316721/5000000000) (-9161789959/10000000000) pt39.2 hd4.1 (by norm_num)) (imul_px (-6496057/500000000) (6496057/500000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3696502773/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (268411903/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4648277291/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9031868819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (811498601/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (393815811/2000000000) := imul_nn (811498601/5000000000) (393815811/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2131245241/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-495694807/1250000000) := imul_px (-2131245241/5000000000) (-495694807/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (7877978441/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (878974487/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1427382603/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4871285513/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp123 rp124 h1 h2
  have hx5r : (826409350962445291659/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (165635785589620726347/4710400000000000000) := imul_nn (826409350962445291659/23552000000000000000) (165635785589620726347/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3851191/1048576) (3930185/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7599/2048) (39497/1048576) (by norm_num) hx5
  have hc5r : (-8628076533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8216295723/10000000000) := cos_encl2 _ (7599/2048) (isub (-8628076533/10000000000) (-8216295723/10000000000) (imul_py (-2106293647/2500000000) (-2104799417/2500000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-40580389/2000000000) (40580389/2000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5704043737/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2532757813/5000000000) := sin_encl2 _ (7599/2048) (iadd (-5704043737/10000000000) (-2532757813/5000000000) (imul_py (-5386690373/10000000000) (-538286899/1000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-79338341/2500000000) (79338341/2500000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8628076533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8216295723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5704043737/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2532757813/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-348934167/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3159820693/10000000000) := imul_px (-348934167/1000000000) (-3159820693/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2306812813/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1948094571/10000000000) := imul_px (-2306812813/10000000000) (-1948094571/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4388636771/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5629924177/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-320653729/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1704845021/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp125 rp126 h1 h2
  have hx6r : (920027276980334409717/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (368798926607075286717/9420800000000000000) := imul_nn (920027276980334409717/23552000000000000000) (368798926607075286717/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1430571/1048576) (1518549/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (45/32) (43989/1048576) (by norm_num) hx6
  have hc6r : (1222761269/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (102594669/500000000) := cos_encl2 _ (45/32) (isub (1222761269/10000000000) (102594669/500000000) (imul_nn (1636606623/10000000000) (819024013/5000000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-206922677/5000000000) (206922677/5000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9787529009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986729151/2000000000) := sin_encl2 _ (45/32) (iadd (9787529009/10000000000) (1986729151/2000000000) (imul_nn (616015441/625000000) (2466231927/2500000000) pt45.2 hd6.1 (by norm_num)) (imul_px (-68718047/10000000000) (68718047/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1222761269/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (102594669/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9787529009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1986729151/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (105500429/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (374468167/5000000000) := imul_nn (105500429/2500000000) (374468167/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (844472701/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (453219713/1250000000) := imul_nn (844472701/2500000000) (453219713/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (4810638487/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6378860511/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4638452421/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-159681119/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp127 rp128 h1 h2
  have hx7r : (999180105605995365783/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (500659816907909878803/11776000000000000000) := imul_nn (999180105605995365783/23552000000000000000) (500659816907909878803/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1238591/262144) (1262529/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4885/1024) (11969/262144) (by norm_num) hx7
  have hc7r : (62222761/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1036671401/10000000000) := cos_encl2 _ (4885/1024) (isub (62222761/5000000000) (1036671401/10000000000) (imul_nn (72531967/1250000000) (580861187/10000000000) pt48.1 hd7.1 (by norm_num)) (imul_nx (-227905107/5000000000) (227905107/5000000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-5004818393/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973094509/5000000000) := sin_encl2 _ (4885/1024) (iadd (-5004818393/5000000000) (-4973094509/5000000000) (imul_py (-9983115761/10000000000) (-9972710043/10000000000) pt48.2 hd7.1 (by norm_num)) (imul_px (-1060841/400000000) (1060841/400000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (62222761/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1036671401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-5004818393/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4973094509/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (4899053/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (346955431/10000000000) := imul_nn (4899053/1250000000) (346955431/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3350046927/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-3132416957/10000000000) := imul_px (-3350046927/10000000000) (-3132416957/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4849830911/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3362907971/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1997124837/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-6326039337/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp129 rp130 h1 h2
  have hx8r : (1067745404496657048777/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2140063500945345234231/47104000000000000000) := imul_nn (1067745404496657048777/23552000000000000000) (2140063500945345234231/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1419001/1048576) (1520903/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2871/2048) (50951/1048576) (by norm_num) hx8
  have hc8r : (600204969/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2160372747/10000000000) := cos_encl2 _ (2871/2048) (isub (600204969/5000000000) (2160372747/10000000000) (imul_nn (1679398883/10000000000) (840691901/5000000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-95797789/2000000000) (95797789/2000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9764297277/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9939333571/10000000000) := sin_encl2 _ (2871/2048) (iadd (9764297277/10000000000) (9939333571/10000000000) (imul_nn (4922998413/5000000000) (4928817011/5000000000) pt51.2 hd8.1 (by norm_num)) (imul_px (-81699549/10000000000) (81699549/10000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (600204969/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2160372747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9764297277/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9939333571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (174618259/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (335359653/5000000000) := imul_nn (174618259/5000000000) (335359653/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (142036861/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3085811427/10000000000) := imul_nn (142036861/500000000) (3085811427/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5199067429/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (462283453/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-321735133/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-324022791/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp131 rp132 h1 h2
  have hx9r : (282056071074097405617/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2261280265440219796983/47104000000000000000) := imul_nn (282056071074097405617/5888000000000000000) (2261280265440219796983/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (513965/131072) (527443/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (1017/256) (6739/131072) (by norm_num) hx9
  have hc9r : (-356033883/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-794027883/1250000000) := cos_encl2 _ (1017/256) (isub (-356033883/500000000) (-794027883/1250000000) (imul_py (-3370452587/5000000000) (-134639911/200000000) pt54.1 hd9.1 (by norm_num)) (imul_nx (-189886243/5000000000) (189886243/5000000000) pt54.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7733067691/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1406028877/2000000000) := sin_encl2 _ (1017/256) (iadd (-7733067691/10000000000) (-1406028877/2000000000) (imul_py (-7386487491/10000000000) (-1475344917/2000000000) pt54.2 hd9.1 (by norm_num)) (imul_nx (-1732901/50000000) (1732901/50000000) pt54.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-356033883/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-794027883/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7733067691/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1406028877/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1034499079/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-861616453/5000000000) := imul_px (-1034499079/5000000000) (-861616453/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1123467707/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-953569799/5000000000) := imul_px (-1123467707/5000000000) (-953569799/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (3130069271/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2836651171/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3697348771/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1286841877/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp133 rp134 h1 h2
  have hx10r : (118232448579482314347/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51515486004587378859/1024000000000000000) := imul_nn (118232448579482314347/2355200000000000000) (51515486004587378859/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6520193/1048576) (6633087/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12845/2048) (56447/1048576) (by norm_num) hx10
  have hc10r : (4989423487/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10005407263/10000000000) := cos_encl2 _ (12845/2048) (isub (4989423487/5000000000) (10005407263/10000000000) (imul_nn (312027589/312500000) (9999371389/10000000000) pt57.1 hd10.1 (by norm_num)) (imul_nx (-3017937/5000000000) (3017937/5000000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-325205431/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (85265001/2000000000) := sin_encl2 _ (12845/2048) (iadd (-325205431/5000000000) (85265001/2000000000) (imul_py (-87597/7812500) (-111961697/10000000000) pt57.2 hd10.1 (by norm_num)) (imul_px (-269143351/5000000000) (269143351/5000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4989423487/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (10005407263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-325205431/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (85265001/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2542904843/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (27399017/100000000) := imul_nn (2542904843/10000000000) (27399017/100000000) hp10 hc10 (by norm_num)
  have hi10 : (-89054937/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (58372867/5000000000) := imul_px (-89054937/5000000000) (58372867/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2836487057/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4206602021/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-946600927/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2515310887/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp135 rp136 h1 h2
  have hx11r : (615632035495104009009/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2467801113687179914239/47104000000000000000) := imul_nn (615632035495104009009/11776000000000000000) (2467801113687179914239/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (263807/131072) (278529/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (4237/2048) (7361/131072) (by norm_num) hx11
  have hc11r : (-658814871/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2138118907/5000000000) := cos_encl2 _ (4237/2048) (isub (-658814871/1250000000) (-2138118907/5000000000) (imul_py (-2388572551/5000000000) (-29810073/62500000) pt60.1 hd11.1 (by norm_num)) (imul_px (-246686933/5000000000) (246686933/5000000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8503013101/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2263358929/2500000000) := sin_encl2 _ (4237/2048) (iadd (8503013101/10000000000) (2263358929/2500000000) (imul_nn (4385648721/5000000000) (70281211/80000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-268284341/10000000000) (268284341/10000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-658814871/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2138118907/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8503013101/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2263358929/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1367950189/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-514878453/5000000000) := imul_px (-1367950189/10000000000) (-514878453/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2047602787/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2349796893/10000000000) := imul_nn (2047602787/10000000000) (2349796893/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (172200957/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (230732723/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5525204629/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2680824881/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp137 rp138 h1 h2
  have hx12r : (1275942411812711748051/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2557349133350188597629/47104000000000000000) := imul_nn (1275942411812711748051/23552000000000000000) (2557349133350188597629/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (2049995/524288) (2111029/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (8127/2048) (30517/524288) (by norm_num) hx12
  have hc12r : (-7201513739/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6333612537/10000000000) := cos_encl2 _ (8127/2048) (isub (-7201513739/10000000000) (-6333612537/10000000000) (imul_py (-677330013/1000000000) (-3380913073/5000000000) pt63.1 hd12.1 (by norm_num)) (imul_nx (-428213609/10000000000) (428213609/10000000000) pt63.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-7751043633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6950080233/10000000000) := sin_encl2 _ (8127/2048) (iadd (-7751043633/10000000000) (-6950080233/10000000000) (imul_py (-919599143/1250000000) (-3672165361/5000000000) pt63.2 hd12.1 (by norm_num)) (imul_nx (-394250489/10000000000) (394250489/10000000000) pt63.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-7201513739/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-6333612537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-7751043633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-6950080233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-55620469/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-724198139/5000000000) := imul_px (-55620469/312500000) (-724198139/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1915671389/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-794686309/5000000000) := imul_px (-1915671389/10000000000) (-794686309/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (2525168917/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2967525429/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-3720438009/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-4270197499/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-2596584751/10000000000) (-64115617/625000000) hM hS12 (by norm_num)
  have e2 := imul_px (-81286089043/5000000000) (-93098174303/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-166861407/78125000) (-2172594417/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-186527022933/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-111504779511/10000000000) := iadd (-186527022933/10000000000) (-111504779511/10000000000) (iadd (-165168762837/10000000000) (-3764960967/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (55053335597/10000000000) (64836058463/5000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (1734767733/10000000000) (1627691629/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (-5747014167/2500000000) (-2384058927/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (14174084751/2000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (150925405861/10000000000) := isub (14174084751/2000000000) (150925405861/10000000000) (isub (51797952339/10000000000) (127937349193/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (588410987/10000000000) (389343283/5000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-41854597423/10000000000) (-17325625929/5000000000) hT hi12 (by norm_num)
  have hY := iadd (-10316546609/2500000000) (-8468141323/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-19443604801/5000000000) (-6315541573/2000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (322841313/5000000000) (838106233/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-7945063167/2000000000) (-32223390491/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4776178830301/10000000000) (-4755488620913/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (27252303413/10000000000) (5120748437/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (34439160093/500000000) (425045290511/5000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-7847737017/10000000000) (-2165703241/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (680935464843/10000000000) (42287958727/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7291351801/10000000000) (-3947213483/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (94478042491/1250000000) (228739728349/2500000000) hw hi12 (by norm_num)
  have hZI := isub (-922250265197/10000000000) (-759771553411/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-82431010891/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-21249589673/2500000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (80577603269/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (41377968109/2500000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21249589673/2500000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (21249589673/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (80577603269/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (9/16) (19/32) (1029153/47104) (4146491/16777216) (21249589673/2500000000) (80577603269/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (513477/23552) ≤ t) (h4 : t ≤ (1029153/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (513477/23552) ≤ t ∧ t ≤ (1029153/47104) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (177957567415950415839/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (356677250157861996801/23552000000000000000) := imul_nn (177957567415950415839/11776000000000000000) (356677250157861996801/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (667201/262144) (675775/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (2623/1024) (4287/262144) (by norm_num) hx2
  have hc2r : (-8453878309/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4136748769/5000000000) := cos_encl2 _ (2623/1024) (isub (-8453878309/10000000000) (-4136748769/5000000000) (imul_py (-8364247159/10000000000) (-522695543/625000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-1792623/200000000) (1792623/200000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5343299811/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1123520787/2000000000) := sin_encl2 _ (2623/1024) (iadd (5343299811/10000000000) (1123520787/2000000000) (imul_nn (342505339/625000000) (2740409161/5000000000) pt33.2 hd2.1 (by norm_num)) (imul_nx (-136785613/10000000000) (136785613/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8453878309/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4136748769/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5343299811/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1123520787/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1400423953/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2682349059/5000000000) := imul_px (-1400423953/2500000000) (-2682349059/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (138588017/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3722328059/10000000000) := imul_nn (138588017/400000000) (3722328059/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1099576047/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2317650941/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (138588017/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3722328059/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (282056071073978278953/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1130640132720566327847/47104000000000000000) := imul_nn (282056071073978278953/11776000000000000000) (1130640132720566327847/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5350059/1048576) (5403989/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5251/1024) (26965/1048576) (by norm_num) hx3
  have hc3r : (3800238379/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (534015057/1250000000) := cos_encl2 _ (5251/1024) (isub (3800238379/10000000000) (534015057/1250000000) (imul_nn (4035512021/10000000000) (2018423407/5000000000) pt36.1 hd3.1 (by norm_num)) (imul_nx (-117636821/5000000000) (117636821/5000000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-185055853/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4521072901/5000000000) := sin_encl2 _ (5251/1024) (iadd (-185055853/200000000) (-4521072901/5000000000) (imul_py (-9148981791/10000000000) (-9145956661/10000000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-103810859/10000000000) (103810859/10000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3800238379/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (534015057/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-185055853/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4521072901/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1912537249/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1112558573/5000000000) := imul_nn (1912537249/10000000000) (1112558573/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2409640339/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-455061997/1000000000) := imul_px (-2409640339/5000000000) (-455061997/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (6310841437/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1715104757/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1354580253/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-828291911/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (355915134832139598483/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (71335450031526704967/2355200000000000000) := imul_nn (355915134832139598483/11776000000000000000) (71335450031526704967/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5338329/1048576) (5406503/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10493/2048) (34087/1048576) (by norm_num) hx4
  have hc4r : (3696502773/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (268411903/625000000) := cos_encl2 _ (10493/2048) (isub (3696502773/10000000000) (268411903/625000000) (imul_nn (499311343/1250000000) (3996602477/10000000000) pt39.1 hd4.1 (by norm_num)) (imul_nx (-297987971/10000000000) (297987971/10000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4648277291/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9031868819/10000000000) := sin_encl2 _ (10493/2048) (iadd (-4648277291/5000000000) (-9031868819/10000000000) (imul_py (-4583316721/5000000000) (-9161789959/10000000000) pt39.2 hd4.1 (by norm_num)) (imul_px (-6496057/500000000) (6496057/500000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3696502773/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (268411903/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4648277291/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9031868819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1554187437/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (471399147/2500000000) := imul_nn (1554187437/10000000000) (471399147/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-1020443731/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1898715883/5000000000) := imul_px (-1020443731/2500000000) (-1898715883/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3932514437/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (68328247/78125000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5436355177/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4625723677/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (826409350962445291659/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (165635785589620726347/4710400000000000000) := imul_nn (826409350962445291659/23552000000000000000) (165635785589620726347/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3851191/1048576) (3930185/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7599/2048) (39497/1048576) (by norm_num) hx5
  have hc5r : (-8628076533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8216295723/10000000000) := cos_encl2 _ (7599/2048) (isub (-8628076533/10000000000) (-8216295723/10000000000) (imul_py (-2106293647/2500000000) (-2104799417/2500000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-40580389/2000000000) (40580389/2000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5704043737/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2532757813/5000000000) := sin_encl2 _ (7599/2048) (iadd (-5704043737/10000000000) (-2532757813/5000000000) (imul_py (-5386690373/10000000000) (-538286899/1000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-79338341/2500000000) (79338341/2500000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8628076533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8216295723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5704043737/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2532757813/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3318185813/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1502414099/5000000000) := imul_px (-3318185813/10000000000) (-1502414099/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2193661233/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-231567313/1250000000) := imul_px (-2193661233/10000000000) (-231567313/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (4546843061/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2870593709/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-763001641/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6478262181/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (920027276980334409717/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (368798926607075286717/9420800000000000000) := imul_nn (920027276980334409717/23552000000000000000) (368798926607075286717/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1430571/1048576) (1518549/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (45/32) (43989/1048576) (by norm_num) hx6
  have hc6r : (1222761269/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (102594669/500000000) := cos_encl2 _ (45/32) (isub (1222761269/10000000000) (102594669/500000000) (imul_nn (1636606623/10000000000) (819024013/5000000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-206922677/5000000000) (206922677/5000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9787529009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986729151/2000000000) := sin_encl2 _ (45/32) (iadd (9787529009/10000000000) (1986729151/2000000000) (imul_nn (616015441/625000000) (2466231927/2500000000) pt45.2 hd6.1 (by norm_num)) (imul_px (-68718047/10000000000) (68718047/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1222761269/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (102594669/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9787529009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1986729151/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (49877761/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (141630799/2000000000) := imul_nn (49877761/1250000000) (141630799/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3193951567/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1714160929/5000000000) := imul_nn (3193951567/10000000000) (1714160929/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4945865149/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6449341413/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4436064843/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3049940323/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (999180105605995365783/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (500659816907909878803/11776000000000000000) := imul_nn (999180105605995365783/23552000000000000000) (500659816907909878803/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1238591/262144) (1262529/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4885/1024) (11969/262144) (by norm_num) hx7
  have hc7r : (62222761/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1036671401/10000000000) := cos_encl2 _ (4885/1024) (isub (62222761/5000000000) (1036671401/10000000000) (imul_nn (72531967/1250000000) (580861187/10000000000) pt48.1 hd7.1 (by norm_num)) (imul_nx (-227905107/5000000000) (227905107/5000000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-5004818393/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973094509/5000000000) := sin_encl2 _ (4885/1024) (iadd (-5004818393/5000000000) (-4973094509/5000000000) (imul_py (-9983115761/10000000000) (-9972710043/10000000000) pt48.2 hd7.1 (by norm_num)) (imul_px (-1060841/400000000) (1060841/400000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (62222761/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1036671401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-5004818393/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4973094509/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (36880157/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (81621467/2500000000) := imul_nn (36880157/10000000000) (81621467/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (-3152401953/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-736902809/2500000000) := imul_px (-3152401953/10000000000) (-736902809/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2491372653/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6775827281/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1897116699/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5997551559/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (1067745404496657048777/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2140063500945345234231/47104000000000000000) := imul_nn (1067745404496657048777/23552000000000000000) (2140063500945345234231/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1419001/1048576) (1520903/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2871/2048) (50951/1048576) (by norm_num) hx8
  have hc8r : (600204969/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2160372747/10000000000) := cos_encl2 _ (2871/2048) (isub (600204969/5000000000) (2160372747/10000000000) (imul_nn (1679398883/10000000000) (840691901/5000000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-95797789/2000000000) (95797789/2000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9764297277/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9939333571/10000000000) := sin_encl2 _ (2871/2048) (iadd (9764297277/10000000000) (9939333571/10000000000) (imul_nn (4922998413/5000000000) (4928817011/5000000000) pt51.2 hd8.1 (by norm_num)) (imul_px (-81699549/10000000000) (81699549/10000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (600204969/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2160372747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9764297277/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9939333571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (327263869/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (628520147/10000000000) := imul_nn (327263869/10000000000) (628520147/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2662008707/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (115666547/400000000) := imul_nn (2662008707/10000000000) (115666547/400000000) hp8 hs8 (by norm_num)
  have hS8 : (212400367/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1851086857/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4926458089/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-776471971/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (282056071074097405617/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2261280265440219796983/47104000000000000000) := imul_nn (282056071074097405617/5888000000000000000) (2261280265440219796983/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (513965/131072) (527443/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (1017/256) (6739/131072) (by norm_num) hx9
  have hc9r : (-356033883/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-794027883/1250000000) := cos_encl2 _ (1017/256) (isub (-356033883/500000000) (-794027883/1250000000) (imul_py (-3370452587/5000000000) (-134639911/200000000) pt54.1 hd9.1 (by norm_num)) (imul_nx (-189886243/5000000000) (189886243/5000000000) pt54.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7733067691/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1406028877/2000000000) := sin_encl2 _ (1017/256) (iadd (-7733067691/10000000000) (-1406028877/2000000000) (imul_py (-7386487491/10000000000) (-1475344917/2000000000) pt54.2 hd9.1 (by norm_num)) (imul_nx (-1732901/50000000) (1732901/50000000) pt54.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-356033883/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-794027883/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7733067691/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1406028877/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-965850807/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1608881111/10000000000) := imul_px (-965850807/5000000000) (-1608881111/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2097831141/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-890291981/5000000000) := imul_px (-2097831141/10000000000) (-890291981/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (3378307561/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5795466317/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-702428923/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2443235923/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (118232448579482314347/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51515486004587378859/1024000000000000000) := imul_nn (118232448579482314347/2355200000000000000) (51515486004587378859/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6520193/1048576) (6633087/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12845/2048) (56447/1048576) (by norm_num) hx10
  have hc10r : (4989423487/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10005407263/10000000000) := cos_encl2 _ (12845/2048) (isub (4989423487/5000000000) (10005407263/10000000000) (imul_nn (312027589/312500000) (9999371389/10000000000) pt57.1 hd10.1 (by norm_num)) (imul_nx (-3017937/5000000000) (3017937/5000000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-325205431/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (85265001/2000000000) := sin_encl2 _ (12845/2048) (iadd (-325205431/5000000000) (85265001/2000000000) (imul_py (-87597/7812500) (-111961697/10000000000) pt57.2 hd10.1 (by norm_num)) (imul_px (-269143351/5000000000) (269143351/5000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4989423487/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (10005407263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-325205431/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (85265001/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (473271163/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (637419043/2500000000) := imul_nn (473271163/2000000000) (637419043/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-82872043/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (54320163/5000000000) := imul_px (-82872043/5000000000) (54320163/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (359041461/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8345142489/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1797508329/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-29861447/62500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (615632035495104009009/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2467801113687179914239/47104000000000000000) := imul_nn (615632035495104009009/11776000000000000000) (2467801113687179914239/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (263807/131072) (278529/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (4237/2048) (7361/131072) (by norm_num) hx11
  have hc11r : (-658814871/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2138118907/5000000000) := cos_encl2 _ (4237/2048) (isub (-658814871/1250000000) (-2138118907/5000000000) (imul_py (-2388572551/5000000000) (-29810073/62500000) pt60.1 hd11.1 (by norm_num)) (imul_px (-246686933/5000000000) (246686933/5000000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8503013101/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2263358929/2500000000) := sin_encl2 _ (4237/2048) (iadd (8503013101/10000000000) (2263358929/2500000000) (imul_nn (4385648721/5000000000) (70281211/80000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-268284341/10000000000) (268284341/10000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-658814871/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2138118907/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8503013101/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2263358929/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1269190411/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-955412957/10000000000) := imul_px (-1269190411/10000000000) (-955412957/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1899774813/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2180152251/10000000000) := imul_nn (1899774813/10000000000) (2180152251/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (895094593/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1847432383/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5290258503/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2597679269/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-3002077623/10000000000) (-1678302361/10000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-23116870793/2000000000) (-7079274361/1250000000) hT hI11 (by norm_num)
  have e3 := icmul (-13961094521/10000000000) (-10509542527/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-132547526109/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-2150688743/312500000) := iadd (-132547526109/10000000000) (-2150688743/312500000) (iadd (-29646607897/2500000000) (-58312497249/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (97573557729/10000000000) (161454702723/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (38965189/400000000) (2149167517/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (20897522943/10000000000) (23981674761/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (71442715451/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (27916610011/2000000000) := isub (71442715451/10000000000) (27916610011/2000000000) (isub (23856097553/2500000000) (80240286499/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (179139929/5000000000) (103121721/2000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (41418591697/10000000000) (47633114589/10000000000) hT hi11 (by norm_num)
  have hY := iadd (8355374311/2000000000) (24074361597/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-27729940537/10000000000) (-20829763031/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-221421713/2500000000) (-356207777/5000000000) hM hi11 (by norm_num)
  have hYI := isub (-27017524983/10000000000) (-19944076179/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4776120236551/10000000000) (-4755430027163/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (510980689/125000000) (27310658331/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (90867989281/2000000000) (303090300301/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (7765985943/10000000000) (1488534831/1250000000) hwi hi11 (by norm_num)
  have hZ := iadd (115526483087/2500000000) (2472355517/40000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1386497027/2000000000) (-488197571/1250000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-1041266928477/10000000000) (-451712309529/5000000000) hw hi11 (by norm_num)
  have hZI := isub (896492133923/10000000000) (1037361347909/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-153121085189/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-85027984043/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17641272123/2000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (80475305319/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (85027984043/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (85027984043/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (17641272123/2000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (19/32) (5/8) (1029153/47104) (4040111/16777216) (85027984043/10000000000) (17641272123/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1029153/47104) ≤ t) (h4 : t ≤ (128919/5888)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1029153/47104) ≤ t ∧ t ≤ (128919/5888) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp139 rp140 h1 h2
  have hx2r : (356677250156925467571/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (44679920685361079223/2944000000000000000) := imul_nn (356677250156925467571/23552000000000000000) (44679920685361079223/2944000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2703095/1048576) (2737417/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5313/2048) (17161/1048576) (by norm_num) hx2
  have hc2r : (-8624217317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8452726561/10000000000) := cos_encl2 _ (5313/2048) (isub (-8624217317/10000000000) (-8452726561/10000000000) (imul_py (-8539043727/10000000000) (-8537900151/10000000000) pt104.1 hd2.1 (by norm_num)) (imul_px (-8517359/1000000000) (8517359/1000000000) pt104.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (506385239/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5344049431/10000000000) := sin_encl2 _ (5313/2048) (iadd (506385239/1000000000) (5344049431/10000000000) (imul_nn (2601801211/5000000000) (5204299399/10000000000) pt104.2 hd2.1 (by norm_num)) (imul_nx (-8734377/625000000) (8734377/625000000) pt104.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8624217317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8452726561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (506385239/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5344049431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2919849071/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1370228433/2500000000) := imul_px (-2919849071/5000000000) (-1370228433/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (656700247/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3618604957/10000000000) := imul_nn (656700247/2000000000) (3618604957/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2080150929/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1129771567/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (656700247/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3618604957/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp141 rp142 h1 h2
  have hx3r : (565320066359346120117/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (141631997642918682081/5888000000000000000) := imul_nn (565320066359346120117/23552000000000000000) (141631997642918682081/5888000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2701919/524288) (2728865/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10607/2048) (13473/524288) (by norm_num) hx3
  have hc3r : (4269432309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (118247091/250000000) := cos_encl2 _ (10607/2048) (isub (4269432309/10000000000) (118247091/250000000) (imul_nn (4498914989/10000000000) (14063753/31250000) pt105.1 hd3.1 (by norm_num)) (imul_nx (-5737067/250000000) (5737067/250000000) pt105.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1809146697/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-550717807/625000000) := sin_encl2 _ (10607/2048) (iadd (-1809146697/2000000000) (-550717807/625000000) (imul_py (-4465041747/5000000000) (-8927134903/10000000000) pt105.2 hd3.1 (by norm_num)) (imul_px (-115649991/10000000000) (115649991/10000000000) pt105.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4269432309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (118247091/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1809146697/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-550717807/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2148667401/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (159349207/625000000) := imul_nn (2148667401/10000000000) (159349207/625000000) hp3 hc3 (by norm_num)
  have hi3 : (-609499331/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4434535793/10000000000) := imul_px (-609499331/1250000000) (-4434535793/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6308969259/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (353433679/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1592493413/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-203982709/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp143 rp144 h1 h2
  have hx4r : (713354500314329491287/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (8935984137066491841/294400000000000000) := imul_nn (713354500314329491287/23552000000000000000) (8935984137066491841/294400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5405939/1048576) (5474061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10625/2048) (34061/1048576) (by norm_num) hx4
  have hc4r : (1339849/3125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (121687349/250000000) := cos_encl2 _ (10625/2048) (isub (1339849/3125000) (121687349/250000000) (imul_nn (457629757/1000000000) (457871319/1000000000) pt106.1 hd4.1 (by norm_num)) (imul_nx (-28878077/1000000000) (28878077/1000000000) pt106.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-903891559/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1747352747/2000000000) := sin_encl2 _ (10625/2048) (iadd (-903891559/1000000000) (-1747352747/2000000000) (imul_py (-8890184787/10000000000) (-4442747269/5000000000) pt106.2 hd4.1 (by norm_num)) (imul_px (-148730803/10000000000) (148730803/10000000000) pt106.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1339849/3125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (121687349/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-903891559/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1747352747/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1802678141/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (27896957/125000000) := imul_nn (1802678141/10000000000) (27896957/125000000) hp4 hc4 (by norm_num)
  have hi4 : (-1036090611/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-734671081/2000000000) := imul_px (-1036090611/2500000000) (-734671081/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (40558237/50000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (465021507/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5736855857/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4489286241/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp145 rp146 h1 h2
  have hx5r : (1656357855894331117551/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (20748712623320647581/588800000000000000) := imul_nn (1656357855894331117551/47104000000000000000) (20748712623320647581/588800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3929975/1048576) (4009097/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7753/2048) (39561/1048576) (by norm_num) hx5
  have hc5r : (-1644646047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7764466763/10000000000) := cos_encl2 _ (7753/2048) (isub (-1644646047/2000000000) (-7764466763/10000000000) (imul_py (-3998347087/5000000000) (-998875353/1250000000) pt107.1 hd5.1 (by norm_num)) (imul_nx (-226536061/10000000000) (226536061/10000000000) pt107.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1261221399/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2849215037/5000000000) := sin_encl2 _ (7753/2048) (iadd (-1261221399/2000000000) (-2849215037/5000000000) (imul_py (-6004405241/10000000000) (-1500032957/2500000000) pt107.2 hd5.1 (by norm_num)) (imul_nx (-150850877/5000000000) (150850877/5000000000) pt107.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1644646047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7764466763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1261221399/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2849215037/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-665122981/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2839587261/10000000000) := imul_px (-665122981/2000000000) (-2839587261/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-159393593/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2084005243/10000000000) := imul_px (-159393593/625000000) (-2084005243/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (957206499/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6460842879/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1657430669/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1643322871/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp147 rp148 h1 h2
  have hx6r : (1843994633033499258513/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (46198367802705272091/1177600000000000000) := imul_nn (1843994633033499258513/47104000000000000000) (46198367802705272091/1177600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1518535/1048576) (1606713/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (763/512) (44089/1048576) (by norm_num) hx6
  have hc6r : (192467623/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (305962527/2500000000) := cos_encl2 _ (763/512) (isub (192467623/5000000000) (305962527/2500000000) (imul_nn (160807399/2000000000) (804748359/10000000000) pt108.1 hd6.1 (by norm_num)) (imul_px (-419101749/10000000000) (419101749/10000000000) pt108.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4962459313/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000701649/5000000000) := sin_encl2 _ (763/512) (iadd (4962459313/5000000000) (5000701649/5000000000) (imul_nn (2489688879/2500000000) (1245945801/1250000000) pt108.2 hd6.1 (by norm_num)) (imul_px (-3383689/1000000000) (3383689/1000000000) pt108.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (192467623/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (305962527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4962459313/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000701649/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (15701927/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (446702457/10000000000) := imul_nn (15701927/1250000000) (446702457/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3238785741/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3650489051/10000000000) := imul_nn (3238785741/10000000000) (3650489051/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4911647911/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (863443167/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1262091901/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2922802433/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp149 rp150 h1 h2
  have hx7r : (2002639267629761310987/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (62716197626544190869/1472000000000000000) := imul_nn (2002639267629761310987/47104000000000000000) (62716197626544190869/1472000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5050103/1048576) (5145865/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (9957/2048) (47881/1048576) (by norm_num) hx7
  have hc7r : (51781361/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1940259981/10000000000) := cos_encl2 _ (9957/2048) (isub (51781361/500000000) (1940259981/10000000000) (imul_nn (92947973/625000000) (1488719633/10000000000) pt109.1 hd7.1 (by norm_num)) (imul_nx (-112885087/2500000000) (112885087/2500000000) pt109.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9956544029/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9810276259/10000000000) := sin_encl2 _ (9957/2048) (iadd (-9956544029/10000000000) (-9810276259/10000000000) (imul_py (-9888564803/10000000000) (-1975651097/2000000000) pt109.2 hd7.1 (by norm_num)) (imul_px (-33989613/5000000000) (33989613/5000000000) pt109.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (51781361/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1940259981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9956544029/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9810276259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (153457089/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (129874083/2000000000) := imul_nn (153457089/5000000000) (129874083/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (-104133679/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-363416587/1250000000) := imul_px (-104133679/312500000) (-363416587/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (5218562089/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7556915751/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-2095161333/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5830135129/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp151 rp152 h1 h2
  have hx8r : (2140063500943466000853/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (268079524111937644113/5888000000000000000) := imul_nn (2140063500943466000853/47104000000000000000) (268079524111937644113/5888000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (190111/131072) (202849/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1535/1024) (6369/131072) (by norm_num) hx8
  have hc8r : (231601121/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (600888977/5000000000) := cos_encl2 _ (1535/1024) (isub (231601121/10000000000) (600888977/5000000000) (imul_nn (143253247/2000000000) (17927821/250000000) pt110.1 hd8.1 (by norm_num)) (imul_px (-242332557/5000000000) (242332557/5000000000) pt110.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1985526663/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2502274997/2500000000) := sin_encl2 _ (1535/1024) (iadd (1985526663/2000000000) (2502274997/2500000000) (imul_nn (4981239493/5000000000) (9974254317/10000000000) pt110.2 hd8.1 (by norm_num)) (imul_px (-34845671/10000000000) (34845671/10000000000) pt110.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (231601121/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (600888977/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1985526663/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2502274997/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (31570331/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (373109537/10000000000) := imul_nn (31570331/5000000000) (373109537/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2706538481/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3107471431/10000000000) := imul_nn (2706538481/10000000000) (3107471431/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5281702751/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (991253161/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5674106851/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1361331849/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp153 rp154 h1 h2
  have hx9r : (565320066359584883613/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (283263995285723013009/5888000000000000000) := imul_nn (565320066359584883613/11776000000000000000) (283263995285723013009/5888000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2109639/524288) (2163513/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4173/1024) (26937/524288) (by norm_num) hx9
  have hc9r : (-6362383661/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2764303417/5000000000) := cos_encl2 _ (4173/1024) (isub (-6362383661/10000000000) (-2764303417/5000000000) (imul_py (-5949421457/10000000000) (-2970784519/5000000000) pt111.1 hd9.1 (by norm_num)) (imul_nx (-103240551/2500000000) (103240551/2500000000) pt111.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2085839031/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7721405757/10000000000) := sin_encl2 _ (4173/1024) (iadd (-2085839031/2500000000) (-7721405757/10000000000) (imul_py (-401884263/500000000) (-8027076621/10000000000) pt111.2 hd9.1 (by norm_num)) (imul_nx (-19104429/625000000) (19104429/625000000) pt111.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-6362383661/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2764303417/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2085839031/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7721405757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1848666757/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-700138441/5000000000) := imul_px (-1848666757/10000000000) (-700138441/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1212131013/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-48891639/250000000) := imul_px (-1212131013/5000000000) (-48891639/250000000) hp9 hs9 (by norm_num)
  have hS9 : (1716517997/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3264874203/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-8098368877/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2339164629/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp155 rp156 h1 h2
  have hx10r : (236971235620913813583/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6453194947909008957/128000000000000000) := imul_nn (236971235620913813583/4710400000000000000) (6453194947909008957/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (22161/524288) (78703/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (197/2048) (28271/524288) (by norm_num) hx10
  have hc10r : (4943755833/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (312673773/312500000) := cos_encl2 _ (197/2048) (isub (4943755833/5000000000) (312673773/312500000) (imul_nn (9939300673/10000000000) (9953771729/10000000000) pt112.1 hd10.1 (by norm_num)) (imul_px (-51789007/10000000000) (51789007/10000000000) pt112.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (422301269/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1497165133/10000000000) := sin_encl2 _ (197/2048) (iadd (422301269/10000000000) (1497165133/10000000000) (imul_nn (19180701/200000000) (120053919/1250000000) pt112.2 hd10.1 (by norm_num)) (imul_px (-536733781/10000000000) (536733781/10000000000) pt112.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4943755833/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (312673773/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (422301269/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1497165133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (146543551/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2739943727/10000000000) := imul_nn (146543551/625000000) (2739943727/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (100143339/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (409986839/10000000000) := imul_nn (100143339/10000000000) (409986839/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (577773281/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (9269692133/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3999112769/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-4268342419/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp157 rp158 h1 h2
  have hx11r : (1233900556842648796701/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (309134260674008186697/5888000000000000000) := imul_nn (1233900556842648796701/23552000000000000000) (309134260674008186697/5888000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1114107/524288) (1172997/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4467/2048) (29445/524288) (by norm_num) hx11
  have hc11r : (-6191807493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5262337983/10000000000) := cos_encl2 _ (4467/2048) (isub (-6191807493/10000000000) (-5262337983/10000000000) (imul_py (-1432898081/2500000000) (-89414893/156250000) pt113.1 hd11.1 (by norm_num)) (imul_px (-460215169/10000000000) (460215169/10000000000) pt113.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (3929809937/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4258168579/5000000000) := sin_encl2 _ (4467/2048) (iadd (3929809937/5000000000) (4258168579/5000000000) (imul_nn (4090758439/5000000000) (4097220077/5000000000) pt113.2 hd11.1 (by norm_num)) (imul_nx (-80474251/2500000000) (80474251/2500000000) pt113.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-6191807493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5262337983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (3929809937/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4258168579/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1607068351/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-293932781/2500000000) := imul_px (-1607068351/10000000000) (-293932781/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (351205101/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (138149643/625000000) := imul_nn (351205101/2000000000) (138149643/625000000) hp11 hs11 (by norm_num)
  have hS11 : (4170664459/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (8093961009/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-6242200033/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2057948131/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp159 rp160 h1 h2
  have hx12r : (2557349133348305247639/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (320351680384134296667/5888000000000000000) := imul_nn (2557349133348305247639/47104000000000000000) (320351680384134296667/5888000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (4221447/1048576) (4343289/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2091/512) (60921/1048576) (by norm_num) hx12
  have hc12r : (-3174274287/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5398627713/10000000000) := cos_encl2 _ (2091/512) (isub (-3174274287/5000000000) (-5398627713/10000000000) (imul_py (-293927443/500000000) (-5868627427/10000000000) pt114.1 hd12.1 (by norm_num)) (imul_nx (-234999857/5000000000) (234999857/5000000000) pt114.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4215600287/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-120851159/156250000) := sin_encl2 _ (2091/512) (iadd (-4215600287/5000000000) (-120851159/156250000) (imul_py (-404483199/500000000) (-807601077/1000000000) pt114.2 hd12.1 (by norm_num)) (imul_nx (-170768297/5000000000) (170768297/5000000000) pt114.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-3174274287/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-5398627713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4215600287/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-120851159/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-784522281/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-142792299/1250000000) := imul_px (-784522281/5000000000) (-142792299/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-104188613/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1636598643/10000000000) := imul_px (-104188613/500000000) (-1636598643/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (2601619897/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (6951622617/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-8325972293/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1847273387/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp161 rp162 h1 h2
  have hx13r : (2639725326078647842647/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (33067070621469901317/588800000000000000) := imul_nn (2639725326078647842647/47104000000000000000) (33067070621469901317/588800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1513849/262144) (1545351/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (5975/1024) (15751/262144) (by norm_num) hx13
  have hc13r : (2183880721/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1854513889/2000000000) := cos_encl2 _ (5975/1024) (isub (2183880721/2500000000) (1854513889/2000000000) (imul_nn (2248978031/2500000000) (1802436041/2000000000) pt115.1 hd13.1 (by norm_num)) (imul_nx (-6509731/250000000) (6509731/250000000) pt115.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2437579701/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-473042197/1250000000) := sin_encl2 _ (5975/1024) (iadd (-2437579701/5000000000) (-473042197/1250000000) (imul_py (-4333659881/10000000000) (-4325837097/10000000000) pt115.2 hd13.1 (by norm_num)) (imul_px (-541499521/10000000000) (541499521/10000000000) pt115.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (2183880721/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (1854513889/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2437579701/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-473042197/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (70328921/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (438164579/2000000000) := imul_nn (70328921/400000000) (438164579/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-575925093/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-152336833/2000000000) := imul_px (-575925093/5000000000) (-152336833/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (2179921461/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1142805689/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-9477822479/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-4456230939/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp163 rp164 h1 h2
  have hx14r : (33949922099307078387/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (42528078984598087461/736000000000000000) := imul_nn (33949922099307078387/588800000000000000) (42528078984598087461/736000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (582309/524288) (647003/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2401/2048) (32347/524288) (by norm_num) hx14
  have hc14r : (3303719037/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4448388879/10000000000) := cos_encl2 _ (2401/2048) (isub (3303719037/10000000000) (4448388879/10000000000) (imul_nn (1936180937/5000000000) (1939873021/5000000000) pt116.1 hd14.1 (by norm_num)) (imul_px (-568642837/10000000000) (568642837/10000000000) pt116.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (447989507/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728034677/5000000000) := sin_encl2 _ (2401/2048) (iadd (447989507/500000000) (4728034677/5000000000) (imul_nn (1149894857/1250000000) (4608350319/5000000000) pt116.2 hd14.1 (by norm_num)) (imul_px (-59842179/2500000000) (59842179/2500000000) pt116.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3303719037/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4448388879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (447989507/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (4728034677/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (634852333/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1008105637/10000000000) := imul_nn (634852333/10000000000) (1008105637/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (860869767/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (535739853/2500000000) := imul_nn (860869767/5000000000) (535739853/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (998939051/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (10150551149/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1551216589/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-2313271527/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp166 rp167 h1 h2
  have hx15r : (2786997988613976353463/47104000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1363746577640668221/23000000000000000) := imul_nn (2786997988613976353463/47104000000000000000) (1363746577640668221/23000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (343177/131072) (359799/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (1373/512) (8311/131072) (by norm_num) hx15
  have hc15r : (-9242208841/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4330626713/5000000000) := cos_encl2 _ (1373/512) (isub (-9242208841/10000000000) (-4330626713/5000000000) (imul_py (-4480368967/5000000000) (-8942724333/10000000000) pt165.1 hd15.1 (by norm_num)) (imul_px (-281470907/10000000000) (281470907/10000000000) pt165.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1930972959/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (5007232773/10000000000) := sin_encl2 _ (1373/512) (iadd (1930972959/5000000000) (5007232773/10000000000) (imul_nn (177205099/400000000) (277440701/625000000) pt165.2 hd15.1 (by norm_num)) (imul_nx (-568181557/10000000000) (568181557/10000000000) pt165.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-9242208841/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4330626713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1930972959/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (5007232773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-1007383387/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1594128677/10000000000) := imul_px (-1007383387/5000000000) (-1594128677/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (355401143/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (272889479/2500000000) := imul_nn (355401143/5000000000) (272889479/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (2979928481/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1069552809/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-7045280659/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1221713611/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-233964677/625000000) (-55873659/500000000) hM hS15 (by norm_num)
  have e2 := imul_px (-123406323/8000000) (-13346321203/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-3022150161/1000000000) (-4782386031/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-1470490939/78125000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-51722045741/10000000000) := iadd (-1470490939/78125000) (-51722045741/10000000000) (iadd (-79000669291/5000000000) (-13905057793/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4166851/640000) (187344671989/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (114535651/2500000000) (3082310289/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (1066203429/1000000000) (818668437/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (22825683923/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (35244899019/2000000000) := isub (22825683923/5000000000) (35244899019/2000000000) (isub (31012368293/5000000000) (37377305877/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (597798253/10000000000) (55091279/625000000) hM hr15 (by norm_num)
  have u2 := imul_nn (7764991349/5000000000) (23899890451/10000000000) hT hi15 (by norm_num)
  have hY := iadd (16127780951/10000000000) (4956270183/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-44113742823/10000000000) (-6965872581/2000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-477556589/10000000000) (-266550857/10000000000) hM hi15 (by norm_num)
  have hYI := isub (-21923595983/5000000000) (-8587951579/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-599592105779/1250000000) (-95513810981/200000000) hm hsq (by norm_num)
  have hwi := imul_nn (2731065833/1000000000) (10947605299/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (761306525671/10000000000) (966430602141/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (1941247837/10000000000) (5974972613/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (190811943377/2500000000) (486202787377/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5514217853/5000000000) (-4353670363/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-130897901887/2500000000) (-339457175949/10000000000) hw hi15 (by norm_num)
  have hZI := isub (328428740243/10000000000) (103847587437/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-98186625121/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-27191841511/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16162968779/2500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (40206549257/2000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (27191841511/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (27191841511/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (16162968779/2500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (9/16) (5/8) (128919/5888) (1828685/8388608) (27191841511/5000000000) (16162968779/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_H2_c7
end EM

#print axioms EM.RB2_H2_c7.tile0
#print axioms EM.RB2_H2_c7.tile1
#print axioms EM.RB2_H2_c7.tile2
#print axioms EM.RB2_H2_c7.tile3
#print axioms EM.RB2_H2_c7.tile4
#print axioms EM.RB2_H2_c7.tile5
#print axioms EM.RB2_H2_c7.tile6
#print axioms EM.RB2_H2_c7.tile7
