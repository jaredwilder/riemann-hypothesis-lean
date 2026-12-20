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
namespace RB2_H2_c8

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

theorem pt0 : ((-1998467109/2500000000) ≤ Real.cos (2557/1024) ∧ Real.cos (2557/1024) ≤ (-1598773687/2000000000)) ∧ ((751020841/1250000000) ≤ Real.sin (2557/1024) ∧ Real.sin (2557/1024) ≤ (6008166729/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((384894781/1250000000) ≤ Real.cos (2573/512) ∧ Real.cos (2573/512) ≤ (3079158249/10000000000)) ∧ ((-1902827207/2000000000) ≤ Real.sin (2573/512) ∧ Real.sin (2573/512) ≤ (-4757068017/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((2780386513/10000000000) ≤ Real.cos (2557/512) ∧ Real.cos (2557/512) ≤ (1390193257/5000000000)) ∧ ((-9605698873/10000000000) ≤ Real.sin (2557/512) ∧ Real.sin (2557/512) ≤ (-1200712359/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4568566973/5000000000) ≤ Real.cos (7291/2048) ∧ Real.cos (7291/2048) ≤ (-1827426789/2000000000)) ∧ ((-507949051/1250000000) ≤ Real.sin (7291/2048) ∧ Real.sin (7291/2048) ≤ (-4063592407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((3254981439/10000000000) ≤ Real.cos (1269/1024) ∧ Real.cos (1269/1024) ≤ (10171817/31250000)) ∧ ((1181928349/1250000000) ≤ Real.sin (1269/1024) ∧ Real.sin (1269/1024) ≤ (9455426793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1232079241/10000000000) ≤ Real.cos (4699/1024) ∧ Real.cos (4699/1024) ≤ (-30801981/250000000)) ∧ ((-9923808783/10000000000) ≤ Real.sin (4699/1024) ∧ Real.sin (4699/1024) ≤ (-4961904391/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((355339079/1000000000) ≤ Real.cos (2473/2048) ∧ Real.cos (2473/2048) ≤ (3553390791/10000000000)) ∧ ((1869474941/2000000000) ≤ Real.sin (2473/2048) ∧ Real.sin (2473/2048) ≤ (4673687353/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 11 16 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 10 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-2025965323/2500000000) ≤ Real.cos (1929/512) ∧ Real.cos (1929/512) ≤ (-8103861291/10000000000)) ∧ ((-5858961697/10000000000) ≤ Real.sin (1929/512) ∧ Real.sin (1929/512) ≤ (-183092553/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 11 16 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 10 16 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4872789367/5000000000) ≤ Real.cos (12405/2048) ∧ Real.cos (12405/2048) ≤ (1949115747/2000000000)) ∧ ((-2241360109/10000000000) ≤ Real.sin (12405/2048) ∧ Real.sin (12405/2048) ≤ (-560340027/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 11 16 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 10 16 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-677468143/2500000000) ≤ Real.cos (3779/2048) ∧ Real.cos (3779/2048) ≤ (-2709872571/10000000000)) ∧ ((2406457337/2500000000) ≤ Real.sin (3779/2048) ∧ Real.sin (3779/2048) ≤ (9625829349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 11 16 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 10 16 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-8285702207/10000000000) ≤ Real.cos (7651/2048) ∧ Real.cos (7651/2048) ≤ (-4142851103/5000000000)) ∧ ((-2799425787/5000000000) ≤ Real.sin (7651/2048) ∧ Real.sin (7651/2048) ≤ (-5598851573/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 11 16 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 10 16 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((3456175951/5000000000) ≤ Real.cos (5607/1024) ∧ Real.cos (5607/1024) ≤ (6912351903/10000000000)) ∧ ((-7226298581/10000000000) ≤ Real.sin (5607/1024) ∧ Real.sin (5607/1024) ≤ (-361314929/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (11/16) 11 16 (1438313/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 10 16 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3473712933/5000000000) ≤ Real.cos (411/512) ∧ Real.cos (411/512) ≤ (6947425867/10000000000)) ∧ ((7192584641/10000000000) ≤ Real.sin (411/512) ∧ Real.sin (411/512) ≤ (3596292321/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (11/16) 11 16 (2733735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 10 16 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-6679492631/10000000000) ≤ Real.cos (4715/2048) ∧ Real.cos (4715/2048) ≤ (-667949263/1000000000)) ∧ ((372103407/500000000) ≤ Real.sin (4715/2048) ∧ Real.sin (4715/2048) ≤ (7442068141/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (11/16) 11 16 (1303547/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 10 16 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-8456592419/10000000000) ≤ Real.cos (7587/2048) ∧ Real.cos (7587/2048) ≤ (-4228296209/5000000000)) ∧ ((-533723193/1000000000) ≤ Real.sin (7587/2048) ∧ Real.sin (7587/2048) ≤ (-5337231929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (1246973/8388608) ≤ (((16:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (11/16) 11 16 (1246973/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 16 (by norm_num) (5/8) 10 16 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-4091653411/5000000000) ≤ Real.cos (1295/512) ∧ Real.cos (1295/512) ≤ (-8183306821/10000000000)) ∧ ((5747476791/10000000000) ≤ Real.sin (1295/512) ∧ Real.sin (1295/512) ≤ (718434599/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((3562683877/10000000000) ≤ Real.cos (10397/2048) ∧ Real.cos (10397/2048) ≤ (1781341939/5000000000)) ∧ ((-1167979583/1250000000) ≤ Real.sin (10397/2048) ∧ Real.sin (10397/2048) ≤ (-9343836663/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((1696651053/5000000000) ≤ Real.cos (1295/256) ∧ Real.cos (1295/256) ≤ (3393302107/10000000000)) ∧ ((-9406673207/10000000000) ≤ Real.sin (1295/256) ∧ Real.sin (1295/256) ≤ (-4703336603/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-1761207737/2000000000) ≤ Real.cos (7445/2048) ∧ Real.cos (7445/2048) ≤ (-2201509671/2500000000)) ∧ ((-2369265851/5000000000) ≤ Real.sin (7445/2048) ∧ Real.sin (7445/2048) ≤ (-4738531701/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((2455067633/10000000000) ≤ Real.cos (2709/2048) ∧ Real.cos (2709/2048) ≤ (1227533817/5000000000)) ∧ ((4846974389/5000000000) ≤ Real.sin (2709/2048) ∧ Real.sin (2709/2048) ≤ (9693948779/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-326956523/10000000000) ≤ Real.cos (599/128) ∧ Real.cos (599/128) ≤ (-163478261/5000000000)) ∧ ((-9994653543/10000000000) ≤ Real.sin (599/128) ∧ Real.sin (599/128) ≤ (-4997326771/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((2629792273/10000000000) ≤ Real.cos (167/128) ∧ Real.cos (167/128) ≤ (1314896137/5000000000)) ∧ ((2412003739/2500000000) ≤ Real.sin (167/128) ∧ Real.sin (167/128) ≤ (9648014957/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-466348459/625000000) ≤ Real.cos (3963/1024) ∧ Real.cos (3963/1024) ≤ (-7461575343/10000000000)) ∧ ((-66576943/100000000) ≤ Real.sin (3963/1024) ∧ Real.sin (3963/1024) ≤ (-6657694299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((9929711741/10000000000) ≤ Real.cos (12625/2048) ∧ Real.cos (12625/2048) ≤ (4964855871/5000000000)) ∧ ((-1183564417/10000000000) ≤ Real.sin (12625/2048) ∧ Real.sin (12625/2048) ≤ (-9246597/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-3013627/8000000) ≤ Real.cos (501/256) ∧ Real.cos (501/256) ≤ (-3767033749/10000000000)) ∧ ((9263339393/10000000000) ≤ Real.sin (501/256) ∧ Real.sin (501/256) ≤ (4631669697/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-3790315867/5000000000) ≤ Real.cos (7889/2048) ∧ Real.cos (7889/2048) ≤ (-7580631733/10000000000)) ∧ ((-1630452823/2500000000) ≤ Real.sin (7889/2048) ∧ Real.sin (7889/2048) ≤ (-6521811291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((1931340753/2500000000) ≤ Real.cos (11459/2048) ∧ Real.cos (11459/2048) ≤ (7725363013/10000000000)) ∧ ((-1587426501/2500000000) ≤ Real.sin (11459/2048) ∧ Real.sin (11459/2048) ≤ (-6349706003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 12 16 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 11 16 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 12 16 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 11 16 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 12 16 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 11 16 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 12 16 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 11 16 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 12 16 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 11 16 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 12 16 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 11 16 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 12 16 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 11 16 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-8364247159/10000000000) ≤ Real.cos (2623/1024) ∧ Real.cos (2623/1024) ≤ (-4182123579/5000000000)) ∧ ((5480818321/10000000000) ≤ Real.sin (2623/1024) ∧ Real.sin (2623/1024) ≤ (2740409161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((4036846813/10000000000) ≤ Real.cos (5251/1024) ∧ Real.cos (5251/1024) ≤ (2018423407/5000000000)) ∧ ((-9148981791/10000000000) ≤ Real.sin (5251/1024) ∧ Real.sin (5251/1024) ≤ (-914898179/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((999150619/2500000000) ≤ Real.cos (10493/2048) ∧ Real.cos (10493/2048) ≤ (3996602477/10000000000)) ∧ ((-4583316721/5000000000) ≤ Real.sin (10493/2048) ∧ Real.sin (10493/2048) ≤ (-9166633441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-2106293647/2500000000) ≤ Real.cos (7599/2048) ∧ Real.cos (7599/2048) ≤ (-8425174587/10000000000)) ∧ ((-5386690373/10000000000) ≤ Real.sin (7599/2048) ∧ Real.sin (7599/2048) ≤ (-1346672593/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((65521921/400000000) ≤ Real.cos (45/32) ∧ Real.cos (45/32) ≤ (819024013/5000000000)) ∧ ((9864927707/10000000000) ≤ Real.sin (45/32) ∧ Real.sin (45/32) ≤ (2466231927/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((290430593/5000000000) ≤ Real.cos (4885/1024) ∧ Real.cos (4885/1024) ≤ (580861187/10000000000)) ∧ ((-9983115761/10000000000) ≤ Real.sin (4885/1024) ∧ Real.sin (4885/1024) ≤ (-124788947/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((1681383801/10000000000) ≤ Real.cos (2871/2048) ∧ Real.cos (2871/2048) ≤ (840691901/5000000000)) ∧ ((9857634021/10000000000) ≤ Real.sin (2871/2048) ∧ Real.sin (2871/2048) ≤ (4928817011/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-3370452587/5000000000) ≤ Real.cos (1017/256) ∧ Real.cos (1017/256) ≤ (-6740905173/10000000000)) ∧ ((-7386487491/10000000000) ≤ Real.sin (1017/256) ∧ Real.sin (1017/256) ≤ (-738648749/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((2499842847/2500000000) ≤ Real.cos (12845/2048) ∧ Real.cos (12845/2048) ≤ (9999371389/10000000000)) ∧ ((-87597/7812500) ≤ Real.sin (12845/2048) ∧ Real.sin (12845/2048) ≤ (-112124159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-2388572551/5000000000) ≤ Real.cos (4237/2048) ∧ Real.cos (4237/2048) ≤ (-4777145101/10000000000)) ∧ ((4392575687/5000000000) ≤ Real.sin (4237/2048) ∧ Real.sin (4237/2048) ≤ (70281211/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-677330013/1000000000) ≤ Real.cos (8127/2048) ∧ Real.cos (8127/2048) ≤ (-6773300129/10000000000)) ∧ ((-919599143/1250000000) ≤ Real.sin (8127/2048) ∧ Real.sin (8127/2048) ≤ (-7356793143/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-8539043727/10000000000) ≤ Real.cos (5313/2048) ∧ Real.cos (5313/2048) ≤ (-4269521863/5000000000)) ∧ ((2602149699/5000000000) ≤ Real.sin (5313/2048) ∧ Real.sin (5313/2048) ≤ (5204299399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((4500400959/10000000000) ≤ Real.cos (10607/2048) ∧ Real.cos (10607/2048) ≤ (14063753/31250000)) ∧ ((-4465041747/5000000000) ≤ Real.sin (10607/2048) ∧ Real.sin (10607/2048) ≤ (-8930083493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((4578713189/10000000000) ≤ Real.cos (10625/2048) ∧ Real.cos (10625/2048) ≤ (457871319/1000000000)) ∧ ((-8890184787/10000000000) ≤ Real.sin (10625/2048) ∧ Real.sin (10625/2048) ≤ (-4445092393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-3998347087/5000000000) ≤ Real.cos (7753/2048) ∧ Real.cos (7753/2048) ≤ (-7996694173/10000000000)) ∧ ((-6004405241/10000000000) ≤ Real.sin (7753/2048) ∧ Real.sin (7753/2048) ≤ (-150110131/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((402374179/5000000000) ≤ Real.cos (763/512) ∧ Real.cos (763/512) ≤ (804748359/10000000000)) ∧ ((9967566407/10000000000) ≤ Real.sin (763/512) ∧ Real.sin (763/512) ≤ (1245945801/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((93044977/625000000) ≤ Real.cos (9957/2048) ∧ Real.cos (9957/2048) ≤ (1488719633/10000000000)) ∧ ((-9888564803/10000000000) ≤ Real.sin (9957/2048) ∧ Real.sin (9957/2048) ≤ (-4944282401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((717112839/10000000000) ≤ Real.cos (1535/1024) ∧ Real.cos (1535/1024) ≤ (17927821/250000000)) ∧ ((2493563579/2500000000) ≤ Real.sin (1535/1024) ∧ Real.sin (1535/1024) ≤ (9974254317/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-5949421457/10000000000) ≤ Real.cos (4173/1024) ∧ Real.cos (4173/1024) ≤ (-371838841/625000000)) ∧ ((-401884263/500000000) ≤ Real.sin (4173/1024) ∧ Real.sin (4173/1024) ≤ (-8037685259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((622110733/625000000) ≤ Real.cos (197/2048) ∧ Real.cos (197/2048) ≤ (9953771729/10000000000)) ∧ ((960431351/10000000000) ≤ Real.sin (197/2048) ∧ Real.sin (197/2048) ≤ (120053919/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-1432898081/2500000000) ≤ Real.cos (4467/2048) ∧ Real.cos (4467/2048) ≤ (-5731592323/10000000000)) ∧ ((8194440153/10000000000) ≤ Real.sin (4467/2048) ∧ Real.sin (4467/2048) ≤ (4097220077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-845147149/1000000000) ≤ Real.cos (5279/2048) ∧ Real.cos (5279/2048) ≤ (-8451471489/10000000000)) ∧ ((1336334297/2500000000) ≤ Real.sin (5279/2048) ∧ Real.sin (5279/2048) ≤ (5345337189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((1066954761/2500000000) ≤ Real.cos (5277/1024) ∧ Real.cos (5277/1024) ≤ (853563809/2000000000)) ∧ ((-4521772899/5000000000) ≤ Real.sin (5277/1024) ∧ Real.sin (5277/1024) ≤ (-9043545797/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((4289885273/10000000000) ≤ Real.cos (10559/2048) ∧ Real.cos (10559/2048) ≤ (2144942637/5000000000)) ∧ ((-9033099377/10000000000) ≤ Real.sin (10559/2048) ∧ Real.sin (10559/2048) ≤ (-564568711/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-8216741223/10000000000) ≤ Real.cos (1919/512) ∧ Real.cos (1919/512) ≤ (-4108370611/5000000000)) ∧ ((-5699575747/10000000000) ≤ Real.sin (1919/512) ∧ Real.sin (1919/512) ≤ (-2849787873/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((76404741/625000000) ≤ Real.cos (1483/1024) ∧ Real.cos (1483/1024) ≤ (1222475857/10000000000)) ∧ ((9924996361/10000000000) ≤ Real.sin (1483/1024) ∧ Real.sin (1483/1024) ≤ (4962498181/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((516720729/5000000000) ≤ Real.cos (9863/2048) ∧ Real.cos (9863/2048) ≤ (1033441459/10000000000)) ∧ ((-9946456593/10000000000) ≤ Real.sin (9863/2048) ∧ Real.sin (9863/2048) ≤ (-621653537/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((601544389/5000000000) ≤ Real.cos (1485/1024) ∧ Real.cos (1485/1024) ≤ (1203088779/10000000000)) ∧ ((4963682539/5000000000) ≤ Real.sin (1485/1024) ∧ Real.sin (1485/1024) ≤ (9927365079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-1270702359/2000000000) ≤ Real.cos (8241/2048) ∧ Real.cos (8241/2048) ≤ (-3176755897/5000000000)) ∧ ((-1930558337/2500000000) ≤ Real.sin (8241/2048) ∧ Real.sin (8241/2048) ≤ (-7722233347/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((9990970837/10000000000) ≤ Real.cos (12955/2048) ∧ Real.cos (12955/2048) ≤ (4995485419/5000000000)) ∧ ((8497099/200000000) ≤ Real.sin (12955/2048) ∧ Real.sin (12955/2048) ≤ (424854951/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-1315665837/2500000000) ≤ Real.cos (17/8) ∧ Real.cos (17/8) ≤ (-5262663347/10000000000)) ∧ ((4251598949/5000000000) ≤ Real.sin (17/8) ∧ Real.sin (17/8) ≤ (8503197899/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-6338417199/10000000000) ≤ Real.cos (8245/2048) ∧ Real.cos (8245/2048) ≤ (-3169208599/5000000000)) ∧ ((-3867313907/5000000000) ≤ Real.sin (8245/2048) ∧ Real.sin (8245/2048) ≤ (-7734627813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 12 (by norm_num) (3/4) 12 16 (2602157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((12:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3039367/16777216) :=
  rpow_hi 12 (by norm_num) (11/16) 11 16 (3039367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-7151784967/10000000000) ≤ Real.cos (4849/2048) ∧ Real.cos (4849/2048) ≤ (-3575892483/5000000000)) ∧ ((3494709279/5000000000) ≤ Real.sin (4849/2048) ∧ Real.sin (4849/2048) ≤ (6989418559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 13 16 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 12 16 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((1077141353/10000000000) ≤ Real.cos (617/128) ∧ Real.cos (617/128) ≤ (538570677/5000000000)) ∧ ((-397672763/400000000) ≤ Real.sin (617/128) ∧ Real.sin (617/128) ≤ (-4970909537/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 13 16 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 12 16 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((224724089/10000000000) ≤ Real.cos (9697/2048) ∧ Real.cos (9697/2048) ≤ (22472409/1000000000)) ∧ ((-2499368659/2500000000) ≤ Real.sin (9697/2048) ∧ Real.sin (9697/2048) ≤ (-1999494927/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 13 16 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 12 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-2482564241/2500000000) ≤ Real.cos (1669/512) ∧ Real.cos (1669/512) ≤ (-9930256963/10000000000)) ∧ ((-294745297/2500000000) ≤ Real.sin (1669/512) ∧ Real.sin (1669/512) ≤ (-1178981187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 13 16 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 12 16 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((6182383823/10000000000) ≤ Real.cos (463/512) ∧ Real.cos (463/512) ≤ (386398989/625000000)) ∧ ((982488313/1250000000) ≤ Real.sin (463/512) ∧ Real.sin (463/512) ≤ (1571981301/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 13 16 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 12 16 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-4678027077/10000000000) ≤ Real.cos (4327/1024) ∧ Real.cos (4327/1024) ≤ (-1169506769/2500000000)) ∧ ((-8838329179/10000000000) ≤ Real.sin (4327/1024) ∧ Real.sin (4327/1024) ≤ (-4419164589/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 13 16 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 12 16 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((6827065833/10000000000) ≤ Real.cos (839/1024) ∧ Real.cos (839/1024) ≤ (3413532917/5000000000)) ∧ ((730692631/1000000000) ≤ Real.sin (839/1024) ∧ Real.sin (839/1024) ≤ (7306926311/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 13 16 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 12 16 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-2442258997/2500000000) ≤ Real.cos (6875/2048) ∧ Real.cos (6875/2048) ≤ (-9769035987/10000000000)) ∧ ((-267100633/1250000000) ≤ Real.sin (6875/2048) ∧ Real.sin (6875/2048) ≤ (-2136805063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (13/16) 13 16 (2814475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 12 16 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((792296731/1000000000) ≤ Real.cos (2881/512) ∧ Real.cos (2881/512) ≤ (7922967311/10000000000)) ∧ ((-3050679801/5000000000) ≤ Real.sin (2881/512) ∧ Real.sin (2881/512) ≤ (-6101359601/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (13/16) 13 16 (2583565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 12 16 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((1724687107/10000000000) ≤ Real.cos (1431/1024) ∧ Real.cos (1431/1024) ≤ (431171777/2500000000)) ∧ ((9850149967/10000000000) ≤ Real.sin (1431/1024) ∧ Real.sin (1431/1024) ≤ (615634373/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (13/16) 13 16 (1195523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((11:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (2777639/16777216) :=
  rpow_hi 11 (by norm_num) (3/4) 12 16 (2777639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-9915125609/10000000000) ≤ Real.cos (6701/2048) ∧ Real.cos (6701/2048) ≤ (-1239390701/1250000000)) ∧ ((-260021859/2000000000) ≤ Real.sin (6701/2048) ∧ Real.sin (6701/2048) ≤ (-650054647/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (2227843/16777216) ≤ (((12:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (13/16) 13 16 (2227843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((12:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1301081/8388608) :=
  rpow_hi 12 (by norm_num) (3/4) 12 16 (1301081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (255639/11776) ≤ t) (h4 : t ≤ (1024755/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (255639/11776) ≤ t ∧ t ≤ (1024755/47104) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (88597726045462889973/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (71030603901561744567/4710400000000000000) := imul_nn (88597726045462889973/5888000000000000000) (71030603901561744567/4710400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2601303/1048576) (2635433/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2557/1024) (17065/1048576) (by norm_num) hx2
  have hc2r : (-8091648059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493439387/625000000) := cos_encl2 _ (2557/1024) (isub (-8091648059/10000000000) (-493439387/625000000) (imul_py (-1998467109/2500000000) (-1598561963/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-97779623/10000000000) (97779623/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5877275243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6138262559/10000000000) := sin_encl2 _ (2557/1024) (iadd (5877275243/10000000000) (6138262559/10000000000) (imul_nn (6007371073/10000000000) (6008166729/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-13009583/1000000000) (13009583/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8091648059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-493439387/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5877275243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6138262559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-32792411/62500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4902251341/10000000000) := imul_px (-32792411/62500000) (-4902251341/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1824684627/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3980171697/10000000000) := imul_nn (1824684627/5000000000) (3980171697/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (29707589/62500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5097748659/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1824684627/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3980171697/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (140424073431294358371/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (225161687175000014049/9420800000000000000) := imul_nn (140424073431294358371/5888000000000000000) (225161687175000014049/9420800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5242501/1048576) (5296507/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2573/512) (27003/1048576) (by norm_num) hx3
  have hc3r : (2833128571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831041731/2500000000) := cos_encl2 _ (2573/512) (isub (2833128571/10000000000) (831041731/2500000000) (imul_nn (1539068623/5000000000) (3079158249/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-9800347/400000000) (9800347/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9593430727/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4715843301/5000000000) := sin_encl2 _ (2573/512) (iadd (-9593430727/10000000000) (-4715843301/5000000000) (imul_py (-1902827207/2000000000) (-4755490647/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-19823673/2500000000) (19823673/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2833128571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (831041731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9593430727/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4715843301/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1331206093/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (418236713/2500000000) := imul_nn (1331206093/10000000000) (418236713/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-4828066729/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1107919951/2500000000) := imul_px (-4828066729/10000000000) (-1107919951/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (6084420333/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6770695511/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-47147899/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-451508107/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (177195452091044652081/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (14206120780303249089/471040000000000000) := imul_nn (177195452091044652081/5888000000000000000) (14206120780303249089/471040000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2601303/524288) (2635433/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2557/512) (17065/524288) (by norm_num) hx4
  have hc4r : (2466258723/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3093041489/10000000000) := cos_encl2 _ (2557/512) (isub (2466258723/10000000000) (3093041489/10000000000) (imul_nn (1389456849/5000000000) (1390193257/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-12506199/400000000) (12506199/400000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-303006169/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-594382003/625000000) := sin_encl2 _ (2557/512) (iadd (-303006169/312500000) (-594382003/625000000) (imul_py (-9605698873/10000000000) (-9600610583/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-18099707/2000000000) (18099707/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2466258723/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3093041489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-303006169/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-594382003/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (475436213/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1300464231/10000000000) := imul_nn (475436213/5000000000) (1300464231/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2038375163/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-916662071/2500000000) := imul_px (-2038375163/5000000000) (-916662071/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (7035292759/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4035579871/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5255447801/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4118156391/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (411435098496502378713/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (32985590959146363549/942080000000000000) := imul_nn (411435098496502378713/11776000000000000000) (32985590959146363549/942080000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1846783/524288) (1886209/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7291/2048) (19713/524288) (by norm_num) hx5
  have hc5r : (-580620203/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1795577187/2000000000) := cos_encl2 _ (7291/2048) (isub (-580620203/625000000) (-1795577187/2000000000) (imul_py (-4568566973/5000000000) (-9130675237/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-76394651/5000000000) (76394651/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4407144657/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-464645969/1250000000) := sin_encl2 _ (7291/2048) (iadd (-4407144657/10000000000) (-464645969/1250000000) (imul_py (-507949051/1250000000) (-4060720001/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-343552249/10000000000) (343552249/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-580620203/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1795577187/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4407144657/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-464645969/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-339747339/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2969149379/10000000000) := imul_px (-339747339/1000000000) (-2969149379/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-161176323/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-9604177/78125000) := imul_px (-161176323/1000000000) (-9604177/78125000) hp5 hs5 (by norm_num)
  have hS5 : (3637819369/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5102010363/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6867211031/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5347491047/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (458043598953751985319/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (73444578995588301339/1884160000000000000) := imul_nn (458043598953751985319/11776000000000000000) (73444578995588301339/1884160000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (627703/524288) (671753/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1269/1024) (22025/524288) (by norm_num) hx6
  have hc6r : (1427446449/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (228262363/625000000) := cos_encl2 _ (1269/1024) (isub (1427446449/5000000000) (228262363/625000000) (imul_nn (1626054633/5000000000) (10171817/31250000) pt12.1 hd6.1 (by norm_num)) (imul_px (-24826023/625000000) (24826023/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9310343723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (479608323/500000000) := sin_encl2 _ (1269/1024) (iadd (9310343723/10000000000) (479608323/500000000) (imul_nn (944708339/1000000000) (9455426793/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-136739667/10000000000) (136739667/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1427446449/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (228262363/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9310343723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (479608323/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (8329341/100000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1191818033/10000000000) := imul_nn (8329341/100000000) (1191818033/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2716355063/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3130202021/10000000000) := imul_nn (2716355063/10000000000) (3130202021/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4470753469/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1573457099/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-129714249/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1108644513/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (497450524594112393181/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (99704057739804516501/2355200000000000000) := imul_nn (497450524594112393181/11776000000000000000) (99704057739804516501/2355200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4763947/1048576) (4859605/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4699/1024) (47829/1048576) (by norm_num) hx7
  have hc7r : (-842368399/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12158437/156250000) := cos_encl2 _ (4699/1024) (isub (-842368399/5000000000) (-12158437/156250000) (imul_py (-1232079241/10000000000) (-49231901/400000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-452657557/10000000000) (452657557/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-998000797/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971457199/2000000000) := sin_encl2 _ (4699/1024) (iadd (-998000797/1000000000) (-1971457199/2000000000) (imul_py (-9923808783/10000000000) (-4956742591/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-56199187/10000000000) (56199187/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-842368399/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-12158437/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-998000797/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1971457199/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-249641049/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-40839703/2000000000) := imul_px (-249641049/5000000000) (-40839703/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (-591527331/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2586736639/10000000000) := imul_px (-591527331/2000000000) (-2586736639/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3971471371/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6089629881/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7108492623/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-960805133/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (531586356273252572739/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (426183623409006679377/9420800000000000000) := imul_nn (531586356273252572739/11776000000000000000) (426183623409006679377/9420800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1215033/1048576) (1317319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2473/2048) (51143/1048576) (by norm_num) hx8
  have hc8r : (3093257581/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004648727/5000000000) := cos_encl2 _ (2473/2048) (isub (3093257581/10000000000) (2004648727/5000000000) (imul_nn (887291061/2500000000) (3553390791/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-455906663/10000000000) (455906663/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1145368039/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2380171739/2500000000) := sin_encl2 _ (2473/2048) (iadd (1145368039/1250000000) (2380171739/2500000000) (imul_nn (4668128281/5000000000) (4673687353/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-693249/40000000) (693249/40000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3093257581/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2004648727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1145368039/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2380171739/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (740527983/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1093042961/10000000000) := imul_nn (740527983/10000000000) (1093042961/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2193615143/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2595596853/10000000000) := imul_nn (2193615143/10000000000) (2595596853/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2355999677/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3591336421/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-122871937/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-552107203/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (140424073431353666619/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (450323374349818236561/9420800000000000000) := imul_nn (140424073431353666619/2944000000000000000) (450323374349818236561/9420800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3896605/1048576) (4004579/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1929/512) (53987/1048576) (by norm_num) hx9
  have hc9r : (-2101378971/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7791465801/10000000000) := cos_encl2 _ (1929/512) (isub (-2101378971/2500000000) (-7791465801/10000000000) (imul_py (-2025965323/2500000000) (-8093120393/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-4713353/156250000) (4713353/156250000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-784524653/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169811271/312500000) := sin_encl2 _ (1929/512) (iadd (-784524653/1250000000) (-169811271/312500000) (imul_py (-5858961697/10000000000) (-5851196199/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-417235527/10000000000) (417235527/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2101378971/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7791465801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-784524653/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-169811271/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-266117301/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-172019297/1000000000) := imul_px (-266117301/1250000000) (-172019297/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1589627277/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-59985253/500000000) := imul_px (-1589627277/10000000000) (-59985253/500000000) hp9 hs9 (by norm_num)
  have hS9 : (1291530473/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5334453/9765625) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6504504757/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-213008367/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (58863055058766564729/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (10259067769443598653/204800000000000000) := imul_nn (58863055058766564729/1177600000000000000) (10259067769443598653/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6294925/1048576) (6407795/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12405/2048) (56435/1048576) (by norm_num) hx10
  have hc10r : (120135407/125000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1233276263/1250000000) := cos_encl2 _ (12405/2048) (isub (120135407/125000000) (1233276263/1250000000) (imul_nn (9731463929/10000000000) (1949115747/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-120631369/10000000000) (120631369/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1382936551/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-214200111/1250000000) := sin_encl2 _ (12405/2048) (iadd (-1382936551/5000000000) (-214200111/1250000000) (imul_py (-2241360109/10000000000) (-2238113881/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-524512993/10000000000) (524512993/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (120135407/125000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1233276263/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1382936551/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-214200111/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (394721441/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (584912091/2500000000) := imul_nn (394721441/2000000000) (584912091/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-655892223/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-87972999/2500000000) := imul_px (-655892223/10000000000) (-87972999/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (4556668151/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1950532059/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-358019849/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-940006467/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (306497774821331615163/5888000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (491451034055481751113/9420800000000000000) := imul_nn (306497774821331615163/5888000000000000000) (491451034055481751113/9420800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1876071/1048576) (1993625/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3779/2048) (58777/1048576) (by norm_num) hx11
  have hc11r : (-3249439921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-86641917/400000000) := cos_encl2 _ (3779/2048) (isub (-3249439921/10000000000) (-86641917/400000000) (imul_py (-677468143/2500000000) (-1352807637/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-539567349/10000000000) (539567349/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1182350919/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9777728859/10000000000) := sin_encl2 _ (3779/2048) (iadd (1182350919/1250000000) (9777728859/10000000000) (imul_nn (4805353431/5000000000) (9625829349/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-15189951/1000000000) (15189951/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3249439921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-86641917/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1182350919/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9777728859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-363001461/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-83318271/2000000000) := imul_px (-363001461/5000000000) (-83318271/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1819192147/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (273072433/1250000000) := imul_nn (1819192147/10000000000) (273072433/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (3830665229/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7385536881/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5341204833/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-393861601/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (635239051044914998257/11776000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (509284102780883409243/9420800000000000000) := imul_nn (635239051044914998257/11776000000000000000) (509284102780883409243/9420800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (30127/8192) (31081/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (7651/2048) (477/8192) (by norm_num) hx12
  have hc12r : (-2152927389/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3972824371/5000000000) := cos_encl2 _ (7651/2048) (isub (-2152927389/2500000000) (-3972824371/5000000000) (imul_py (-8285702207/10000000000) (-8271656091/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-326007349/10000000000) (326007349/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-6081307623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106904221/10000000000) := sin_encl2 _ (7651/2048) (iadd (-6081307623/10000000000) (-5106904221/10000000000) (imul_py (-2799425787/5000000000) (-558936027/1000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-482456049/10000000000) (482456049/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2152927389/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3972824371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-6081307623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-5106904221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-227777799/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1439434459/10000000000) := imul_px (-227777799/1250000000) (-1439434459/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-643396927/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-23129181/250000000) := imul_px (-643396927/5000000000) (-23129181/250000000) hp12 hs12 (by norm_num)
  have hS12 : (2008442837/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2973051211/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-6627998687/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-625153411/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (655701088791870067761/11776000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (52568893576128249093/942080000000000000) := imul_nn (655701088791870067761/11776000000000000000) (52568893576128249093/942080000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5678721/1048576) (5804415/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5607/1024) (62847/1048576) (by norm_num) hx13
  have hc13r : (6466824053/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3672732113/5000000000) := cos_encl2 _ (5607/1024) (isub (6466824053/10000000000) (3672732113/5000000000) (imul_nn (862492047/1250000000) (6912351903/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-433112323/10000000000) (433112323/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7640594331/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6799023413/10000000000) := sin_encl2 _ (5607/1024) (iadd (-7640594331/10000000000) (-6799023413/10000000000) (imul_py (-7226298581/10000000000) (-7213319163/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-1657183/40000000) (1657183/40000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (6466824053/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3672732113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7640594331/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6799023413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1108803403/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (369611059/2500000000) := imul_nn (1108803403/10000000000) (369611059/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1537845983/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-291440599/2500000000) := imul_px (-1537845983/10000000000) (-291440599/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (19482789/62500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3712273329/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-816584467/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-91659401/250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (8433074708565939381/147200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (67609679845269996069/1177600000000000000) := imul_nn (8433074708565939381/147200000000000000) (67609679845269996069/1177600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (48563/65536) (56653/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (411/512) (4045/65536) (by norm_num) hx14
  have hc14r : (6490253191/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (7391365151/10000000000) := cos_encl2 _ (411/512) (isub (6490253191/10000000000) (7391365151/10000000000) (imul_nn (277367699/400000000) (6947425867/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-110984821/2500000000) (110984821/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (6750076631/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1524278457/2000000000) := sin_encl2 _ (411/512) (iadd (6750076631/10000000000) (1524278457/2000000000) (imul_nn (3589442137/5000000000) (3596292321/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-428807643/10000000000) (428807643/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6490253191/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7391365151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (6750076631/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1524278457/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (8262057/78125000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (284069719/2000000000) := imul_nn (8262057/78125000) (284069719/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (219975957/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1464551351/10000000000) := imul_nn (219975957/2000000000) (1464551351/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (130462173/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (8844895253/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1413192977/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-2201824689/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (692283245359327817169/11776000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2168037487368290109/36800000000000000) := imul_nn (692283245359327817169/11776000000000000000) (2168037487368290109/36800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (2347725/1048576) (2480435/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (4715/2048) (66355/1048576) (by norm_num) hx15
  have hc15r : (-7150434587/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239035337/2000000000) := cos_encl2 _ (4715/2048) (isub (-7150434587/10000000000) (-1239035337/2000000000) (imul_py (-6679492631/10000000000) (-6666118641/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-117735489/2500000000) (117735489/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (7004481917/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (7864753511/10000000000) := sin_encl2 _ (4715/2048) (iadd (7004481917/10000000000) (7864753511/10000000000) (imul_nn (7427167287/10000000000) (7442068141/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-42268537/1000000000) (42268537/1000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-7150434587/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239035337/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (7004481917/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (7864753511/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-1316060243/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-481349467/5000000000) := imul_px (-1316060243/10000000000) (-481349467/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (1088460849/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (289506583/2000000000) := imul_nn (1088460849/10000000000) (289506583/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (2858729293/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (7882196319/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1494376009/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-377145887/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1246973/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (354390904182207665019/5888000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (142061207802987196719/2355200000000000000) := imul_nn (354390904182207665019/5888000000000000000) (142061207802987196719/2355200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3816531/1048576) (3952557/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (7587/2048) (68013/1048576) (by norm_num) hx16
  have hc16r : (-4401388649/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-63223583/78125000) := cos_encl2 _ (7587/2048) (isub (-4401388649/5000000000) (-63223583/78125000) (imul_py (-8456592419/10000000000) (-8438803503/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-346184879/10000000000) (346184879/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-5885745553/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238874557/500000000) := sin_encl2 _ (7587/2048) (iadd (-5885745553/10000000000) (-238874557/500000000) (imul_py (-533723193/1000000000) (-5326004763/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-548513623/10000000000) (548513623/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-4401388649/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-63223583/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-5885745553/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-238874557/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-311225407/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-4699117/39062500) := imul_px (-311225407/2000000000) (-4699117/39062500) hp16 hc16 (by norm_num)
  have hi16 : (-52023171/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-355088857/5000000000) := imul_px (-52023171/500000000) (-355088857/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (651301129/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (6679222367/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-219311483/312500000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-91529343/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-626177097/2500000000) (-81412641/2000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-76338498221/5000000000) (-31791399069/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-311225407/125000000) (-18796468/9765625) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-18007973739/1000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-25723022753/5000000000) := iadd (-18007973739/1000000000) (-25723022753/5000000000) (iadd (-15518170483/1000000000) (-16099231137/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (226220067/80000000) (145307543239/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (91529343/2000000000) (657934449/2500000000) hM hI16 (by norm_num)
  have f3 := icmul (-52023171/31250000) (-355088857/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (37008614003/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (40374327811/2500000000) := isub (37008614003/10000000000) (40374327811/2500000000) (isub (25645770579/10000000000) (36212474131/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4699117/125000000) (583547639/10000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-11317723463/5000000000) (-15416875053/10000000000) hT hi16 (by norm_num)
  have hY := iadd (-11129758783/5000000000) (-7416663707/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-8463447689/2500000000) (-26114729799/10000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (44386107/2000000000) (390173783/10000000000) hM hi16 (by norm_num)
  have hYI := isub (-34243964539/10000000000) (-13168330167/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4735447468069/10000000000) (-942906386853/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1356779679/250000000) (81581845491/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (567145911279/10000000000) (736895782789/10000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-8488292597/10000000000) (-3854218763/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (279328809341/5000000000) (366520782013/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6347585767/5000000000) (-6528682449/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (66963110233/2000000000) (246352993393/5000000000) hw hi16 (by norm_num)
  have hZI := isub (-6317514479/125000000) (-170672116807/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-84876699293/5000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-3649836191/1000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4754464647/1000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (44210364741/2500000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3649836191/1000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (3649836191/1000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (4754464647/1000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (5/8) (11/16) (1024755/47104) (2965823/16777216) (3649836191/1000000000) (4754464647/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (1024755/47104) ≤ t) (h4 : t ≤ (513477/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1024755/47104) ≤ t ∧ t ≤ (513477/23552) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (71030603901375239157/4710400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (177957567416417679909/11776000000000000000) := imul_nn (71030603901375239157/4710400000000000000) (177957567416417679909/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2635151/1048576) (2669169/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1295/512) (17009/1048576) (by norm_num) hx2
  have hc2r : (-8276536911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4044500063/5000000000) := cos_encl2 _ (1295/512) (isub (-8276536911/10000000000) (-4044500063/5000000000) (imul_py (-4091653411/5000000000) (-1636446043/2000000000) pt45.1 hd2.1 (by norm_num)) (imul_px (-93230089/10000000000) (93230089/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1122795769/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5880218593/10000000000) := sin_encl2 _ (1295/512) (iadd (1122795769/2000000000) (5880218593/10000000000) (imul_nn (2873360323/5000000000) (718434599/1250000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-132741801/10000000000) (132741801/10000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8276536911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4044500063/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1122795769/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5880218593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2683335687/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5022692853/10000000000) := imul_px (-2683335687/5000000000) (-5022692853/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3485880947/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (76257017/200000000) := imul_nn (3485880947/10000000000) (76257017/200000000) hp2 hs2 (by norm_num)
  have hS2 : (2316664313/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4977307147/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3485880947/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (76257017/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (112580843587313399139/4710400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (564112142148891599523/23552000000000000000) := imul_nn (112580843587313399139/4710400000000000000) (564112142148891599523/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (662035/131072) (668781/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (10397/2048) (3373/131072) (by norm_num) hx3
  have hc3r : (3321050403/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3803137683/10000000000) := cos_encl2 _ (10397/2048) (isub (3321050403/10000000000) (3803137683/10000000000) (imul_nn (222594013/625000000) (1781341939/5000000000) pt46.1 hd3.1 (by norm_num)) (imul_nx (-48090761/2000000000) (48090761/2000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1887103717/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9249060829/10000000000) := sin_encl2 _ (10397/2048) (iadd (-1887103717/2000000000) (-9249060829/10000000000) (imul_py (-1167979583/1250000000) (-37362971/40000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-91681921/10000000000) (91681921/10000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3321050403/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3803137683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1887103717/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9249060829/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (97529163/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1913997509/10000000000) := imul_nn (97529163/625000000) (1913997509/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-23742973/50000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-543233647/1250000000) := imul_px (-23742973/50000000) (-543233647/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (3096897617/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (430706541/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1262713653/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-266509163/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (142061207802845780529/4710400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35591513483260737603/1177600000000000000) := imul_nn (142061207802845780529/4710400000000000000) (35591513483260737603/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2635151/524288) (2669169/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1295/256) (17009/524288) (by norm_num) hx4
  have hc4r : (3086344231/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1849237137/5000000000) := cos_encl2 _ (1295/256) (isub (3086344231/10000000000) (1849237137/5000000000) (imul_nn (1695758199/5000000000) (3393302107/10000000000) pt47.1 hd4.1 (by norm_num)) (imul_nx (-305172167/10000000000) (305172167/10000000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-951675903/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9291637171/10000000000) := sin_encl2 _ (1295/256) (iadd (-951675903/1000000000) (-9291637171/10000000000) (imul_py (-9406673207/10000000000) (-4700861497/5000000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-110085823/10000000000) (110085823/10000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3086344231/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1849237137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-951675903/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9291637171/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (297486999/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (777508727/5000000000) := imul_nn (297486999/2500000000) (777508727/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2000652877/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3582414731/10000000000) := imul_px (-2000652877/5000000000) (-3582414731/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (738374323/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (844632211/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5264019407/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4115433057/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (329855909591090009817/9420800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (82640935096338136023/2355200000000000000) := imul_nn (329855909591090009817/9420800000000000000) (82640935096338136023/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1886203/524288) (1925637/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7445/2048) (19717/524288) (by norm_num) hx5
  have hc5r : (-4492120781/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2155402153/2500000000) := cos_encl2 _ (7445/2048) (isub (-4492120781/5000000000) (-2155402153/2500000000) (imul_py (-1761207737/2000000000) (-8799811489/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-178202877/10000000000) (178202877/10000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5069702099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404010449/10000000000) := sin_encl2 _ (7445/2048) (iadd (-5069702099/10000000000) (-4404010449/10000000000) (imul_py (-2369265851/5000000000) (-2367590423/5000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-331170397/10000000000) (331170397/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4492120781/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2155402153/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5069702099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404010449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3285680713/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2851322019/10000000000) := imul_px (-3285680713/10000000000) (-2851322019/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-74162843/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-91030373/625000000) := imul_px (-74162843/400000000) (-91030373/625000000) hp5 hs5 (by norm_num)
  have hS5 : (4098062517/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5595000091/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3559045241/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-222876761/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (367222894977567676071/9420800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (184005455396254198353/4710400000000000000) := imul_nn (367222894977567676071/9420800000000000000) (184005455396254198353/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (335779/262144) (357725/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (2709/2048) (10973/262144) (by norm_num) hx6
  have hc6r : (1023570489/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2860843467/10000000000) := cos_encl2 _ (2709/2048) (isub (1023570489/5000000000) (2860843467/10000000000) (imul_nn (2452916811/10000000000) (1227533817/5000000000) pt49.1 hd6.1 (by norm_num)) (imul_px (-405775833/10000000000) (405775833/10000000000) pt49.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1916538057/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9796714653/10000000000) := sin_encl2 _ (2709/2048) (iadd (1916538057/2000000000) (9796714653/10000000000) (imul_nn (9685456159/10000000000) (9693948779/10000000000) pt49.2 hd6.1 (by norm_num)) (imul_px (-51382937/5000000000) (51382937/5000000000) pt49.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1023570489/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2860843467/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1916538057/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9796714653/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (298633537/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (116697021/1250000000) := imul_nn (298633537/5000000000) (116697021/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (1397906997/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1598476013/5000000000) := imul_nn (1397906997/5000000000) (1598476013/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4695329591/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6528576259/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-540284561/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2374966999/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (398816230958844030429/9420800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (249795026401733115327/5888000000000000000) := imul_nn (398816230958844030429/9420800000000000000) (249795026401733115327/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4859155/1048576) (4954861/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (599/128) (47853/1048576) (by norm_num) hx7
  have hc7r : (-391537151/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (129501727/10000000000) := cos_encl2 _ (599/128) (isub (-391537151/5000000000) (129501727/10000000000) (imul_py (-326956523/10000000000) (-81654013/2500000000) pt50.1 hd7.1 (by norm_num)) (imul_nx (-456117779/10000000000) (456117779/10000000000) pt50.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-10009574589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249233119/250000000) := sin_encl2 _ (599/128) (iadd (-10009574589/10000000000) (-249233119/250000000) (imul_py (-9994653543/10000000000) (-4992122903/5000000000) pt50.2 hd7.1 (by norm_num)) (imul_nx (-7460523/5000000000) (7460523/5000000000) pt50.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-391537151/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (129501727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-10009574589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-249233119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-232068879/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (38378633/10000000000) := imul_px (-232068879/10000000000) (38378633/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-370799863/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2616137711/10000000000) := imul_px (-370799863/1250000000) (-2616137711/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (557907589/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1641738723/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-113885553/156250000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-499110471/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (426183623408632438851/9420800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1067745404497594657779/23552000000000000000) := imul_nn (426183623408632438851/9420800000000000000) (1067745404497594657779/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1317017/1048576) (1419111/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (167/128) (51047/1048576) (by norm_num) hx8
  have hc8r : (1078494653/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (193717437/625000000) := cos_encl2 _ (167/128) (isub (1078494653/5000000000) (193717437/625000000) (imul_nn (328334503/1250000000) (1314896137/5000000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-234843359/5000000000) (234843359/5000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9508558153/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1955207813/2000000000) := sin_encl2 _ (167/128) (iadd (9508558153/10000000000) (1955207813/2000000000) (imul_nn (9636582261/10000000000) (9648014957/10000000000) pt51.2 hd8.1 (by norm_num)) (imul_px (-32006027/2500000000) (32006027/2500000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1078494653/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (193717437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9508558153/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1955207813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (516384717/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (105625229/1250000000) := imul_nn (516384717/10000000000) (105625229/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (2276355333/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2665212747/10000000000) := imul_nn (2276355333/10000000000) (2665212747/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4979645429/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1852989181/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5012320059/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2325891963/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (112580843587360947771/2355200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1128224284297327744947/23552000000000000000) := imul_nn (112580843587360947771/2355200000000000000) (1128224284297327744947/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4004163/1048576) (4112061/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3963/1024) (53949/1048576) (by norm_num) hx9
  have hc9r : (-7804112223/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1777290693/2500000000) := cos_encl2 _ (3963/1024) (isub (-7804112223/10000000000) (-1777290693/2500000000) (imul_py (-466348459/625000000) (-7451699651/10000000000) pt52.1 hd9.1 (by norm_num)) (imul_nx (-342536879/10000000000) (342536879/10000000000) pt52.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3520795339/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3132493099/5000000000) := sin_encl2 _ (3963/1024) (iadd (-3520795339/5000000000) (-3132493099/5000000000) (imul_py (-66576943/100000000) (-415555161/625000000) pt52.2 hd9.1 (by norm_num)) (imul_nx (-191948189/5000000000) (191948189/5000000000) pt52.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-7804112223/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1777290693/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3520795339/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3132493099/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1976615651/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1569554707/10000000000) := imul_px (-1976615651/10000000000) (-1569554707/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1783485161/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-276635629/2000000000) := imul_px (-1783485161/10000000000) (-276635629/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1501514889/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5842402017/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-339790261/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-927267527/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (47191711739403088761/942080000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25702706212951343031/512000000000000000) := imul_nn (47191711739403088761/942080000000000000) (25702706212951343031/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6407629/1048576) (6520371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12625/2048) (56371/1048576) (by norm_num) hx10
  have hc10r : (9851734931/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4996669831/5000000000) := cos_encl2 _ (12625/2048) (isub (9851734931/10000000000) (4996669831/5000000000) (imul_nn (9915362851/10000000000) (4964855871/5000000000) pt53.1 hd10.1 (by norm_num)) (imul_nx (-795349/125000000) (795349/125000000) pt53.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3434763/20000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-162009257/2500000000) := sin_encl2 _ (12625/2048) (iadd (-3434763/20000000) (-162009257/2500000000) (imul_py (-1183564417/10000000000) (-1181854111/10000000000) pt53.2 hd10.1 (by norm_num)) (imul_px (-533817083/10000000000) (533817083/10000000000) pt53.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9851734931/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4996669831/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3434763/20000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-162009257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (505769269/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2369795549/10000000000) := imul_nn (505769269/2500000000) (2369795549/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-8145111/200000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-4158623/312500000) := imul_px (-8145111/200000000) (-4158623/312500000) hp10 hs10 (by norm_num)
  have hS10 : (2513053427/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4106098783/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-720306077/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-960536511/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (245725517027553447867/4710400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1231264070991147167451/23552000000000000000) := imul_nn (245725517027553447867/4710400000000000000) (1231264070991147167451/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1993341/1048576) (2110851/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (58755/1048576) (by norm_num) hx11
  have hc11r : (-1071521923/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1621033053/5000000000) := cos_encl2 _ (501/256) (isub (-1071521923/2500000000) (-1621033053/5000000000) (imul_py (-3013627/8000000) (-235070003/625000000) pt54.1 hd11.1 (by norm_num)) (imul_px (-259526971/5000000000) (259526971/5000000000) pt54.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4518859287/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9474418103/10000000000) := sin_encl2 _ (501/256) (iadd (4518859287/5000000000) (9474418103/10000000000) (imul_nn (9248797283/10000000000) (4631669697/5000000000) pt54.2 hd11.1 (by norm_num)) (imul_nx (-211078709/10000000000) (211078709/10000000000) pt54.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1071521923/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1621033053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4518859287/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9474418103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-239403733/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-311769813/5000000000) := imul_px (-239403733/2500000000) (-311769813/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (347641009/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (529203139/2500000000) := imul_nn (347641009/2000000000) (529203139/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2034245961/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (379432897/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-218594229/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-107833343/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (509284102780508348913/9420800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1275942411813651410961/23552000000000000000) := imul_nn (509284102780508348913/9420800000000000000) (1275942411813651410961/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (497291/131072) (512501/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (7889/2048) (7605/131072) (by norm_num) hx12
  have hc12r : (-1591807461/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-449341629/625000000) := cos_encl2 _ (7889/2048) (isub (-1591807461/2000000000) (-449341629/625000000) (imul_py (-3790315867/5000000000) (-1513574327/2000000000) pt55.1 hd12.1 (by norm_num)) (imul_nx (-378405571/10000000000) (378405571/10000000000) pt55.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-6961651261/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1517748371/2500000000) := sin_encl2 _ (7889/2048) (iadd (-6961651261/10000000000) (-1517748371/2500000000) (imul_py (-1630452823/2500000000) (-6510833453/10000000000) pt55.2 hd12.1 (by norm_num)) (imul_nx (-439839969/10000000000) (439839969/10000000000) pt55.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1591807461/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-449341629/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-6961651261/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1517748371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1684118107/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-81402771/625000000) := imul_px (-1684118107/10000000000) (-81402771/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-736536499/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-54991087/500000000) := imul_px (-736536499/5000000000) (-54991087/500000000) hp12 hs12 (by norm_num)
  have hS12 : (476874763/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1571553401/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-6937928723/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-706288807/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (525688935760907225649/9420800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (131704250122173616911/2355200000000000000) := imul_nn (525688935760907225649/9420800000000000000) (131704250122173616911/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (45345/8192) (46327/8192) hx13r (by norm_num)
  have hd13 := dtrig _ (11459/2048) (491/8192) (by norm_num) hx13
  have hc13r : (3665453731/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2026485579/2500000000) := cos_encl2 _ (11459/2048) (isub (3665453731/5000000000) (2026485579/2500000000) (imul_nn (1542297353/2000000000) (7725363013/10000000000) pt56.1 hd13.1 (by norm_num)) (imul_nx (-380579303/10000000000) (380579303/10000000000) pt56.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3406368703/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58752693/100000000) := sin_encl2 _ (11459/2048) (iadd (-3406368703/5000000000) (-58752693/100000000) (imul_py (-1587426501/2500000000) (-3169150351/5000000000) pt56.2 hd13.1 (by norm_num)) (imul_px (-231515701/5000000000) (231515701/5000000000) pt56.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (3665453731/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (2026485579/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3406368703/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-58752693/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1256959379/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1631508007/10000000000) := imul_nn (1256959379/10000000000) (1631508007/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1371220667/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-201475053/2000000000) := imul_px (-1371220667/10000000000) (-201475053/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (1820666597/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (7917721611/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-830914939/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-3832530493/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-593829121/2000000000) (-1137916623/10000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-181154768229/10000000000) (-83377309471/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (16340471927/10000000000) (21209604091/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-167783441907/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-63305622003/10000000000) := iadd (-167783441907/10000000000) (-63305622003/10000000000) (iadd (-92061956917/5000000000) (-42257613047/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7921778187/1000000000) (172620921351/10000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (1197665779/10000000000) (1557965511/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (-17825868671/10000000000) (-2619175689/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (89197729293/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (189249124243/10000000000) := isub (89197729293/10000000000) (189249124243/10000000000) (isub (2378182839/312500000) (42855813893/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-611815503/10000000000) (-78559961/2000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-7473784333/2500000000) (-10957804429/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-6101390567/2000000000) (-22308408663/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6836337723/2500000000) (35569880983/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (31480477/1000000000) (514207751/10000000000) hM hi13 (by norm_num)
  have hYI := isub (26831143141/10000000000) (35255076213/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-148618174677/312500000) (-1183705617017/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (54387896993/10000000000) (40878455121/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-775909574309/10000000000) (-595147950913/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-22421353/20000000) (-2739451107/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (-787120250809/10000000000) (-600626853127/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3418168861/5000000000) (13338705369/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (476974303849/10000000000) (652122600349/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-645286262627/10000000000) (-5795444981/125000000) g3 g4 (by norm_num)
  have hPR2 : (-16167488021/1000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-1297557943/250000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4214608799/625000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (86430764803/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1297557943/250000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (1297557943/250000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (4214608799/625000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (5/8) (11/16) (513477/23552) (1688401/8388608) (1297557943/250000000) (4214608799/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (255639/11776) ≤ t) (h4 : t ≤ (1024755/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (255639/11776) ≤ t ∧ t ≤ (1024755/47104) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (88597726045462889973/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (71030603901561744567/4710400000000000000) := imul_nn (88597726045462889973/5888000000000000000) (71030603901561744567/4710400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2601303/1048576) (2635433/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2557/1024) (17065/1048576) (by norm_num) hx2
  have hc2r : (-8091648059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493439387/625000000) := cos_encl2 _ (2557/1024) (isub (-8091648059/10000000000) (-493439387/625000000) (imul_py (-1998467109/2500000000) (-1598561963/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-97779623/10000000000) (97779623/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5877275243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6138262559/10000000000) := sin_encl2 _ (2557/1024) (iadd (5877275243/10000000000) (6138262559/10000000000) (imul_nn (6007371073/10000000000) (6008166729/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-13009583/1000000000) (13009583/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8091648059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-493439387/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5877275243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6138262559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5024339443/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4694411947/10000000000) := imul_px (-5024339443/10000000000) (-4694411947/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (698929591/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (238214101/625000000) := imul_nn (698929591/2000000000) (238214101/625000000) hp2 hs2 (by norm_num)
  have hS2 : (4975660557/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5305588053/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (698929591/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (238214101/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (140424073431294358371/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (225161687175000014049/9420800000000000000) := imul_nn (140424073431294358371/5888000000000000000) (225161687175000014049/9420800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5242501/1048576) (5296507/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2573/512) (27003/1048576) (by norm_num) hx3
  have hc3r : (2833128571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831041731/2500000000) := cos_encl2 _ (2573/512) (isub (2833128571/10000000000) (831041731/2500000000) (imul_nn (1539068623/5000000000) (3079158249/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-9800347/400000000) (9800347/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9593430727/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4715843301/5000000000) := sin_encl2 _ (2573/512) (iadd (-9593430727/10000000000) (-4715843301/5000000000) (imul_py (-1902827207/2000000000) (-4755490647/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-19823673/2500000000) (19823673/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2833128571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (831041731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9593430727/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4715843301/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1242868569/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (390482991/2500000000) := imul_nn (1242868569/10000000000) (390482991/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-4507681603/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2068798951/5000000000) := imul_px (-4507681603/10000000000) (-2068798951/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3109264563/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6867520017/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-63314603/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-163086143/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (177195452091044652081/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (14206120780303249089/471040000000000000) := imul_nn (177195452091044652081/5888000000000000000) (14206120780303249089/471040000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2601303/524288) (2635433/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2557/512) (17065/524288) (by norm_num) hx4
  have hc4r : (2466258723/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3093041489/10000000000) := cos_encl2 _ (2557/512) (isub (2466258723/10000000000) (3093041489/10000000000) (imul_nn (1389456849/5000000000) (1390193257/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-12506199/400000000) (12506199/400000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-303006169/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-594382003/625000000) := sin_encl2 _ (2557/512) (iadd (-303006169/312500000) (-594382003/625000000) (imul_py (-9605698873/10000000000) (-9600610583/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-18099707/2000000000) (18099707/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2466258723/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3093041489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-303006169/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-594382003/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (871953751/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (149066383/1250000000) := imul_nn (871953751/10000000000) (149066383/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-3738396867/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-840582721/2500000000) := imul_px (-3738396867/10000000000) (-840582721/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (7090482877/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8060051081/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-950286103/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-368850317/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (411435098496502378713/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (32985590959146363549/942080000000000000) := imul_nn (411435098496502378713/11776000000000000000) (32985590959146363549/942080000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1846783/524288) (1886209/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7291/2048) (19713/524288) (by norm_num) hx5
  have hc5r : (-580620203/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1795577187/2000000000) := cos_encl2 _ (7291/2048) (isub (-580620203/625000000) (-1795577187/2000000000) (imul_py (-4568566973/5000000000) (-9130675237/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-76394651/5000000000) (76394651/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4407144657/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-464645969/1250000000) := sin_encl2 _ (7291/2048) (iadd (-4407144657/10000000000) (-464645969/1250000000) (imul_py (-507949051/1250000000) (-4060720001/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-343552249/10000000000) (343552249/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-580620203/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1795577187/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4407144657/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-464645969/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-614469707/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1342506303/5000000000) := imul_px (-614469707/2000000000) (-1342506303/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-728761911/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1111691811/10000000000) := imul_px (-728761911/5000000000) (-1111691811/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2009067171/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (215001539/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6208954337/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4800194981/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (458043598953751985319/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (73444578995588301339/1884160000000000000) := imul_nn (458043598953751985319/11776000000000000000) (73444578995588301339/1884160000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (627703/524288) (671753/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1269/1024) (22025/524288) (by norm_num) hx6
  have hc6r : (1427446449/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (228262363/625000000) := cos_encl2 _ (1269/1024) (isub (1427446449/5000000000) (228262363/625000000) (imul_nn (1626054633/5000000000) (10171817/31250000) pt12.1 hd6.1 (by norm_num)) (imul_px (-24826023/625000000) (24826023/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9310343723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (479608323/500000000) := sin_encl2 _ (1269/1024) (iadd (9310343723/10000000000) (479608323/500000000) (imul_nn (944708339/1000000000) (9455426793/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-136739667/10000000000) (136739667/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1427446449/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (228262363/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9310343723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (479608323/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (744691019/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1065554231/10000000000) := imul_nn (744691019/10000000000) (1065554231/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2428577747/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2798581591/10000000000) := imul_nn (2428577747/10000000000) (2798581591/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4762825361/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3220296353/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-378037659/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-200161339/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (497450524594112393181/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (99704057739804516501/2355200000000000000) := imul_nn (497450524594112393181/11776000000000000000) (99704057739804516501/2355200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4763947/1048576) (4859605/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4699/1024) (47829/1048576) (by norm_num) hx7
  have hc7r : (-842368399/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12158437/156250000) := cos_encl2 _ (4699/1024) (isub (-842368399/5000000000) (-12158437/156250000) (imul_py (-1232079241/10000000000) (-49231901/400000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-452657557/10000000000) (452657557/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-998000797/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971457199/2000000000) := sin_encl2 _ (4699/1024) (iadd (-998000797/1000000000) (-1971457199/2000000000) (imul_py (-9923808783/10000000000) (-4956742591/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-56199187/10000000000) (56199187/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-842368399/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-12158437/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-998000797/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1971457199/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-221053511/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-7232591/400000000) := imul_px (-221053511/5000000000) (-7232591/400000000) hp7 hc7 (by norm_num)
  have hi7 : (-2618944161/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2290517169/10000000000) := imul_px (-2618944161/10000000000) (-2290517169/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4320718339/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6259777931/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6399320751/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4292130559/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8r : (531586356273252572739/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (426183623409006679377/9420800000000000000) := imul_nn (531586356273252572739/11776000000000000000) (426183623409006679377/9420800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1215033/1048576) (1317319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2473/2048) (51143/1048576) (by norm_num) hx8
  have hc8r : (3093257581/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004648727/5000000000) := cos_encl2 _ (2473/2048) (isub (3093257581/10000000000) (2004648727/5000000000) (imul_nn (887291061/2500000000) (3553390791/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-455906663/10000000000) (455906663/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1145368039/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2380171739/2500000000) := sin_encl2 _ (2473/2048) (iadd (1145368039/1250000000) (2380171739/2500000000) (imul_nn (4668128281/5000000000) (4673687353/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-693249/40000000) (693249/40000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3093257581/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2004648727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1145368039/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2380171739/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (650276897/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (119978719/1250000000) := imul_nn (650276897/10000000000) (119978719/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (385254111/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (455852363/2000000000) := imul_nn (385254111/2000000000) (455852363/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (1242748809/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7219607683/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1118262549/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-251608593/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp71 rp72 h1 h2
  have hx9r : (140424073431353666619/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (450323374349818236561/9420800000000000000) := imul_nn (140424073431353666619/2944000000000000000) (450323374349818236561/9420800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3896605/1048576) (4004579/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1929/512) (53987/1048576) (by norm_num) hx9
  have hc9r : (-2101378971/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7791465801/10000000000) := cos_encl2 _ (1929/512) (isub (-2101378971/2500000000) (-7791465801/10000000000) (imul_py (-2025965323/2500000000) (-8093120393/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-4713353/156250000) (4713353/156250000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-784524653/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169811271/312500000) := sin_encl2 _ (1929/512) (iadd (-784524653/1250000000) (-169811271/312500000) (imul_py (-5858961697/10000000000) (-5851196199/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-417235527/10000000000) (417235527/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2101378971/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7791465801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-784524653/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-169811271/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1855764913/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1499467027/10000000000) := imul_px (-1855764913/10000000000) (-1499467027/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1385655177/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-130720667/1250000000) := imul_px (-1385655177/10000000000) (-130720667/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (3115230323/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (357508791/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5858705373/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-19116463/62500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (58863055058766564729/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (10259067769443598653/204800000000000000) := imul_nn (58863055058766564729/1177600000000000000) (10259067769443598653/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6294925/1048576) (6407795/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12405/2048) (56435/1048576) (by norm_num) hx10
  have hc10r : (120135407/125000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1233276263/1250000000) := cos_encl2 _ (12405/2048) (isub (120135407/125000000) (1233276263/1250000000) (imul_nn (9731463929/10000000000) (1949115747/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-120631369/10000000000) (120631369/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1382936551/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-214200111/1250000000) := sin_encl2 _ (12405/2048) (iadd (-1382936551/5000000000) (-214200111/1250000000) (imul_py (-2241360109/10000000000) (-2238113881/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-524512993/10000000000) (524512993/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (120135407/125000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1233276263/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1382936551/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-214200111/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (854536487/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2026052529/10000000000) := imul_nn (854536487/5000000000) (2026052529/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-56797941/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-304725833/10000000000) := imul_px (-56797941/1000000000) (-304725833/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4824303297/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1549238637/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6426684783/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-3363359913/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11r : (306497774821331615163/5888000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (491451034055481751113/9420800000000000000) := imul_nn (306497774821331615163/5888000000000000000) (491451034055481751113/9420800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1876071/1048576) (1993625/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3779/2048) (58777/1048576) (by norm_num) hx11
  have hc11r : (-3249439921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-86641917/400000000) := cos_encl2 _ (3779/2048) (isub (-3249439921/10000000000) (-86641917/400000000) (imul_py (-677468143/2500000000) (-1352807637/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-539567349/10000000000) (539567349/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1182350919/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9777728859/10000000000) := sin_encl2 _ (3779/2048) (iadd (1182350919/1250000000) (9777728859/10000000000) (imul_nn (4805353431/5000000000) (9625829349/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-15189951/1000000000) (15189951/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3249439921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-86641917/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1182350919/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9777728859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-124991757/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-358610651/10000000000) := imul_px (-124991757/2000000000) (-358610651/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (391499771/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (235066569/1250000000) := imul_nn (391499771/2500000000) (235066569/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (32807379/78125000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3693791267/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4860685699/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1482827361/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1154309771/5000000000) (-32807379/312500000) hM hS11 (by norm_num)
  have e2 := imul_px (-105744989247/10000000000) (-16094960247/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-1374909327/2000000000) (-3944717161/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-3591504857/312500000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-37184473783/10000000000) := iadd (-3591504857/312500000) (-37184473783/10000000000) (iadd (-108053608789/10000000000) (-16619878311/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5697585299/625000000) (80359015579/5000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (9267671/250000000) (1518964281/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (4306497481/2500000000) (2585732259/1250000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (68956542431/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (71560667197/5000000000) := isub (68956542431/10000000000) (71560667197/5000000000) (isub (89642400503/10000000000) (80173662159/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (44826331/5000000000) (195299621/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (4249431469/1250000000) (40911284293/10000000000) hT hi11 (by norm_num)
  have hY := iadd (17042552207/5000000000) (20553291957/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1359607761/1000000000) (-7784890303/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-587666423/10000000000) (-391499771/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-13204577839/10000000000) (-179930597/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4735213093069/10000000000) (-942859511853/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4070339037/500000000) (27193948497/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (169059731673/10000000000) (295931302137/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (12748294407/10000000000) (20455642147/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (1136300163/62500000) (79096736071/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1359607761/2000000000) (-2919333863/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-445236118109/5000000000) (-738258565951/10000000000) hw hi11 (by norm_num)
  have hZI := isub (365730263573/5000000000) (177510580471/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-134104113851/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-51830155199/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (39048261/5000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (78223754469/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (51830155199/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (51830155199/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (39048261/5000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (11/16) (3/4) (1024755/47104) (3226731/16777216) (51830155199/10000000000) (39048261/5000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1024755/47104) ≤ t) (h4 : t ≤ (513477/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1024755/47104) ≤ t ∧ t ≤ (513477/23552) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (71030603901375239157/4710400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (177957567416417679909/11776000000000000000) := imul_nn (71030603901375239157/4710400000000000000) (177957567416417679909/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2635151/1048576) (2669169/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1295/512) (17009/1048576) (by norm_num) hx2
  have hc2r : (-8276536911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4044500063/5000000000) := cos_encl2 _ (1295/512) (isub (-8276536911/10000000000) (-4044500063/5000000000) (imul_py (-4091653411/5000000000) (-1636446043/2000000000) pt45.1 hd2.1 (by norm_num)) (imul_px (-93230089/10000000000) (93230089/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1122795769/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5880218593/10000000000) := sin_encl2 _ (1295/512) (iadd (1122795769/2000000000) (5880218593/10000000000) (imul_nn (2873360323/5000000000) (718434599/1250000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-132741801/10000000000) (132741801/10000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8276536911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4044500063/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1122795769/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5880218593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-160598197/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4809747133/10000000000) := imul_px (-160598197/312500000) (-4809747133/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3338091017/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1825599309/5000000000) := imul_nn (3338091017/10000000000) (1825599309/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (151901803/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5190252867/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3338091017/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1825599309/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (112580843587313399139/4710400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (564112142148891599523/23552000000000000000) := imul_nn (112580843587313399139/4710400000000000000) (564112142148891599523/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (662035/131072) (668781/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (10397/2048) (3373/131072) (by norm_num) hx3
  have hc3r : (3321050403/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3803137683/10000000000) := cos_encl2 _ (10397/2048) (isub (3321050403/10000000000) (3803137683/10000000000) (imul_nn (222594013/625000000) (1781341939/5000000000) pt46.1 hd3.1 (by norm_num)) (imul_nx (-48090761/2000000000) (48090761/2000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1887103717/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9249060829/10000000000) := sin_encl2 _ (10397/2048) (iadd (-1887103717/2000000000) (-9249060829/10000000000) (imul_py (-1167979583/1250000000) (-37362971/40000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-91681921/10000000000) (91681921/10000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3321050403/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3803137683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1887103717/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9249060829/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (728457791/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (111686673/625000000) := imul_nn (728457791/5000000000) (111686673/625000000) hp3 hc3 (by norm_num)
  have hi3 : (-4433483157/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4057481583/10000000000) := imul_px (-4433483157/10000000000) (-4057481583/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3158886639/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1395447927/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-54769607/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-81256593/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (142061207802845780529/4710400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35591513483260737603/1177600000000000000) := imul_nn (142061207802845780529/4710400000000000000) (35591513483260737603/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2635151/524288) (2669169/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1295/256) (17009/524288) (by norm_num) hx4
  have hc4r : (3086344231/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1849237137/5000000000) := cos_encl2 _ (1295/256) (isub (3086344231/10000000000) (1849237137/5000000000) (imul_nn (1695758199/5000000000) (3393302107/10000000000) pt47.1 hd4.1 (by norm_num)) (imul_nx (-305172167/10000000000) (305172167/10000000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-951675903/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9291637171/10000000000) := sin_encl2 _ (1295/256) (iadd (-951675903/1000000000) (-9291637171/10000000000) (imul_py (-9406673207/10000000000) (-4700861497/5000000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-110085823/10000000000) (110085823/10000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3086344231/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1849237137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-951675903/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9291637171/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (272796747/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (71297871/500000000) := imul_nn (272796747/2500000000) (71297871/500000000) hp4 hc4 (by norm_num)
  have hi4 : (-3669213883/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-657017677/2000000000) := imul_px (-3669213883/10000000000) (-657017677/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (3704480133/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1680639411/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4764606023/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-73827427/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (329855909591090009817/9420800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (82640935096338136023/2355200000000000000) := imul_nn (329855909591090009817/9420800000000000000) (82640935096338136023/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1886203/524288) (1925637/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7445/2048) (19717/524288) (by norm_num) hx5
  have hc5r : (-4492120781/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2155402153/2500000000) := cos_encl2 _ (7445/2048) (isub (-4492120781/5000000000) (-2155402153/2500000000) (imul_py (-1761207737/2000000000) (-8799811489/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-178202877/10000000000) (178202877/10000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5069702099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404010449/10000000000) := sin_encl2 _ (7445/2048) (iadd (-5069702099/10000000000) (-4404010449/10000000000) (imul_py (-2369265851/5000000000) (-2367590423/5000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-331170397/10000000000) (331170397/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4492120781/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2155402153/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5069702099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404010449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1485626989/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-515692179/2000000000) := imul_px (-1485626989/5000000000) (-515692179/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1676643757/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-131710557/1000000000) := imul_px (-1676643757/10000000000) (-131710557/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (277356643/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (36404601/62500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-322062489/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-125211923/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (367222894977567676071/9420800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (184005455396254198353/4710400000000000000) := imul_nn (367222894977567676071/9420800000000000000) (184005455396254198353/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (335779/262144) (357725/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (2709/2048) (10973/262144) (by norm_num) hx6
  have hc6r : (1023570489/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2860843467/10000000000) := cos_encl2 _ (2709/2048) (isub (1023570489/5000000000) (2860843467/10000000000) (imul_nn (2452916811/10000000000) (1227533817/5000000000) pt49.1 hd6.1 (by norm_num)) (imul_px (-405775833/10000000000) (405775833/10000000000) pt49.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1916538057/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9796714653/10000000000) := sin_encl2 _ (2709/2048) (iadd (1916538057/2000000000) (9796714653/10000000000) (imul_nn (9685456159/10000000000) (9693948779/10000000000) pt49.2 hd6.1 (by norm_num)) (imul_px (-51382937/5000000000) (51382937/5000000000) pt49.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1023570489/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2860843467/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1916538057/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9796714653/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (16687223/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (26083471/312500000) := imul_nn (16687223/312500000) (26083471/312500000) hp6 hc6 (by norm_num)
  have hi6 : (624904651/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (714564989/2500000000) := imul_nn (624904651/2500000000) (714564989/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (310731089/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (52026619/78125000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-492703897/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-537554241/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (398816230958844030429/9420800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (249795026401733115327/5888000000000000000) := imul_nn (398816230958844030429/9420800000000000000) (249795026401733115327/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4859155/1048576) (4954861/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (599/128) (47853/1048576) (by norm_num) hx7
  have hc7r : (-391537151/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (129501727/10000000000) := cos_encl2 _ (599/128) (isub (-391537151/5000000000) (129501727/10000000000) (imul_py (-326956523/10000000000) (-81654013/2500000000) pt50.1 hd7.1 (by norm_num)) (imul_nx (-456117779/10000000000) (456117779/10000000000) pt50.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-10009574589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249233119/250000000) := sin_encl2 _ (599/128) (iadd (-10009574589/10000000000) (-249233119/250000000) (imul_py (-9994653543/10000000000) (-4992122903/5000000000) pt50.2 hd7.1 (by norm_num)) (imul_nx (-7460523/5000000000) (7460523/5000000000) pt50.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-391537151/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (129501727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-10009574589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-249233119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-205493611/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (849593/250000000) := imul_px (-205493611/10000000000) (849593/250000000) hp7 hc7 (by norm_num)
  have hi7 : (-525340601/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-463310277/2000000000) := imul_px (-525340601/2000000000) (-463310277/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (4766203813/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (836673869/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6568334181/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4466768349/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8r : (426183623408632438851/9420800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1067745404497594657779/23552000000000000000) := imul_nn (426183623408632438851/9420800000000000000) (1067745404497594657779/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1317017/1048576) (1419111/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (167/128) (51047/1048576) (by norm_num) hx8
  have hc8r : (1078494653/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (193717437/625000000) := cos_encl2 _ (167/128) (isub (1078494653/5000000000) (193717437/625000000) (imul_nn (328334503/1250000000) (1314896137/5000000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-234843359/5000000000) (234843359/5000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9508558153/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1955207813/2000000000) := sin_encl2 _ (167/128) (iadd (9508558153/10000000000) (1955207813/2000000000) (imul_nn (9636582261/10000000000) (9648014957/10000000000) pt51.2 hd8.1 (by norm_num)) (imul_px (-32006027/2500000000) (32006027/2500000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1078494653/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (193717437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9508558153/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1955207813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (453450861/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (371009159/5000000000) := imul_nn (453450861/10000000000) (371009159/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (199892687/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2340393361/10000000000) := imul_nn (199892687/1000000000) (2340393361/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2609827337/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (743540927/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4569407311/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-531593747/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp71 rp72 h1 h2
  have hx9r : (112580843587360947771/2355200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1128224284297327744947/23552000000000000000) := imul_nn (112580843587360947771/2355200000000000000) (1128224284297327744947/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (4004163/1048576) (4112061/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3963/1024) (53949/1048576) (by norm_num) hx9
  have hc9r : (-7804112223/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1777290693/2500000000) := cos_encl2 _ (3963/1024) (isub (-7804112223/10000000000) (-1777290693/2500000000) (imul_py (-466348459/625000000) (-7451699651/10000000000) pt52.1 hd9.1 (by norm_num)) (imul_nx (-342536879/10000000000) (342536879/10000000000) pt52.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3520795339/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3132493099/5000000000) := sin_encl2 _ (3963/1024) (iadd (-3520795339/5000000000) (-3132493099/5000000000) (imul_py (-66576943/100000000) (-415555161/625000000) pt52.2 hd9.1 (by norm_num)) (imul_nx (-191948189/5000000000) (191948189/5000000000) pt52.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-7804112223/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1777290693/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3520795339/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3132493099/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-861493681/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-684078929/5000000000) := imul_px (-861493681/5000000000) (-684078929/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1554638299/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-602848069/5000000000) := imul_px (-1554638299/10000000000) (-602848069/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (218541707/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1516812853/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-612404561/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1666035563/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (47191711739403088761/942080000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25702706212951343031/512000000000000000) := imul_nn (47191711739403088761/942080000000000000) (25702706212951343031/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6407629/1048576) (6520371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12625/2048) (56371/1048576) (by norm_num) hx10
  have hc10r : (9851734931/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4996669831/5000000000) := cos_encl2 _ (12625/2048) (isub (9851734931/10000000000) (4996669831/5000000000) (imul_nn (9915362851/10000000000) (4964855871/5000000000) pt53.1 hd10.1 (by norm_num)) (imul_nx (-795349/125000000) (795349/125000000) pt53.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3434763/20000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-162009257/2500000000) := sin_encl2 _ (12625/2048) (iadd (-3434763/20000000) (-162009257/2500000000) (imul_py (-1183564417/10000000000) (-1181854111/10000000000) pt53.2 hd10.1 (by norm_num)) (imul_px (-533817083/10000000000) (533817083/10000000000) pt53.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9851734931/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4996669831/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3434763/20000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-162009257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1751912107/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1026079461/5000000000) := imul_nn (1751912107/10000000000) (1026079461/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-352668867/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-115238983/10000000000) := imul_px (-352668867/10000000000) (-115238983/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (5248579419/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4059705167/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6476714477/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-3447310109/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-253731573/1000000000) (-656072427/5000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-70602155221/5000000000) (-14999355769/2000000000) hT hI10 (by norm_num)
  have e3 := icmul (1751912107/1000000000) (1026079461/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-63111252551/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-55787334479/10000000000) := iadd (-63111252551/5000000000) (-55787334479/10000000000) (iadd (-35935406543/2500000000) (-76308923699/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (114183678721/10000000000) (177018107171/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (861827527/10000000000) (80958931/400000000) hM hI10 (by norm_num)
  have f3 := icmul (-352668867/1000000000) (-115238983/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (28328023819/2500000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (89841484157/5000000000) := isub (28328023819/2500000000) (89841484157/5000000000) (isub (56079852723/5000000000) (44039069911/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-40081229/625000000) (-218989013/5000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-307553247/400000000) (-1253521187/5000000000) hT hi10 (by norm_num)
  have hY := iadd (-8330130839/10000000000) (-7362551/25000000) u1 u2 (by norm_num)
  have v1 := imul_nn (38113126087/10000000000) (44740846077/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (5761949/2000000000) (110209021/10000000000) hM hi10 (by norm_num)
  have hYI := isub (19001458533/5000000000) (11178009083/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-594443401833/1250000000) (-1183647023267/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (8158184549/1000000000) (21801842731/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-975913864557/10000000000) (-82945822019/1000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-961103897/2500000000) (-94014089/1000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-195951656029/2000000000) (-20759959027/250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7146211141/5000000000) (22370423039/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (13640227919/2500000000) (167713344817/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-30684184507/2000000000) (-32190488637/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-132914647237/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-58542255401/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (44838784711/5000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (16041325571/1000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (58542255401/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (58542255401/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (44838784711/5000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (11/16) (3/4) (513477/23552) (1722623/8388608) (58542255401/10000000000) (44838784711/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (513477/23552) ≤ t) (h4 : t ≤ (1029153/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (513477/23552) ≤ t ∧ t ≤ (1029153/47104) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (177957567415950415839/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (356677250157861996801/23552000000000000000) := imul_nn (177957567415950415839/11776000000000000000) (356677250157861996801/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (667201/262144) (675775/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (2623/1024) (4287/262144) (by norm_num) hx2
  have hc2r : (-8453878309/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4136748769/5000000000) := cos_encl2 _ (2623/1024) (isub (-8453878309/10000000000) (-4136748769/5000000000) (imul_py (-8364247159/10000000000) (-522695543/625000000) pt77.1 hd2.1 (by norm_num)) (imul_px (-1792623/200000000) (1792623/200000000) pt77.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5343299811/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1123520787/2000000000) := sin_encl2 _ (2623/1024) (iadd (5343299811/10000000000) (1123520787/2000000000) (imul_nn (342505339/625000000) (2740409161/5000000000) pt77.2 hd2.1 (by norm_num)) (imul_nx (-136785613/10000000000) (136785613/10000000000) pt77.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8453878309/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4136748769/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5343299811/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1123520787/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5481663069/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5137252603/10000000000) := imul_px (-5481663069/10000000000) (-5137252603/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3317808549/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (910641569/2500000000) := imul_nn (3317808549/10000000000) (910641569/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (4518336931/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4862747397/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3317808549/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (910641569/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (282056071073978278953/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1130640132720566327847/47104000000000000000) := imul_nn (282056071073978278953/11776000000000000000) (1130640132720566327847/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5350059/1048576) (5403989/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5251/1024) (26965/1048576) (by norm_num) hx3
  have hc3r : (3800238379/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (534015057/1250000000) := cos_encl2 _ (5251/1024) (isub (3800238379/10000000000) (534015057/1250000000) (imul_nn (4035512021/10000000000) (2018423407/5000000000) pt78.1 hd3.1 (by norm_num)) (imul_nx (-117636821/5000000000) (117636821/5000000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-185055853/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4521072901/5000000000) := sin_encl2 _ (5251/1024) (iadd (-185055853/200000000) (-4521072901/5000000000) (imul_py (-9148981791/10000000000) (-9145956661/10000000000) pt78.2 hd3.1 (by norm_num)) (imul_px (-103810859/10000000000) (103810859/10000000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3800238379/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (534015057/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-185055853/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4521072901/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (892811667/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2150021533/10000000000) := imul_nn (892811667/5000000000) (2150021533/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1164158621/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4248645723/10000000000) := imul_px (-1164158621/2500000000) (-4248645723/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1260792053/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (701276893/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-267765187/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-606079447/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (355915134832139598483/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (71335450031526704967/2355200000000000000) := imul_nn (355915134832139598483/11776000000000000000) (71335450031526704967/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5338329/1048576) (5406503/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10493/2048) (34087/1048576) (by norm_num) hx4
  have hc4r : (3696502773/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (268411903/625000000) := cos_encl2 _ (10493/2048) (isub (3696502773/10000000000) (268411903/625000000) (imul_nn (499311343/1250000000) (3996602477/10000000000) pt79.1 hd4.1 (by norm_num)) (imul_nx (-297987971/10000000000) (297987971/10000000000) pt79.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4648277291/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9031868819/10000000000) := sin_encl2 _ (10493/2048) (iadd (-4648277291/5000000000) (-9031868819/10000000000) (imul_py (-4583316721/5000000000) (-9161789959/10000000000) pt79.2 hd4.1 (by norm_num)) (imul_px (-6496057/500000000) (6496057/500000000) pt79.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3696502773/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (268411903/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4648277291/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9031868819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (7125981/50000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1805653523/10000000000) := imul_nn (7125981/50000000) (1805653523/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1954360577/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3482260371/10000000000) := imul_px (-1954360577/5000000000) (-3482260371/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1545831293/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8818422453/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5247547089/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2044169909/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (826409350962445291659/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (165635785589620726347/4710400000000000000) := imul_nn (826409350962445291659/23552000000000000000) (165635785589620726347/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3851191/1048576) (3930185/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7599/2048) (39497/1048576) (by norm_num) hx5
  have hc5r : (-8628076533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8216295723/10000000000) := cos_encl2 _ (7599/2048) (isub (-8628076533/10000000000) (-8216295723/10000000000) (imul_py (-2106293647/2500000000) (-2104799417/2500000000) pt80.1 hd5.1 (by norm_num)) (imul_nx (-40580389/2000000000) (40580389/2000000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5704043737/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2532757813/5000000000) := sin_encl2 _ (7599/2048) (iadd (-5704043737/10000000000) (-2532757813/5000000000) (imul_py (-5386690373/10000000000) (-538286899/1000000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-79338341/2500000000) (79338341/2500000000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8628076533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8216295723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5704043737/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2532757813/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-315542547/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2717277711/10000000000) := imul_px (-315542547/1000000000) (-2717277711/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2086059949/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1675257703/10000000000) := imul_px (-2086059949/10000000000) (-1675257703/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (914746199/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3050572371/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3666803519/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5763597521/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (920027276980334409717/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (368798926607075286717/9420800000000000000) := imul_nn (920027276980334409717/23552000000000000000) (368798926607075286717/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1430571/1048576) (1518549/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (45/32) (43989/1048576) (by norm_num) hx6
  have hc6r : (1222761269/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (102594669/500000000) := cos_encl2 _ (45/32) (isub (1222761269/10000000000) (102594669/500000000) (imul_nn (1636606623/10000000000) (819024013/5000000000) pt81.1 hd6.1 (by norm_num)) (imul_px (-206922677/5000000000) (206922677/5000000000) pt81.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9787529009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986729151/2000000000) := sin_encl2 _ (45/32) (iadd (9787529009/10000000000) (1986729151/2000000000) (imul_nn (616015441/625000000) (2466231927/2500000000) pt81.2 hd6.1 (by norm_num)) (imul_px (-68718047/10000000000) (68718047/10000000000) pt81.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1222761269/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (102594669/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9787529009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1986729151/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (356748779/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (669592301/10000000000) := imul_nn (356748779/10000000000) (669592301/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1427788531/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (648327323/2000000000) := imul_nn (1427788531/5000000000) (648327323/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2465239887/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6770737043/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-559753747/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1260980453/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (999180105605995365783/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (500659816907909878803/11776000000000000000) := imul_nn (999180105605995365783/23552000000000000000) (500659816907909878803/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1238591/262144) (1262529/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4885/1024) (11969/262144) (by norm_num) hx7
  have hc7r : (62222761/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1036671401/10000000000) := cos_encl2 _ (4885/1024) (isub (62222761/5000000000) (1036671401/10000000000) (imul_nn (72531967/1250000000) (580861187/10000000000) pt82.1 hd7.1 (by norm_num)) (imul_nx (-227905107/5000000000) (227905107/5000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-5004818393/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973094509/5000000000) := sin_encl2 _ (4885/1024) (iadd (-5004818393/5000000000) (-4973094509/5000000000) (imul_py (-9983115761/10000000000) (-9972710043/10000000000) pt82.2 hd7.1 (by norm_num)) (imul_px (-1060841/400000000) (1060841/400000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (62222761/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1036671401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-5004818393/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4973094509/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (32656837/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (307223937/10000000000) := imul_nn (32656837/10000000000) (307223937/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2966417337/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2610066459/10000000000) := imul_px (-2966417337/10000000000) (-2610066459/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4963136611/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (353898049/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7444447313/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1026405473/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (1067745404496657048777/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2140063500945345234231/47104000000000000000) := imul_nn (1067745404496657048777/23552000000000000000) (2140063500945345234231/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1419001/1048576) (1520903/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2871/2048) (50951/1048576) (by norm_num) hx8
  have hc8r : (600204969/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2160372747/10000000000) := cos_encl2 _ (2871/2048) (isub (600204969/5000000000) (2160372747/10000000000) (imul_nn (1679398883/10000000000) (840691901/5000000000) pt83.1 hd8.1 (by norm_num)) (imul_px (-95797789/2000000000) (95797789/2000000000) pt83.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9764297277/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9939333571/10000000000) := sin_encl2 _ (2871/2048) (iadd (9764297277/10000000000) (9939333571/10000000000) (imul_nn (4922998413/5000000000) (4928817011/5000000000) pt83.2 hd8.1 (by norm_num)) (imul_px (-81699549/10000000000) (81699549/10000000000) pt83.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (600204969/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2160372747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9764297277/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9939333571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (287378961/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (294488031/5000000000) := imul_nn (287378961/10000000000) (294488031/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (467515891/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2709731247/10000000000) := imul_nn (467515891/2000000000) (2709731247/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1312628893/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3833468521/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2553433929/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1211148059/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (282056071074097405617/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2261280265440219796983/47104000000000000000) := imul_nn (282056071074097405617/5888000000000000000) (2261280265440219796983/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (513965/131072) (527443/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (1017/256) (6739/131072) (by norm_num) hx9
  have hc9r : (-356033883/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-794027883/1250000000) := cos_encl2 _ (1017/256) (isub (-356033883/500000000) (-794027883/1250000000) (imul_py (-3370452587/5000000000) (-134639911/200000000) pt84.1 hd9.1 (by norm_num)) (imul_nx (-189886243/5000000000) (189886243/5000000000) pt84.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7733067691/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1406028877/2000000000) := sin_encl2 _ (1017/256) (iadd (-7733067691/10000000000) (-1406028877/2000000000) (imul_py (-7386487491/10000000000) (-1475344917/2000000000) pt84.2 hd9.1 (by norm_num)) (imul_nx (-1732901/50000000) (1732901/50000000) pt84.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-356033883/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-794027883/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7733067691/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1406028877/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1803516211/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1402438223/10000000000) := imul_px (-1803516211/10000000000) (-1402438223/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-979310791/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1552109097/10000000000) := imul_px (-979310791/5000000000) (-1552109097/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3446999361/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6264498819/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-44159309/62500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-794881043/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (118232448579482314347/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (51515486004587378859/1024000000000000000) := imul_nn (118232448579482314347/2355200000000000000) (51515486004587378859/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6520193/1048576) (6633087/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12845/2048) (56447/1048576) (by norm_num) hx10
  have hc10r : (4989423487/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10005407263/10000000000) := cos_encl2 _ (12845/2048) (isub (4989423487/5000000000) (10005407263/10000000000) (imul_nn (312027589/312500000) (9999371389/10000000000) pt85.1 hd10.1 (by norm_num)) (imul_nx (-3017937/5000000000) (3017937/5000000000) pt85.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-325205431/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (85265001/2000000000) := sin_encl2 _ (12845/2048) (iadd (-325205431/5000000000) (85265001/2000000000) (imul_py (-87597/7812500) (-111961697/10000000000) pt85.2 hd10.1 (by norm_num)) (imul_px (-269143351/5000000000) (269143351/5000000000) pt85.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4989423487/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (10005407263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-325205431/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (85265001/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (409835967/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (237265723/1000000000) := imul_nn (409835967/2000000000) (237265723/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (-38559201/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (20219529/2000000000) := imul_px (-38559201/2500000000) (20219529/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1374044799/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8637156049/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1804931561/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-387330757/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (615632035495104009009/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2467801113687179914239/47104000000000000000) := imul_nn (615632035495104009009/11776000000000000000) (2467801113687179914239/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (263807/131072) (278529/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (4237/2048) (7361/131072) (by norm_num) hx11
  have hc11r : (-658814871/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2138118907/5000000000) := cos_encl2 _ (4237/2048) (isub (-658814871/1250000000) (-2138118907/5000000000) (imul_py (-2388572551/5000000000) (-29810073/62500000) pt86.1 hd11.1 (by norm_num)) (imul_px (-246686933/5000000000) (246686933/5000000000) pt86.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8503013101/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2263358929/2500000000) := sin_encl2 _ (4237/2048) (iadd (8503013101/10000000000) (2263358929/2500000000) (imul_nn (4385648721/5000000000) (70281211/80000000) pt86.2 hd11.1 (by norm_num)) (imul_nx (-268284341/10000000000) (268284341/10000000000) pt86.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-658814871/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2138118907/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8503013101/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2263358929/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-588780261/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-411219827/5000000000) := imul_px (-588780261/5000000000) (-411219827/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1635366287/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (101137749/500000000) := imul_nn (1635366287/10000000000) (101137749/500000000) hp11 hs11 (by norm_num)
  have hS11 : (2159309337/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1562943279/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5584359957/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-185055259/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (1275942411812711748051/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2557349133350188597629/47104000000000000000) := imul_nn (1275942411812711748051/23552000000000000000) (2557349133350188597629/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (2049995/524288) (2111029/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (8127/2048) (30517/524288) (by norm_num) hx12
  have hc12r : (-7201513739/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6333612537/10000000000) := cos_encl2 _ (8127/2048) (isub (-7201513739/10000000000) (-6333612537/10000000000) (imul_py (-677330013/1000000000) (-3380913073/5000000000) pt87.1 hd12.1 (by norm_num)) (imul_nx (-428213609/10000000000) (428213609/10000000000) pt87.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-7751043633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6950080233/10000000000) := sin_encl2 _ (8127/2048) (iadd (-7751043633/10000000000) (-6950080233/10000000000) (imul_py (-919599143/1250000000) (-3672165361/5000000000) pt87.2 hd12.1 (by norm_num)) (imul_nx (-394250489/10000000000) (394250489/10000000000) pt87.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-7201513739/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-6333612537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-7751043633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-6950080233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1523827471/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-143424729/1250000000) := imul_px (-1523827471/10000000000) (-143424729/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-1640107017/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-157384647/1250000000) := imul_px (-1640107017/10000000000) (-157384647/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (2794791203/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (6667318563/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-3612233487/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1554814883/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1250122231/5000000000) (-3493489/40000000) hM hS12 (by norm_num)
  have e2 := imul_px (-78921979659/5000000000) (-67795659109/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-4571482413/2500000000) (-430274187/312500000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-22328766679/1250000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-82437805343/10000000000) := iadd (-22328766679/1250000000) (-82437805343/10000000000) (iadd (-8017210189/500000000) (-68669031359/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (60931598273/10000000000) (36417771851/2500000000) hT hS12 (by norm_num)
  have f2 := imul_nx (971759301/10000000000) (677293779/2500000000) hM hI12 (by norm_num)
  have f3 := icmul (-4920321051/2500000000) (-472153941/312500000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (73331349269/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (164380612307/10000000000) := isub (73331349269/10000000000) (164380612307/10000000000) (isub (58222423157/10000000000) (144699328103/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (179280911/5000000000) (285717651/5000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-17916960947/5000000000) (-27450202577/10000000000) hT hi12 (by norm_num)
  have hY := iadd (-4434420009/1250000000) (-1075150691/400000000) u1 u2 (by norm_num)
  have v1 := imul_px (-33293385133/10000000000) (-25015387083/10000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (393461617/10000000000) (153760033/2500000000) hM hi12 (by norm_num)
  have hYI := isub (-6781685053/2000000000) (-254088487/100000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4776159299051/10000000000) (-4755156589663/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (54504606827/10000000000) (5120748437/625000000) hT h2s (by norm_num)
  have g1 := imul_nx (545605636179/10000000000) (727804274577/10000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-13437720711/10000000000) (-1715637661/2500000000) hwi hi12 (by norm_num)
  have hZ := iadd (133041978867/2500000000) (720941723933/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-499400777/400000000) (-625384677/1000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (119742182607/2000000000) (783341238069/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-397913128747/5000000000) (-120992951961/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-161495139271/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-59693585557/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (40254601193/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (7085347231/400000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (59693585557/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (59693585557/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (40254601193/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (5/8) (11/16) (1029153/47104) (3550029/16777216) (59693585557/10000000000) (40254601193/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (1029153/47104) ≤ t) (h4 : t ≤ (128919/5888)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1029153/47104) ≤ t ∧ t ≤ (128919/5888) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (356677250156925467571/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (44679920685361079223/2944000000000000000) := imul_nn (356677250156925467571/23552000000000000000) (44679920685361079223/2944000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2703095/1048576) (2737417/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5313/2048) (17161/1048576) (by norm_num) hx2
  have hc2r : (-8624217317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8452726561/10000000000) := cos_encl2 _ (5313/2048) (isub (-8624217317/10000000000) (-8452726561/10000000000) (imul_py (-8539043727/10000000000) (-8537900151/10000000000) pt88.1 hd2.1 (by norm_num)) (imul_px (-8517359/1000000000) (8517359/1000000000) pt88.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (506385239/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5344049431/10000000000) := sin_encl2 _ (5313/2048) (iadd (506385239/1000000000) (5344049431/10000000000) (imul_nn (2601801211/5000000000) (5204299399/10000000000) pt88.2 hd2.1 (by norm_num)) (imul_nx (-8734377/625000000) (8734377/625000000) pt88.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8624217317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8452726561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (506385239/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5344049431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2796057137/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2624270529/5000000000) := imul_px (-2796057137/5000000000) (-2624270529/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3144291607/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3465188087/10000000000) := imul_nn (3144291607/10000000000) (3465188087/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2203942863/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2375729471/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3144291607/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3465188087/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (565320066359346120117/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (141631997642918682081/5888000000000000000) := imul_nn (565320066359346120117/23552000000000000000) (141631997642918682081/5888000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2701919/524288) (2728865/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10607/2048) (13473/524288) (by norm_num) hx3
  have hc3r : (4269432309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (118247091/250000000) := cos_encl2 _ (10607/2048) (isub (4269432309/10000000000) (118247091/250000000) (imul_nn (4498914989/10000000000) (14063753/31250000) pt89.1 hd3.1 (by norm_num)) (imul_nx (-5737067/250000000) (5737067/250000000) pt89.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1809146697/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-550717807/625000000) := sin_encl2 _ (10607/2048) (iadd (-1809146697/2000000000) (-550717807/625000000) (imul_py (-4465041747/5000000000) (-8927134903/10000000000) pt89.2 hd3.1 (by norm_num)) (imul_px (-115649991/10000000000) (115649991/10000000000) pt89.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4269432309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (118247091/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1809146697/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-550717807/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2006084143/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2380399097/10000000000) := imul_nn (2006084143/10000000000) (2380399097/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4552428231/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4140264767/10000000000) := imul_px (-4552428231/10000000000) (-4140264767/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6413969869/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7131858039/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-88008539/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-16876917/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (713354500314329491287/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (8935984137066491841/294400000000000000) := imul_nn (713354500314329491287/23552000000000000000) (8935984137066491841/294400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5405939/1048576) (5474061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10625/2048) (34061/1048576) (by norm_num) hx4
  have hc4r : (1339849/3125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (121687349/250000000) := cos_encl2 _ (10625/2048) (isub (1339849/3125000) (121687349/250000000) (imul_nn (457629757/1000000000) (457871319/1000000000) pt90.1 hd4.1 (by norm_num)) (imul_nx (-28878077/1000000000) (28878077/1000000000) pt90.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-903891559/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1747352747/2000000000) := sin_encl2 _ (10625/2048) (iadd (-903891559/1000000000) (-1747352747/2000000000) (imul_py (-8890184787/10000000000) (-4442747269/5000000000) pt90.2 hd4.1 (by norm_num)) (imul_px (-148730803/10000000000) (148730803/10000000000) pt90.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1339849/3125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (121687349/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-903891559/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1747352747/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (826531593/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2046529867/10000000000) := imul_nn (826531593/5000000000) (2046529867/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1900198631/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3368481843/10000000000) := imul_px (-1900198631/5000000000) (-3368481843/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1613406611/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4589193953/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2604266943/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4043558523/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1656357855894331117551/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (20748712623320647581/588800000000000000) := imul_nn (1656357855894331117551/47104000000000000000) (20748712623320647581/588800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3929975/1048576) (4009097/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7753/2048) (39561/1048576) (by norm_num) hx5
  have hc5r : (-1644646047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7764466763/10000000000) := cos_encl2 _ (7753/2048) (isub (-1644646047/2000000000) (-7764466763/10000000000) (imul_py (-3998347087/5000000000) (-998875353/1250000000) pt91.1 hd5.1 (by norm_num)) (imul_nx (-226536061/10000000000) (226536061/10000000000) pt91.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1261221399/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2849215037/5000000000) := sin_encl2 _ (7753/2048) (iadd (-1261221399/2000000000) (-2849215037/5000000000) (imul_py (-6004405241/10000000000) (-1500032957/2500000000) pt91.2 hd5.1 (by norm_num)) (imul_nx (-150850877/5000000000) (150850877/5000000000) pt91.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1644646047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7764466763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1261221399/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2849215037/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3007366709/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-513569939/2000000000) := imul_px (-3007366709/10000000000) (-513569939/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-288280513/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1884573967/10000000000) := imul_px (-288280513/1250000000) (-1884573967/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2529833173/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6610538211/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-751477799/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-592813249/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1843994633033499258513/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (46198367802705272091/1177600000000000000) := imul_nn (1843994633033499258513/47104000000000000000) (46198367802705272091/1177600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1518535/1048576) (1606713/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (763/512) (44089/1048576) (by norm_num) hx6
  have hc6r : (192467623/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (305962527/2500000000) := cos_encl2 _ (763/512) (isub (192467623/5000000000) (305962527/2500000000) (imul_nn (160807399/2000000000) (804748359/10000000000) pt92.1 hd6.1 (by norm_num)) (imul_px (-419101749/10000000000) (419101749/10000000000) pt92.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4962459313/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000701649/5000000000) := sin_encl2 _ (763/512) (iadd (4962459313/5000000000) (5000701649/5000000000) (imul_nn (2489688879/2500000000) (1245945801/1250000000) pt92.2 hd6.1 (by norm_num)) (imul_px (-3383689/1000000000) (3383689/1000000000) pt92.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (192467623/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (305962527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4962459313/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000701649/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (112307433/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (199688887/5000000000) := imul_nn (112307433/10000000000) (199688887/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1447830701/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1631873933/5000000000) := imul_nn (1447830701/5000000000) (1631873933/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (5171973779/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1401983197/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1154779147/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-166524039/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (2002639267629761310987/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (62716197626544190869/1472000000000000000) := imul_nn (2002639267629761310987/47104000000000000000) (62716197626544190869/1472000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (5050103/1048576) (5145865/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (9957/2048) (47881/1048576) (by norm_num) hx7
  have hc7r : (51781361/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1940259981/10000000000) := cos_encl2 _ (9957/2048) (isub (51781361/500000000) (1940259981/10000000000) (imul_nn (92947973/625000000) (1488719633/10000000000) pt93.1 hd7.1 (by norm_num)) (imul_nx (-112885087/2500000000) (112885087/2500000000) pt93.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9956544029/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9810276259/10000000000) := sin_encl2 _ (9957/2048) (iadd (-9956544029/10000000000) (-9810276259/10000000000) (imul_py (-9888564803/10000000000) (-1975651097/2000000000) pt93.2 hd7.1 (by norm_num)) (imul_px (-33989613/5000000000) (33989613/5000000000) pt93.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (51781361/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1940259981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9956544029/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9810276259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (271767997/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (287503981/5000000000) := imul_nn (271767997/10000000000) (287503981/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-737670743/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2574400403/10000000000) := imul_px (-737670743/2500000000) (-2574400403/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (340233861/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7584923947/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-189244989/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5238785027/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2140063500943466000853/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (268079524111937644113/5888000000000000000) := imul_nn (2140063500943466000853/47104000000000000000) (268079524111937644113/5888000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (190111/131072) (202849/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1535/1024) (6369/131072) (by norm_num) hx8
  have hc8r : (231601121/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (600888977/5000000000) := cos_encl2 _ (1535/1024) (isub (231601121/10000000000) (600888977/5000000000) (imul_nn (143253247/2000000000) (17927821/250000000) pt94.1 hd8.1 (by norm_num)) (imul_px (-242332557/5000000000) (242332557/5000000000) pt94.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1985526663/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2502274997/2500000000) := sin_encl2 _ (1535/1024) (iadd (1985526663/2000000000) (2502274997/2500000000) (imul_nn (4981239493/5000000000) (9974254317/10000000000) pt94.2 hd8.1 (by norm_num)) (imul_px (-34845671/10000000000) (34845671/10000000000) pt94.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (231601121/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (600888977/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1985526663/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2502274997/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (27722733/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (163818593/5000000000) := imul_nn (27722733/5000000000) (163818593/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1188341107/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (136437573/500000000) := imul_nn (1188341107/5000000000) (136437573/500000000) hp8 hs8 (by norm_num)
  have hS8 : (2749593621/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7912561133/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2596558673/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2510033567/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (565320066359584883613/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (283263995285723013009/5888000000000000000) := imul_nn (565320066359584883613/11776000000000000000) (283263995285723013009/5888000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (2109639/524288) (2163513/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4173/1024) (26937/524288) (by norm_num) hx9
  have hc9r : (-6362383661/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2764303417/5000000000) := cos_encl2 _ (4173/1024) (isub (-6362383661/10000000000) (-2764303417/5000000000) (imul_py (-5949421457/10000000000) (-2970784519/5000000000) pt95.1 hd9.1 (by norm_num)) (imul_nx (-103240551/2500000000) (103240551/2500000000) pt95.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2085839031/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7721405757/10000000000) := sin_encl2 _ (4173/1024) (iadd (-2085839031/2500000000) (-7721405757/10000000000) (imul_py (-401884263/500000000) (-8027076621/10000000000) pt95.2 hd9.1 (by norm_num)) (imul_nx (-19104429/625000000) (19104429/625000000) pt95.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-6362383661/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2764303417/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2085839031/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7721405757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1611456469/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-305150239/2500000000) := imul_px (-1611456469/10000000000) (-305150239/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2113194663/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-68189007/400000000) := imul_px (-2113194663/10000000000) (-68189007/400000000) hp9 hs9 (by norm_num)
  have hS9 : (3887730773/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6691960177/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-7306312009/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2107379371/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (236971235620913813583/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6453194947909008957/128000000000000000) := imul_nn (236971235620913813583/4710400000000000000) (6453194947909008957/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 8 (22161/524288) (78703/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (197/2048) (28271/524288) (by norm_num) hx10
  have hc10r : (4943755833/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (312673773/312500000) := cos_encl2 _ (197/2048) (isub (4943755833/5000000000) (312673773/312500000) (imul_nn (9939300673/10000000000) (9953771729/10000000000) pt96.1 hd10.1 (by norm_num)) (imul_px (-51789007/10000000000) (51789007/10000000000) pt96.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (422301269/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1497165133/10000000000) := sin_encl2 _ (197/2048) (iadd (422301269/10000000000) (1497165133/10000000000) (imul_nn (19180701/200000000) (120053919/1250000000) pt96.2 hd10.1 (by norm_num)) (imul_px (-536733781/10000000000) (536733781/10000000000) pt96.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4943755833/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (312673773/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (422301269/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1497165133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1015211957/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (296586703/1250000000) := imul_nn (1015211957/5000000000) (296586703/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (21680141/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (44379249/1250000000) := imul_nn (21680141/2500000000) (44379249/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (5918154687/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (9064653801/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1443918289/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-15438899/40000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1233900556842648796701/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (309134260674008186697/5888000000000000000) := imul_nn (1233900556842648796701/23552000000000000000) (309134260674008186697/5888000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1114107/524288) (1172997/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4467/2048) (29445/524288) (by norm_num) hx11
  have hc11r : (-6191807493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5262337983/10000000000) := cos_encl2 _ (4467/2048) (isub (-6191807493/10000000000) (-5262337983/10000000000) (imul_py (-1432898081/2500000000) (-89414893/156250000) pt97.1 hd11.1 (by norm_num)) (imul_px (-460215169/10000000000) (460215169/10000000000) pt97.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (3929809937/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4258168579/5000000000) := sin_encl2 _ (4467/2048) (iadd (3929809937/5000000000) (4258168579/5000000000) (imul_nn (4090758439/5000000000) (4097220077/5000000000) pt97.2 hd11.1 (by norm_num)) (imul_nx (-80474251/2500000000) (80474251/2500000000) pt97.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-6191807493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5262337983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (3929809937/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4258168579/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-691699253/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1012094187/10000000000) := imul_px (-691699253/5000000000) (-1012094187/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1511623847/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (951377131/5000000000) := imul_nn (1511623847/10000000000) (951377131/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (4534756181/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4026279807/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2853983799/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-244621311/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-94365933/312500000) (-708555653/5000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-31244288161/2500000000) (-1336153809/312500000) hT hI11 (by norm_num)
  have e3 := icmul (-7608691783/5000000000) (-11133036057/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-71607123033/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-55307069251/10000000000) := iadd (-71607123033/5000000000) (-55307069251/10000000000) (iadd (-10239749/800000) (-22087016597/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (99077741337/10000000000) (176312488601/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (611553277/10000000000) (42809757/200000000) hM hI11 (by norm_num)
  have f3 := icmul (16627862317/10000000000) (10465148441/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (15201391321/2000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (159073073007/10000000000) := isub (15201391321/2000000000) (159073073007/10000000000) (isub (96937253487/10000000000) (43925233831/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (316279433/10000000000) (12969361/250000000) hM hr11 (by norm_num)
  have u2 := imul_nn (33026753927/10000000000) (41661205283/10000000000) hT hi11 (by norm_num)
  have hY := iadd (416787917/125000000) (42179979723/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3028980163/1000000000) (-22112766831/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-713532849/10000000000) (-118095613/2500000000) hM hi11 (by norm_num)
  have hYI := isub (-14908709589/5000000000) (-10699616991/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-599572574529/1250000000) (-95510685981/200000000) hm hsq (by norm_num)
  have hwi := imul_nn (54621316661/10000000000) (41053519871/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (120832262597/2500000000) (331779121537/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (8256688481/10000000000) (15622951981/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (491585738869/10000000000) (135836239011/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2839668903/2500000000) (-5528191707/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-912671417251/10000000000) (-721881152861/10000000000) hw hi11 (by norm_num)
  have hZI := isub (710522477249/10000000000) (113392903193/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-160580101543/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-66833273847/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (18417863927/2000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (2260675997/125000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (66833273847/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (66833273847/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (18417863927/2000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (5/8) (11/16) (128919/5888) (3748433/16777216) (66833273847/10000000000) (18417863927/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (513477/23552) ≤ t) (h4 : t ≤ (128919/5888)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (513477/23552) ≤ t ∧ t ≤ (128919/5888) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (177957567415950415839/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (44679920685361079223/2944000000000000000) := imul_nn (177957567415950415839/11776000000000000000) (44679920685361079223/2944000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2668665/1048576) (2737031/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5279/2048) (34183/1048576) (by norm_num) hx2
  have hc2r : (-4312863269/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8272725649/10000000000) := cos_encl2 _ (5279/2048) (isub (-4312863269/5000000000) (-8272725649/10000000000) (imul_py (-845147149/1000000000) (-8446980697/10000000000) pt98.1 hd2.1 (by norm_num)) (imul_px (-21781881/1250000000) (21781881/1250000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2533491781/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1124170101/2000000000) := sin_encl2 _ (5279/2048) (iadd (2533491781/5000000000) (1124170101/2000000000) (imul_nn (2671248439/5000000000) (5345337189/10000000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-68878329/2500000000) (68878329/2500000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4312863269/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8272725649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2533491781/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1124170101/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1338991073/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4918990957/10000000000) := imul_px (-1338991073/2500000000) (-4918990957/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3012845751/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1745074717/5000000000) := imul_nn (3012845751/10000000000) (1745074717/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1161008927/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5081009043/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3012845751/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1745074717/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (282056071073978278953/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (141631997642918682081/5888000000000000000) := imul_nn (282056071073978278953/11776000000000000000) (141631997642918682081/5888000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (668709/131072) (682203/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5277/1024) (6747/131072) (by norm_num) hx3
  have hc3r : (3796643493/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (591667539/1250000000) := cos_encl2 _ (5277/1024) (isub (3796643493/10000000000) (591667539/1250000000) (imul_nn (106554119/250000000) (853563809/2000000000) pt99.1 hd3.1 (by norm_num)) (imul_nx (-465521267/10000000000) (465521267/10000000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1157904253/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1762375219/2000000000) := sin_encl2 _ (5277/1024) (iadd (-1157904253/1250000000) (-1762375219/2000000000) (imul_py (-4521772899/5000000000) (-9031564321/10000000000) pt99.2 hd3.1 (by norm_num)) (imul_px (-109844113/5000000000) (109844113/5000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3796643493/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (591667539/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1157904253/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1762375219/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (333110817/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2224062659/10000000000) := imul_nn (333110817/2000000000) (2224062659/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4352531517/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-483211561/1250000000) := imul_px (-4352531517/10000000000) (-483211561/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (6309589793/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3652535851/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-669842883/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-187771527/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (355915134832139598483/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (8935984137066491841/294400000000000000) := imul_nn (355915134832139598483/11776000000000000000) (8935984137066491841/294400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5338329/1048576) (5474087/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10559/2048) (67879/1048576) (by norm_num) hx4
  have hc4r : (1848071991/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (194985523/400000000) := cos_encl2 _ (10559/2048) (isub (1848071991/5000000000) (194985523/400000000) (imul_nn (4280896783/10000000000) (2144942637/5000000000) pt100.1 hd4.1 (by norm_num)) (imul_nx (-584752801/10000000000) (584752801/10000000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-465540139/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1092058643/1250000000) := sin_encl2 _ (10559/2048) (iadd (-465540139/500000000) (-1092058643/1250000000) (imul_py (-9033099377/10000000000) (-9014172547/10000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-277703403/10000000000) (277703403/10000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1848071991/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (194985523/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-465540139/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1092058643/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1306783663/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (375886153/2000000000) := imul_nn (1306783663/10000000000) (375886153/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3589806857/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-772201733/2500000000) := imul_px (-3589806857/10000000000) (-772201733/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (476023341/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9184502467/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4929492623/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1732174993/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (826409350962445291659/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (20748712623320647581/588800000000000000) := imul_nn (826409350962445291659/23552000000000000000) (20748712623320647581/588800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3851191/1048576) (4009033/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1919/512) (78921/1048576) (by norm_num) hx5
  have hc5r : (-8645719397/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7764489909/10000000000) := cos_encl2 _ (1919/512) (isub (-8645719397/10000000000) (-7764489909/10000000000) (imul_py (-8216741223/10000000000) (-8193468083/10000000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-214489087/5000000000) (214489087/5000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3159004103/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-253249989/500000000) := sin_encl2 _ (1919/512) (iadd (-3159004103/5000000000) (-253249989/500000000) (imul_py (-5699575747/10000000000) (-5683432239/10000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-618432459/10000000000) (618432459/10000000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8645719397/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7764489909/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3159004103/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-253249989/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-285929847/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1161061381/5000000000) := imul_px (-285929847/1000000000) (-1161061381/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1044740777/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-757393687/5000000000) := imul_px (-1044740777/5000000000) (-757393687/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2378537493/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1372475941/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7018974177/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-62239217/125000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (920027276980334409717/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (46198367802705272091/1177600000000000000) := imul_nn (920027276980334409717/23552000000000000000) (46198367802705272091/1177600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (715413/524288) (803179/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1483/1024) (43883/524288) (by norm_num) hx6
  have hc6r : (387469711/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (12832499/62500000) := cos_encl2 _ (1483/1024) (isub (387469711/10000000000) (12832499/62500000) (imul_nn (609096847/5000000000) (1222475857/10000000000) pt102.1 hd6.1 (by norm_num)) (imul_px (-830723983/10000000000) (830723983/10000000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9787909037/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2506829453/2500000000) := sin_encl2 _ (1483/1024) (iadd (9787909037/10000000000) (2506829453/2500000000) (imul_nn (9890230487/10000000000) (4962498181/5000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-2046429/200000000) (2046429/200000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (387469711/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (12832499/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9787909037/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2506829453/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (6316901/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (599035401/10000000000) := imul_nn (6316901/625000000) (599035401/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (638287339/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2925540039/10000000000) := imul_nn (638287339/2500000000) (2925540039/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2429072701/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3730707553/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4465824821/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2053597321/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (999180105605995365783/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (62716197626544190869/1472000000000000000) := imul_nn (999180105605995365783/23552000000000000000) (62716197626544190869/1472000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1238585/262144) (1286343/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (9863/2048) (23879/262144) (by norm_num) hx7
  have hc7r : (61559843/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1939475689/10000000000) := cos_encl2 _ (9863/2048) (isub (61559843/5000000000) (1939475689/10000000000) (imul_nn (257288479/2500000000) (1033441459/10000000000) pt103.1 hd7.1 (by norm_num)) (imul_nx (-90603423/1000000000) (90603423/1000000000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-10040593971/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811053361/10000000000) := sin_encl2 _ (9863/2048) (iadd (-10040593971/10000000000) (-9811053361/10000000000) (imul_py (-9946456593/10000000000) (-9905190739/10000000000) pt103.2 hd7.1 (by norm_num)) (imul_px (-47068689/5000000000) (47068689/5000000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (61559843/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1939475689/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-10040593971/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9811053361/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (14304533/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (508955359/10000000000) := imul_nn (14304533/5000000000) (508955359/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2634843081/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-569943547/2500000000) := imul_px (-2634843081/10000000000) (-569943547/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1221688617/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1594074093/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3550333951/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4333371509/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8r : (1067745404496657048777/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (268079524111937644113/5888000000000000000) := imul_nn (1067745404496657048777/23552000000000000000) (268079524111937644113/5888000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1418585/1048576) (1622695/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1485/1024) (102055/1048576) (by norm_num) hx8
  have hc8r : (115593813/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169291747/10000000000) := cos_encl2 _ (1485/1024) (isub (115593813/5000000000) (2169291747/10000000000) (imul_nn (598695297/5000000000) (1203088779/10000000000) pt104.1 hd8.1 (by norm_num)) (imul_px (-120775371/1250000000) (120775371/1250000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1952650569/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10044458381/10000000000) := sin_encl2 _ (1485/1024) (iadd (1952650569/2000000000) (10044458381/10000000000) (imul_nn (9880346147/10000000000) (9927365079/10000000000) pt104.2 hd8.1 (by norm_num)) (imul_px (-58546651/5000000000) (58546651/5000000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (115593813/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2169291747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1952650569/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (10044458381/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (48601181/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (519330577/10000000000) := imul_nn (48601181/10000000000) (519330577/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (10262349/50000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2404653209/10000000000) := imul_nn (10262349/50000000) (2404653209/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4935355649/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4244850521/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2524099051/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-19287183/100000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp71 rp72 h1 h2
  have hx9r : (282056071074097405617/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (283263995285723013009/5888000000000000000) := imul_nn (282056071074097405617/5888000000000000000) (283263995285723013009/5888000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (513965/131072) (540883/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (8241/2048) (13459/131072) (by norm_num) hx9
  have hc9r : (-7146461767/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5527066081/10000000000) := cos_encl2 _ (8241/2048) (isub (-7146461767/10000000000) (-5527066081/10000000000) (imul_py (-1270702359/2000000000) (-6320016053/10000000000) pt105.1 hd9.1 (by norm_num)) (imul_nx (-198237493/2500000000) (198237493/2500000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8374637487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3514558781/5000000000) := sin_encl2 _ (8241/2048) (iadd (-8374637487/10000000000) (-3514558781/5000000000) (imul_py (-1930558337/2500000000) (-7681521701/10000000000) pt105.2 hd9.1 (by norm_num)) (imul_nx (-652404139/10000000000) (652404139/10000000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-7146461767/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-5527066081/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8374637487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3514558781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1577791677/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-212736693/2000000000) := imul_px (-1577791677/10000000000) (-212736693/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1848947599/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-338188291/2500000000) := imul_px (-1848947599/10000000000) (-338188291/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (839390993/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7426017577/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6897145701/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-410183933/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (118232448579482314347/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6453194947909008957/128000000000000000) := imul_nn (118232448579482314347/2355200000000000000) (6453194947909008957/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3260059/524288) (3372901/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (12955/2048) (56421/524288) (by norm_num) hx10
  have hc10r : (9887398137/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10036691399/10000000000) := cos_encl2 _ (12955/2048) (isub (9887398137/10000000000) (10036691399/10000000000) (imul_nn (4966559349/5000000000) (4995485419/5000000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-45720561/10000000000) (45720561/10000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-652778653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (300005691/2000000000) := sin_encl2 _ (12955/2048) (iadd (-652778653/10000000000) (300005691/2000000000) (imul_nn (422394851/10000000000) (424854951/10000000000) pt106.2 hd10.1 (by norm_num)) (imul_px (-8399793/78125000) (8399793/78125000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9887398137/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (10036691399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-652778653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (300005691/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (351650803/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2061061317/10000000000) := imul_nn (351650803/2000000000) (2061061317/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-33512459/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (7700871/250000000) := imul_px (-33512459/2500000000) (7700871/250000000) hp10 hs10 (by norm_num)
  have hS10 : (5115817987/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4743539447/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7031195537/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-185839789/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11r : (615632035495104009009/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (309134260674008186697/5888000000000000000) := imul_nn (615632035495104009009/11776000000000000000) (309134260674008186697/5888000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (2110833/1048576) (2345615/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (17/8) (117391/1048576) (by norm_num) hx11
  have hc11r : (-3107310003/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4277727089/10000000000) := cos_encl2 _ (17/8) (isub (-3107310003/5000000000) (-4277727089/10000000000) (imul_py (-1315665837/2500000000) (-5229683747/10000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-475978329/5000000000) (475978329/5000000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (7860740999/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (90923677/100000000) := sin_encl2 _ (17/8) (iadd (7860740999/10000000000) (90923677/100000000) (imul_nn (21124777/25000000) (8503197899/10000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-589169801/10000000000) (589169801/10000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3107310003/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4277727089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (7860740999/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (90923677/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1195246401/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-708220017/10000000000) := imul_px (-1195246401/10000000000) (-708220017/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (650711699/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (349743661/2000000000) := imul_nn (650711699/5000000000) (349743661/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1960285793/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (8778858877/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5729772139/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1224718319/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp109 rp110 h1 h2
  have hx12r : (1275942411812711748051/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (320351680384134296667/5888000000000000000) := imul_nn (1275942411812711748051/23552000000000000000) (320351680384134296667/5888000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (4099591/1048576) (4343289/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (8245/2048) (121849/1048576) (by norm_num) hx12
  have hc12r : (-1447442783/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2698412647/5000000000) := cos_encl2 _ (8245/2048) (isub (-1447442783/2000000000) (-2698412647/5000000000) (imul_py (-6338417199/10000000000) (-629562201/1000000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-224699179/2500000000) (224699179/2500000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-4235589453/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1736463679/2500000000) := sin_encl2 _ (8245/2048) (iadd (-4235589453/5000000000) (-1736463679/2500000000) (imul_py (-3867313907/5000000000) (-480150363/625000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-184137773/2500000000) (184137773/2500000000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1447442783/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2698412647/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-4235589453/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1736463679/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1311096499/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-209262769/2500000000) := imul_px (-1311096499/10000000000) (-209262769/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-767321039/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1077306537/10000000000) := imul_px (-767321039/5000000000) (-1077306537/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (2609475087/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (7941807801/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-7264414217/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-287753107/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1240907469/5000000000) (-652368771/10000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-9940992447/625000000) (-50188383873/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-3933289497/2500000000) (-627788307/625000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-88635426039/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-15221341389/2500000000) := iadd (-88635426039/5000000000) (-15221341389/2500000000) (iadd (-16153769409/1000000000) (-12710188161/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (56891365457/10000000000) (173887554331/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (287753107/5000000000) (2270129443/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (-2301963117/1250000000) (-3231919611/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (33774457229/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (191727753053/10000000000) := isub (33774457229/5000000000) (191727753053/10000000000) (isub (27310618007/5000000000) (173312048117/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (209262769/10000000000) (51214707/1250000000) hM hr12 (by norm_num)
  have u2 := imul_px (-33601311491/10000000000) (-5871816923/2500000000) hT hi12 (by norm_num)
  have hY := iadd (-16696024361/5000000000) (-5769387509/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-717668349/250000000) (-4562313979/2500000000) hT hr12 (by norm_num)
  have v2 := imul_nx (134663317/5000000000) (9591513/200000000) hM hi12 (by norm_num)
  have hYI := isub (-2918630961/1000000000) (-370371651/200000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-299771638827/625000000) (-4754922214663/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (81756910241/10000000000) (10947605299/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (398011275607/10000000000) (125769454773/2000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-8400327873/5000000000) (-1100965673/1250000000) hwi hi12 (by norm_num)
  have hZ := iadd (381210619861/10000000000) (620039548481/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-717668349/500000000) (-855433871/1250000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (256125439239/5000000000) (92008434147/1250000000) hw hi12 (by norm_num)
  have hZI := isub (-187605210039/2500000000) (-259547174723/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-163084781089/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-39883510997/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (35798474949/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (202716085987/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (39883510997/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (39883510997/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (35798474949/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (11/16) (3/4) (128919/5888) (3039367/16777216) (39883510997/10000000000) (35798474949/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (495/23) ≤ t) (h4 : t ≤ (1015959/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (1015959/47104) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp112 rp113 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352104558207702174903/23552000000000000000) := imul_nn (34310785437671193/2300000000000000) (352104558207702174903/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (616395/262144) (624949/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4849/2048) (4277/262144) (by norm_num) hx2
  have hc2r : (-1816455137/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7036797503/10000000000) := cos_encl2 _ (4849/2048) (isub (-1816455137/2500000000) (-7036797503/10000000000) (imul_py (-7151784967/10000000000) (-1787708271/2500000000) pt111.1 hd2.1 (by norm_num)) (imul_px (-114035581/10000000000) (114035581/10000000000) pt111.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3435901811/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7106103223/10000000000) := sin_encl2 _ (4849/2048) (iadd (3435901811/5000000000) (7106103223/10000000000) (imul_nn (3494244143/5000000000) (6989418559/10000000000) pt111.2 hd2.1 (by norm_num)) (imul_nx (-14585583/1250000000) (14585583/1250000000) pt111.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1816455137/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7036797503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3435901811/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7106103223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1080070977/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2003355741/5000000000) := imul_px (-1080070977/2500000000) (-2003355741/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (7642119/19531250) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4225315393/10000000000) := imul_nn (7642119/19531250) (4225315393/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1419929023/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2996644259/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (7642119/19531250) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4225315393/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp115 rp116 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116145042183867555041/47104000000000000000) := imul_nn (54381308289025311/2300000000000000) (1116145042183867555041/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2513693/524288) (2540771/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (617/128) (13539/524288) (by norm_num) hx3
  have hc3r : (820048711/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (266774969/2000000000) := cos_encl2 _ (617/128) (isub (820048711/10000000000) (266774969/2000000000) (imul_nn (538391101/5000000000) (538570677/5000000000) pt114.1 hd3.1 (by norm_num)) (imul_nx (-256733491/10000000000) (256733491/10000000000) pt114.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-623102171/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4955344261/5000000000) := sin_encl2 _ (617/128) (iadd (-623102171/625000000) (-4955344261/5000000000) (imul_py (-397672763/400000000) (-9938504183/10000000000) pt114.2 hd3.1 (by norm_num)) (imul_px (-27815661/10000000000) (27815661/10000000000) pt114.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (820048711/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (266774969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-623102171/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4955344261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (335875593/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (585159553/10000000000) := imul_nn (335875593/10000000000) (585159553/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2186796993/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4059220319/10000000000) := imul_px (-2186796993/5000000000) (-4059220319/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1203118337/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6578448071/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-230414529/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (83047537/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp118 rp119 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70420911641495326401/2355200000000000000) := imul_nn (68621570875388421/2300000000000000) (70420911641495326401/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4930697/1048576) (4999031/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9697/2048) (34167/1048576) (by norm_num) hx4
  have hc4r : (-101154827/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (550483707/10000000000) := cos_encl2 _ (9697/2048) (isub (-101154827/10000000000) (550483707/10000000000) (imul_nn (22460479/1000000000) (22472409/1000000000) pt117.1 hd4.1 (by norm_num)) (imul_nx (-325759617/10000000000) (325759617/10000000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-10004797089/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-79878759/80000000) := sin_encl2 _ (9697/2048) (iadd (-10004797089/10000000000) (-79878759/80000000) (imul_py (-2499368659/2500000000) (-312255229/312500000) pt117.2 hd4.1 (by norm_num)) (imul_px (-7322453/10000000000) (7322453/10000000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-101154827/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550483707/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-10004797089/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-79878759/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-35763647/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (9731273/500000000) := imul_px (-35763647/10000000000) (9731273/500000000) hp4 hc4 (by norm_num)
  have hi4 : (-884307841/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3237184057/10000000000) := imul_px (-884307841/2500000000) (-3237184057/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2989914019/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6773073531/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1999030211/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-3071088983/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp121 rp122 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (163512293207954000541/4710400000000000000) := imul_nn (159334353330883533/4600000000000000) (163512293207954000541/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3378483/1048576) (3457741/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1669/512) (39629/1048576) (by norm_num) hx5
  have hc5r : (-9974814389/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9878607731/10000000000) := cos_encl2 _ (1669/512) (isub (-9974814389/10000000000) (-9878607731/10000000000) (imul_py (-2482564241/2500000000) (-2480791289/2500000000) pt120.1 hd5.1 (by norm_num)) (imul_nx (-1782297/400000000) (1782297/400000000) pt120.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-777138487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401421709/5000000000) := sin_encl2 _ (1669/512) (iadd (-777138487/5000000000) (-401421709/5000000000) (imul_py (-294745297/2500000000) (-294534801/2500000000) pt120.2 hd5.1 (by norm_num)) (imul_nx (-187647893/5000000000) (187647893/5000000000) pt120.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9974814389/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9878607731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-777138487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-401421709/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2983166557/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1335833533/5000000000) := imul_px (-2983166557/10000000000) (-1335833533/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-464837431/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-217128807/10000000000) := imul_px (-464837431/10000000000) (-217128807/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2996661481/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (820281293/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4462897853/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-328821779/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp124 rp125 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (364070831719673946651/9420800000000000000) := imul_nn (177384187453484979/4600000000000000) (364070831719673946651/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (904157/1048576) (992291/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (463/512) (44067/1048576) (by norm_num) hx6
  have hc6r : (2923303649/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1302540169/2000000000) := cos_encl2 _ (463/512) (isub (2923303649/5000000000) (1302540169/2000000000) (imul_nn (6176924319/10000000000) (386398989/625000000) pt123.1 hd6.1 (by norm_num)) (imul_px (-330317021/10000000000) (330317021/10000000000) pt123.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (7593147443/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4059862343/5000000000) := sin_encl2 _ (463/512) (iadd (7593147443/10000000000) (4059862343/5000000000) (imul_nn (981620703/1250000000) (1571981301/2000000000) pt123.2 hd6.1 (by norm_num)) (imul_px (-259818181/10000000000) (259818181/10000000000) pt123.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2923303649/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1302540169/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (7593147443/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4059862343/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1363502083/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (84941109/500000000) := imul_nn (1363502083/10000000000) (84941109/500000000) hp6 hc6 (by norm_num)
  have hi6 : (177081713/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1059005221/5000000000) := imul_nn (177081713/1000000000) (1059005221/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1090040891/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1160045729/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2692080723/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-292551837/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp127 rp128 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (494241232281247989909/11776000000000000000) := imul_nn (192645104756383521/4600000000000000) (494241232281247989909/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4383113/1048576) (4478583/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4327/1024) (47735/1048576) (by norm_num) hx7
  have hc7r : (-635047503/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16682917/39062500) := cos_encl2 _ (4327/1024) (isub (-635047503/1250000000) (-16682917/39062500) (imul_py (-4678027077/10000000000) (-4673179699/10000000000) pt126.1 hd7.1 (by norm_num)) (imul_nx (-402352947/10000000000) (402352947/10000000000) pt126.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-282852813/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4308105027/5000000000) := sin_encl2 _ (4327/1024) (iadd (-282852813/312500000) (-4308105027/5000000000) (imul_py (-8838329179/10000000000) (-8829170891/10000000000) pt126.2 hd7.1 (by norm_num)) (imul_nx (-212960837/10000000000) (212960837/10000000000) pt126.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-635047503/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-16682917/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-282852813/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4308105027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1180518919/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-54922403/625000000) := imul_px (-1180518919/10000000000) (-54922403/625000000) hp7 hc7 (by norm_num)
  have hi7 : (-262904031/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-443214383/2500000000) := imul_px (-262904031/1250000000) (-443214383/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (635928929/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4921470197/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4795312971/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-36788311/125000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp130 rp131 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2112627349244409722193/47104000000000000000) := imul_nn (205864712626211199/4600000000000000) (2112627349244409722193/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808121/1048576) (910151/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (839/1024) (51015/1048576) (by norm_num) hx8
  have hc8r : (646349169/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7182560187/10000000000) := cos_encl2 _ (839/1024) (isub (646349169/1000000000) (7182560187/10000000000) (imul_nn (6818986043/10000000000) (3413532917/5000000000) pt129.1 hd8.1 (by norm_num)) (imul_px (-355494353/10000000000) (355494353/10000000000) pt129.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (6966130281/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3819537319/5000000000) := sin_encl2 _ (839/1024) (iadd (6966130281/10000000000) (3819537319/5000000000) (imul_nn (456142413/625000000) (7306926311/10000000000) pt129.2 hd8.1 (by norm_num)) (imul_px (-332148327/10000000000) (332148327/10000000000) pt129.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (646349169/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7182560187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (6966130281/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3819537319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (119318057/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (754974239/5000000000) := imul_nn (119318057/1000000000) (754974239/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (128596921/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (100369931/625000000) := imul_nn (128596921/1000000000) (100369931/625000000) hp8 hs8 (by norm_num)
  have hS8 : (874565043/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (257256747/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-3509343761/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-10446453/78125000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp133 rp134 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2232290084366833954449/47104000000000000000) := imul_nn (54381308289048279/1150000000000000) (2232290084366833954449/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3466053/1048576) (3573947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (6875/2048) (53947/1048576) (by norm_num) hx9
  have hc9r : (-4939485027/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2411543293/2500000000) := cos_encl2 _ (6875/2048) (isub (-4939485027/5000000000) (-2411543293/2500000000) (imul_py (-2442258997/2500000000) (-4878053619/5000000000) pt132.1 hd9.1 (by norm_num)) (imul_nx (-54967033/5000000000) (54967033/5000000000) pt132.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1319700571/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-203922631/1250000000) := sin_encl2 _ (6875/2048) (iadd (-1319700571/5000000000) (-203922631/1250000000) (imul_py (-267100633/1250000000) (-1066988563/5000000000) pt132.2 hd9.1 (by norm_num)) (imul_nx (-251298039/5000000000) (251298039/5000000000) pt132.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4939485027/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2411543293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1319700571/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-203922631/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-950605007/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1618201329/10000000000) := imul_px (-950605007/5000000000) (-1618201329/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-101590669/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-68418401/2500000000) := imul_px (-101590669/2000000000) (-68418401/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (2471615201/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2406608673/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2008648553/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-402704897/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp136 rp137 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (50855044532479222077/1024000000000000000) := imul_nn (22795592420631789/460000000000000) (50855044532479222077/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2921891/524288) (2978397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (2881/512) (28253/524288) (by norm_num) hx10
  have hc10r : (758267133/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1031469917/1250000000) := cos_encl2 _ (2881/512) (isub (758267133/1000000000) (1031469917/1250000000) (imul_nn (1582292671/2000000000) (7922967311/10000000000) pt135.1 hd10.1 (by norm_num)) (imul_nx (-13151681/400000000) (13151681/400000000) pt135.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-51002461/78125000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5665545169/10000000000) := sin_encl2 _ (2881/512) (iadd (-51002461/78125000) (-5665545169/10000000000) (imul_py (-3050679801/5000000000) (-243700023/400000000) pt135.2 hd10.1 (by norm_num)) (imul_px (-213477703/5000000000) (213477703/5000000000) pt135.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (758267133/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1031469917/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-51002461/78125000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5665545169/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (583837159/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (733697233/5000000000) := imul_nn (583837159/5000000000) (733697233/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-580458841/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-872451317/10000000000) := imul_px (-580458841/5000000000) (-872451317/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3639289519/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1570152953/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1294553697/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-496654181/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp139 rp140 h1 h2
  have hx11r : (118695816003472983/2300000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2436163283457866438217/47104000000000000000) := imul_nn (118695816003472983/2300000000000000) (2436163283457866438217/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1406547/1048576) (1524141/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1431/1024) (58797/1048576) (by norm_num) hx11
  have hc11r : (233929281/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2277016427/10000000000) := cos_encl2 _ (1431/1024) (isub (233929281/2000000000) (2277016427/10000000000) (imul_nn (430493931/2500000000) (431171777/2500000000) pt138.1 hd11.1 (by norm_num)) (imul_px (-552329319/10000000000) (552329319/10000000000) pt138.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9737955827/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4973429337/5000000000) := sin_encl2 _ (1431/1024) (iadd (9737955827/10000000000) (4973429337/5000000000) (imul_nn (9834664533/10000000000) (615634373/625000000) pt138.2 hd11.1 (by norm_num)) (imul_px (-48354353/5000000000) (48354353/5000000000) pt138.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (233929281/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2277016427/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9737955827/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4973429337/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (8334751/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (376983263/10000000000) := imul_nn (8334751/500000000) (376983263/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (10842411/78125000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (411700943/2500000000) := imul_nn (10842411/78125000) (411700943/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (3805984539/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (266303803/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-189519309/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-836467133/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2227843/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1301081/8388608) := rpow_mid 12 (by norm_num) rp142 rp143 h1 h2
  have hx12r : (246005758328919237/4600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2524563275012873943387/47104000000000000000) := imul_nn (246005758328919237/4600000000000000) (2524563275012873943387/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3370017/1048576) (3491807/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6701/2048) (60895/1048576) (by norm_num) hx12
  have hc12r : (-9990628153/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9822903241/10000000000) := cos_encl2 _ (6701/2048) (isub (-9990628153/10000000000) (-9822903241/10000000000) (imul_py (-9915125609/10000000000) (-1979681157/2000000000) pt141.1 hd12.1 (by norm_num)) (imul_nx (-4718909/625000000) (4718909/625000000) pt141.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-75036811/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-361052973/5000000000) := sin_encl2 _ (6701/2048) (iadd (-75036811/400000000) (-361052973/5000000000) (imul_py (-260021859/2000000000) (-648958463/5000000000) pt141.2 hd12.1 (by norm_num)) (imul_nx (-28790549/500000000) (28790549/500000000) pt141.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9990628153/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9822903241/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-75036811/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-361052973/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-309911167/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-81523829/625000000) := imul_px (-309911167/2000000000) (-81523829/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-145478501/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-95888297/10000000000) := imul_px (-145478501/5000000000) (-95888297/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (70513397/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (5353213811/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2040671591/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-93235543/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1338303453/10000000000) (-211540191/5000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-88028136419/10000000000) (-20065910341/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-929733501/500000000) (-244571487/156250000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-26990277473/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-36141565891/10000000000) := iadd (-26990277473/2500000000) (-36141565891/10000000000) (iadd (-1396350623/156250000) (-20488990723/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (48562269933/10000000000) (115460380227/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (174816643/10000000000) (255083949/2500000000) hM hI12 (by norm_num)
  have f3 := icmul (-436435503/1250000000) (-287664891/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (48692593701/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (14847130951/1250000000) := isub (48692593701/10000000000) (14847130951/1250000000) (isub (47541934137/10000000000) (1801336931/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (244571487/10000000000) (387388959/10000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-6275483713/10000000000) (-2063682913/10000000000) hT hi12 (by norm_num)
  have hY := iadd (-3015456113/5000000000) (-838146977/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-33421475811/10000000000) (-2807255329/1000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (3595811/2000000000) (72739251/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-16747107531/5000000000) (-5618106469/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-581749998077/1250000000) (-72394668781/156250000) hm hsq (by norm_num)
  have hwi := imul_nn (26902173913/2500000000) (2696052883/200000000) hT h2s (by norm_num)
  have g1 := imul_nx (604353597257/10000000000) (360581641613/5000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-3922177321/10000000000) (-64490091/625000000) hwi hi12 (by norm_num)
  have hZ := iadd (18763481873/312500000) (72013144177/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-10444211191/5000000000) (-2807255329/2000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (5553441201/1250000000) (33852847071/2500000000) hw hi12 (by norm_num)
  have hZI := isub (-78149905333/5000000000) (-58463806253/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-102953300277/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-28125196987/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (61652444521/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (27023631297/2000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (28125196987/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (28125196987/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (61652444521/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (3/4) (13/16) (1015959/47104) (1301081/8388608) (28125196987/10000000000) (61652444521/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

end RB2_H2_c8
end EM

#print axioms EM.RB2_H2_c8.tile0
#print axioms EM.RB2_H2_c8.tile1
#print axioms EM.RB2_H2_c8.tile2
#print axioms EM.RB2_H2_c8.tile3
#print axioms EM.RB2_H2_c8.tile4
#print axioms EM.RB2_H2_c8.tile5
#print axioms EM.RB2_H2_c8.tile6
#print axioms EM.RB2_H2_c8.tile7
