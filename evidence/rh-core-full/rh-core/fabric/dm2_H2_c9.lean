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
namespace RB2_H2_c9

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

theorem pt0 : ((-7373277489/10000000000) ≤ Real.cos (4915/2048) ∧ Real.cos (4915/2048) ≤ (-460829843/625000000)) ∧ ((1688837971/2500000000) ≤ Real.sin (4915/2048) ∧ Real.sin (4915/2048) ≤ (1351070377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 13 16 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 12 16 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((792607563/5000000000) ≤ Real.cos (9977/2048) ∧ Real.cos (9977/2048) ≤ (1585215127/10000000000)) ∧ ((-9873555237/10000000000) ≤ Real.sin (9977/2048) ∧ Real.sin (9977/2048) ≤ (-2468388809/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 13 16 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 12 16 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((873044183/10000000000) ≤ Real.cos (4915/1024) ∧ Real.cos (4915/1024) ≤ (109130523/1250000000)) ∧ ((-1992363359/2000000000) ≤ Real.sin (4915/1024) ∧ Real.sin (4915/1024) ≤ (-4980908397/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 13 16 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 12 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2453640623/2500000000) ≤ Real.cos (6829/2048) ∧ Real.cos (6829/2048) ≤ (-9814562491/10000000000)) ∧ ((-1916862827/10000000000) ≤ Real.sin (6829/2048) ∧ Real.sin (6829/2048) ≤ (-958431413/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 13 16 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 12 16 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((550125969/1000000000) ≤ Real.cos (253/256) ∧ Real.cos (253/256) ≤ (5501259691/10000000000)) ∧ ((1670163367/2000000000) ≤ Real.sin (253/256) ∧ Real.sin (253/256) ≤ (2087704209/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 13 16 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 12 16 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3857150597/10000000000) ≤ Real.cos (1105/256) ∧ Real.cos (1105/256) ≤ (-964287649/2500000000)) ∧ ((-9226179561/10000000000) ≤ Real.sin (1105/256) ∧ Real.sin (1105/256) ≤ (-230654489/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 13 16 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 12 16 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((760747433/1250000000) ≤ Real.cos (1877/2048) ∧ Real.cos (1877/2048) ≤ (1217195893/2000000000)) ∧ ((7934787581/10000000000) ≤ Real.sin (1877/2048) ∧ Real.sin (1877/2048) ≤ (3967393791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 13 16 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 12 16 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-593687603/625000000) ≤ Real.cos (7085/2048) ∧ Real.cos (7085/2048) ≤ (-9499001647/10000000000)) ∧ ((-3125534787/10000000000) ≤ Real.sin (7085/2048) ∧ Real.sin (7085/2048) ≤ (-1562767393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (13/16) 13 16 (2814475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 12 16 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4265728779/5000000000) ≤ Real.cos (367/64) ∧ Real.cos (367/64) ≤ (8531457559/10000000000)) ∧ ((-521672617/1000000000) ≤ Real.sin (367/64) ∧ Real.sin (367/64) ≤ (-5216726169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (13/16) 13 16 (2583565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 12 16 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((76850233/1250000000) ≤ Real.cos (3091/2048) ∧ Real.cos (3091/2048) ≤ (122960373/2000000000)) ∧ ((62381769/62500000) ≤ Real.sin (3091/2048) ∧ Real.sin (3091/2048) ≤ (9981083041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (13/16) 13 16 (1195523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (2777639/16777216) :=
  rpow_hi 11 (by norm_num) (3/4) 12 16 (2777639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-226983567/312500000) ≤ Real.cos (2441/1024) ∧ Real.cos (2441/1024) ≤ (-7263474143/10000000000)) ∧ ((6873277483/10000000000) ≤ Real.sin (2441/1024) ∧ Real.sin (2441/1024) ≤ (1718319371/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 14 16 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 13 16 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((1329196041/10000000000) ≤ Real.cos (2481/512) ∧ Real.cos (2481/512) ≤ (664598021/5000000000)) ∧ ((-2477817057/2500000000) ≤ Real.sin (2481/512) ∧ Real.sin (2481/512) ≤ (-9911268227/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 14 16 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 13 16 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((275805663/5000000000) ≤ Real.cos (2441/512) ∧ Real.cos (2441/512) ≤ (551611327/10000000000)) ∧ ((-9984774657/10000000000) ≤ Real.sin (2441/512) ∧ Real.sin (2441/512) ≤ (-19501513/19531250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 14 16 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 13 16 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-2469919757/2500000000) ≤ Real.cos (211/64) ∧ Real.cos (211/64) ≤ (-9879679027/10000000000)) ∧ ((-1546590547/10000000000) ≤ Real.sin (211/64) ∧ Real.sin (211/64) ≤ (-773295273/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 14 16 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 13 16 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2923488057/5000000000) ≤ Real.cos (969/1024) ∧ Real.cos (969/1024) ≤ (1169395223/2000000000)) ∧ ((8112513193/10000000000) ≤ Real.sin (969/1024) ∧ Real.sin (969/1024) ≤ (4056256597/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 14 16 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 13 16 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-106799817/250000000) ≤ Real.cos (8747/2048) ∧ Real.cos (8747/2048) ≤ (-4271992679/10000000000)) ∧ ((-2260393751/2500000000) ≤ Real.sin (8747/2048) ∧ Real.sin (8747/2048) ≤ (-9041575003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 14 16 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 13 16 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((3231143599/5000000000) ≤ Real.cos (889/1024) ∧ Real.cos (889/1024) ≤ (6462287199/10000000000)) ∧ ((7631437883/10000000000) ≤ Real.sin (889/1024) ∧ Real.sin (889/1024) ≤ (1907859471/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 14 16 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((8:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 8 (by norm_num) (13/16) 13 16 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4823347261/5000000000) ≤ Real.cos (1745/512) ∧ Real.cos (1745/512) ≤ (-9646694521/10000000000)) ∧ ((-1317315909/5000000000) ≤ Real.sin (1745/512) ∧ Real.sin (1745/512) ≤ (-2634631817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 14 16 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((9:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (175905/1048576) :=
  rpow_hi 9 (by norm_num) (13/16) 13 16 (175905/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((8239093913/10000000000) ≤ Real.cos (5817/1024) ∧ Real.cos (5817/1024) ≤ (4119546957/5000000000)) ∧ ((-708401937/1250000000) ≤ Real.sin (5817/1024) ∧ Real.sin (5817/1024) ≤ (-1133443099/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (7/8) 14 16 (2237275/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((10:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1291785/8388608) :=
  rpow_hi 10 (by norm_num) (13/16) 13 16 (1291785/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1173999579/10000000000) ≤ Real.cos (93/64) ∧ Real.cos (93/64) ≤ (58699979/500000000)) ∧ ((9930847143/10000000000) ≤ Real.sin (93/64) ∧ Real.sin (93/64) ≤ (1241355893/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2058263/16777216) ≤ (((11:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (7/8) 14 16 (2058263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((11:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2391051/16777216) :=
  rpow_hi 11 (by norm_num) (13/16) 13 16 (2391051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-7691089939/10000000000) ≤ Real.cos (2507/1024) ∧ Real.cos (2507/1024) ≤ (-3845544969/5000000000)) ∧ ((3195588191/5000000000) ≤ Real.sin (2507/1024) ∧ Real.sin (2507/1024) ≤ (6391176383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((292090821/1250000000) ≤ Real.cos (5067/1024) ∧ Real.cos (5067/1024) ≤ (2336726569/10000000000)) ∧ ((-9723153241/10000000000) ≤ Real.sin (5067/1024) ∧ Real.sin (5067/1024) ≤ (-243078831/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((73414919/400000000) ≤ Real.cos (10029/2048) ∧ Real.cos (10029/2048) ≤ (114710811/625000000)) ∧ ((-9830127469/10000000000) ≤ Real.sin (10029/2048) ∧ Real.sin (10029/2048) ≤ (-2457531867/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-9536446479/10000000000) ≤ Real.cos (1765/512) ∧ Real.cos (1765/512) ≤ (-4768223239/5000000000)) ∧ ((-3009350189/10000000000) ≤ Real.sin (1765/512) ∧ Real.sin (1765/512) ≤ (-752337547/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((4412820013/10000000000) ≤ Real.cos (2281/2048) ∧ Real.cos (2281/2048) ≤ (2206410007/5000000000)) ∧ ((1794736967/2000000000) ≤ Real.sin (2281/2048) ∧ Real.sin (2281/2048) ≤ (2243421209/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-1284205661/5000000000) ≤ Real.cos (9119/2048) ∧ Real.cos (9119/2048) ≤ (-2568411321/10000000000)) ∧ ((-2416134093/2500000000) ≤ Real.sin (9119/2048) ∧ Real.sin (9119/2048) ≤ (-9664536371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((4871161599/10000000000) ≤ Real.cos (2175/2048) ∧ Real.cos (2175/2048) ≤ (761119/1562500)) ∧ ((1746674379/2000000000) ≤ Real.sin (2175/2048) ∧ Real.sin (2175/2048) ≤ (1091671487/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-4454011377/5000000000) ≤ Real.cos (925/256) ∧ Real.cos (925/256) ≤ (-8908022753/10000000000)) ∧ ((-4543911381/10000000000) ≤ Real.sin (925/256) ∧ Real.sin (925/256) ≤ (-227195569/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((9259740333/10000000000) ≤ Real.cos (12075/2048) ∧ Real.cos (12075/2048) ≤ (4629870167/5000000000)) ∧ ((-943967987/2500000000) ≤ Real.sin (12075/2048) ∧ Real.sin (12075/2048) ≤ (-3775871947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-1062488407/10000000000) ≤ Real.cos (3435/2048) ∧ Real.cos (3435/2048) ≤ (-531244203/5000000000)) ∧ ((9943395717/10000000000) ≤ Real.sin (3435/2048) ∧ Real.sin (3435/2048) ≤ (4971697859/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-456458991/500000000) ≤ Real.cos (7295/2048) ∧ Real.cos (7295/2048) ≤ (-9129179819/10000000000)) ∧ ((-4081430611/10000000000) ≤ Real.sin (7295/2048) ∧ Real.sin (7295/2048) ≤ (-408143061/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (2227843/16777216) ≤ (((12:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (13/16) 13 16 (2227843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((12:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1301081/8388608) :=
  rpow_hi 12 (by norm_num) (3/4) 12 16 (1301081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((5509560857/10000000000) ≤ Real.cos (5423/1024) ∧ Real.cos (5423/1024) ≤ (2754780429/5000000000)) ∧ ((-2086335591/2500000000) ≤ Real.sin (5423/1024) ∧ Real.sin (5423/1024) ≤ (-8345342363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (2087567/16777216) ≤ (((13:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (13/16) 13 16 (2087567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((13:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1225273/8388608) :=
  rpow_hi 13 (by norm_num) (3/4) 12 16 (1225273/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 8 8 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((7:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3056747/16777216) :=
  rpow_hi 7 (by norm_num) (7/8) 7 8 (3056747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 8 (by norm_num) (1) 8 8 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((8:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 8 (by norm_num) (7/8) 7 8 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 9 (by norm_num) (1) 8 8 (1864133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((9:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1226671/8388608) :=
  rpow_hi 9 (by norm_num) (7/8) 7 8 (1226671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (1677719/16777216) ≤ (((10:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 10 (by norm_num) (1) 8 8 (1677719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((10:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (69915/524288) :=
  rpow_hi 10 (by norm_num) (7/8) 7 8 (69915/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((-4044818897/5000000000) ≤ Real.cos (5147/2048) ∧ Real.cos (5147/2048) ≤ (-8089637793/10000000000)) ∧ ((2939292447/5000000000) ≤ Real.sin (5147/2048) ∧ Real.sin (5147/2048) ≤ (1175716979/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((103740927/312500000) ≤ Real.cos (1293/256) ∧ Real.cos (1293/256) ≤ (663941933/2000000000)) ∧ ((-9432896043/10000000000) ≤ Real.sin (1293/256) ∧ Real.sin (1293/256) ≤ (-4716448021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((1544223963/5000000000) ≤ Real.cos (5147/1024) ∧ Real.cos (5147/1024) ≤ (3088447927/10000000000)) ∧ ((-2377781127/2500000000) ≤ Real.sin (5147/1024) ∧ Real.sin (5147/1024) ≤ (-9511124507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-8977931097/10000000000) ≤ Real.cos (921/256) ∧ Real.cos (921/256) ≤ (-1122241387/1250000000)) ∧ ((-4404174523/10000000000) ≤ Real.sin (921/256) ∧ Real.sin (921/256) ≤ (-2202087261/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((1429926939/5000000000) ≤ Real.cos (2623/2048) ∧ Real.cos (2623/2048) ≤ (2859853879/10000000000)) ∧ ((4791169893/5000000000) ≤ Real.sin (2623/2048) ∧ Real.sin (2623/2048) ≤ (9582339787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-48770143/625000000) ≤ Real.cos (9491/2048) ∧ Real.cos (9491/2048) ≤ (-780322287/10000000000)) ∧ ((-996950837/1000000000) ≤ Real.sin (9491/2048) ∧ Real.sin (9491/2048) ≤ (-9969508369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((3092922221/10000000000) ≤ Real.cos (2573/2048) ∧ Real.cos (2573/2048) ≤ (1546461111/5000000000)) ∧ ((9509670453/10000000000) ≤ Real.sin (2573/2048) ∧ Real.sin (2573/2048) ≤ (4754835227/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-7792958223/10000000000) ≤ Real.cos (7821/2048) ∧ Real.cos (7821/2048) ≤ (-3896479111/5000000000)) ∧ ((-6266562227/10000000000) ≤ Real.sin (7821/2048) ∧ Real.sin (7821/2048) ≤ (-3133281113/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((9851852453/10000000000) ≤ Real.cos (12515/2048) ∧ Real.cos (12515/2048) ≤ (4925926227/5000000000)) ∧ ((-1714935347/10000000000) ≤ Real.sin (12515/2048) ∧ Real.sin (12515/2048) ≤ (-857467673/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-324121151/1000000000) ≤ Real.cos (3893/2048) ∧ Real.cos (3893/2048) ≤ (-3241211509/10000000000)) ∧ ((946015581/1000000000) ≤ Real.sin (3893/2048) ∧ Real.sin (3893/2048) ≤ (9460155811/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (1015959/47104) ≤ t) (h4 : t ≤ (509079/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1015959/47104) ≤ t ∧ t ≤ (509079/23552) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (352104558206777652213/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (176433336766364405943/11776000000000000000) := imul_nn (352104558206777652213/23552000000000000000) (176433336766364405943/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2499511/1048576) (2533449/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4915/2048) (16969/1048576) (by norm_num) hx2
  have hc2r : (-748259867/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7262990827/10000000000) := cos_encl2 _ (4915/2048) (isub (-748259867/1000000000) (-7262990827/10000000000) (imul_py (-7373277489/10000000000) (-921539001/1250000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-109321181/10000000000) (109321181/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1658786577/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3437336447/5000000000) := sin_encl2 _ (4915/2048) (iadd (1658786577/2500000000) (3437336447/5000000000) (imul_nn (6754467317/10000000000) (1351070377/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-119321009/10000000000) (119321009/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-748259867/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7262990827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1658786577/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3437336447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-889836197/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2067752321/5000000000) := imul_px (-889836197/2000000000) (-2067752321/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3778013633/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4087706059/10000000000) := imul_nn (3778013633/10000000000) (4087706059/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1110163803/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2932247679/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3778013633/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4087706059/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (558072521091008746851/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (559280445303325341921/23552000000000000000) := imul_nn (558072521091008746851/23552000000000000000) (559280445303325341921/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5081165/1048576) (5135283/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (9977/2048) (27059/1048576) (by norm_num) hx3
  have hc3r : (1329895543/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (920003447/5000000000) := cos_encl2 _ (9977/2048) (isub (1329895543/10000000000) (920003447/5000000000) (imul_nn (158468731/1000000000) (1585215127/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-254791767/10000000000) (254791767/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-38728369/39062500) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9829360497/10000000000) := sin_encl2 _ (9977/2048) (iadd (-38728369/39062500) (-9829360497/10000000000) (imul_py (-9873555237/10000000000) (-2467566931/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-40907227/10000000000) (40907227/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1329895543/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (920003447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-38728369/39062500) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9829360497/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (108939737/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (807195379/10000000000) := imul_nn (108939737/2000000000) (807195379/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4349390379/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2012954991/5000000000) := imul_px (-4349390379/10000000000) (-2012954991/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (60955177/100000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6671690737/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-285688373/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (61796077/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (704209116414027725361/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35286667353250278081/1177600000000000000) := imul_nn (704209116414027725361/23552000000000000000) (35286667353250278081/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2499511/524288) (2533449/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (4915/1024) (16969/524288) (by norm_num) hx4
  have hc4r : (275082373/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (149433293/1250000000) := cos_encl2 _ (4915/1024) (isub (275082373/5000000000) (149433293/1250000000) (imul_nn (436293453/5000000000) (109130523/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-4030277/125000000) (4030277/125000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-312189799/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1985668459/2000000000) := sin_encl2 _ (4915/1024) (iadd (-312189799/312500000) (-1985668459/2000000000) (imul_py (-1992363359/2000000000) (-2489149767/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-28256773/10000000000) (28256773/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (275082373/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (149433293/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-312189799/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1985668459/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (89184387/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (422661351/10000000000) := imul_nn (89184387/5000000000) (422661351/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3532025811/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-321886537/1000000000) := imul_px (-3532025811/10000000000) (-321886537/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3136943237/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (886794011/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4103402557/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-3157069293/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1635122932077687912153/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (81933104302449227421/2355200000000000000) := imul_nn (1635122932077687912153/47104000000000000000) (81933104302449227421/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (54013/16384) (55251/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (6829/2048) (619/16384) (by norm_num) hx5
  have hc5r : (-988698303/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1216892171/1250000000) := cos_encl2 _ (6829/2048) (isub (-988698303/1000000000) (-1216892171/1250000000) (imul_py (-2453640623/2500000000) (-4903778953/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-36210269/5000000000) (36210269/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1143832237/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544693127/10000000000) := sin_encl2 _ (6829/2048) (iadd (-1143832237/5000000000) (-1544693127/10000000000) (imul_py (-1916862827/10000000000) (-957747387/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-370801647/10000000000) (370801647/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-988698303/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1216892171/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1143832237/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1544693127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2956898843/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2632865541/10000000000) := imul_px (-2956898843/10000000000) (-2632865541/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-85521443/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-417761881/10000000000) := imul_px (-85521443/1250000000) (-417761881/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3316987631/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4461486547/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4787574101/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1787415587/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1820354158596516624039/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (182429423767120418331/4710400000000000000) := imul_nn (1820354158596516624039/47104000000000000000) (182429423767120418331/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (496139/524288) (540149/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (253/256) (22005/524288) (by norm_num) hx6
  have hc6r : (5145920369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5851753551/10000000000) := cos_encl2 _ (253/256) (isub (5145920369/10000000000) (5851753551/10000000000) (imul_nn (5496414229/10000000000) (5501259691/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-17524693/500000000) (17524693/500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8112567001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (536356959/625000000) := sin_encl2 _ (253/256) (iadd (8112567001/10000000000) (536356959/625000000) (imul_nn (8343461509/10000000000) (2087704209/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57723627/2500000000) (57723627/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5145920369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5851753551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8112567001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (536356959/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1200093111/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (763207843/5000000000) := imul_nn (1200093111/10000000000) (763207843/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (47298807/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1119259269/5000000000) := imul_nn (47298807/250000000) (1119259269/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2258540371/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5987902233/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2895621821/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-334078159/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1976964929123137834461/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (247655498192845819029/5888000000000000000) := imul_nn (1976964929123137834461/47104000000000000000) (247655498192845819029/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4478321/1048576) (4573839/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1105/256) (47759/1048576) (by norm_num) hx7
  have hc7r : (-4277371077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107279041/312500000) := cos_encl2 _ (1105/256) (isub (-4277371077/10000000000) (-107279041/312500000) (imul_py (-3857150597/10000000000) (-120410931/312500000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-1313189/31250000) (1313189/31250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9401859393/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1808185987/2000000000) := sin_encl2 _ (1105/256) (iadd (-9401859393/10000000000) (-1808185987/2000000000) (imul_py (-9226179561/10000000000) (-9216609767/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-21959979/1250000000) (21959979/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4277371077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-107279041/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9401859393/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1808185987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-19878503/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-706354017/10000000000) := imul_px (-19878503/200000000) (-706354017/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1092346717/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-465061803/2500000000) := imul_px (-1092346717/5000000000) (-465061803/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (440394449/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (660193527/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1016063051/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-399569981/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2112627349242554581059/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1058600020597282820433/23552000000000000000) := imul_nn (2112627349242554581059/47104000000000000000) (1058600020597282820433/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (910105/1048576) (1011943/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1877/2048) (50919/1048576) (by norm_num) hx8
  have hc8r : (1423372353/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6471293881/10000000000) := cos_encl2 _ (1877/2048) (isub (1423372353/2500000000) (6471293881/10000000000) (imul_nn (1519700957/2500000000) (1217195893/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-24082151/625000000) (24082151/625000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (953737011/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8230323613/10000000000) := sin_encl2 _ (1877/2048) (iadd (953737011/1250000000) (8230323613/10000000000) (imul_nn (7925432119/10000000000) (3967393791/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-295536031/10000000000) (295536031/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1423372353/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6471293881/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (953737011/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8230323613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1051035767/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (680211519/5000000000) := imul_nn (1051035767/10000000000) (680211519/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (44015701/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1730213781/10000000000) := imul_nn (44015701/312500000) (1730213781/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4574191359/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3320985627/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-3671812823/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1466346067/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (558072521091244449339/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1118560890606199130769/23552000000000000000) := imul_nn (558072521091244449339/11776000000000000000) (1118560890606199130769/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3573535/1048576) (3681505/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7085/2048) (53985/1048576) (by norm_num) hx9
  have hc9r : (-9659917019/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1865099437/2000000000) := cos_encl2 _ (7085/2048) (isub (-9659917019/10000000000) (-1865099437/2000000000) (imul_py (-593687603/625000000) (-2371603139/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-160915371/10000000000) (160915371/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1807291207/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1316172433/5000000000) := sin_encl2 _ (7085/2048) (iadd (-1807291207/5000000000) (-1316172433/5000000000) (imul_py (-3125534787/10000000000) (-3121392493/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-489047627/10000000000) (489047627/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9659917019/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1865099437/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1807291207/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1316172433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-232381651/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-782203039/5000000000) := imul_px (-232381651/1250000000) (-782203039/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-695627201/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-441591073/10000000000) := imul_px (-695627201/10000000000) (-441591073/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2715138151/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (634695647/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-545930003/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-95396857/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (233933204849218704249/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25482559055581957437/512000000000000000) := imul_nn (233933204849218704249/4710400000000000000) (25482559055581957437/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2978173/524288) (3034755/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (367/64) (28291/524288) (by norm_num) hx10
  have hc10r : (4118769013/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4406478139/5000000000) := cos_encl2 _ (367/64) (isub (4118769013/5000000000) (4406478139/5000000000) (imul_nn (1703807349/2000000000) (8531457559/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-281498719/10000000000) (281498719/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5677090447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4748766943/10000000000) := sin_encl2 _ (367/64) (iadd (-5677090447/10000000000) (-4748766943/10000000000) (imul_py (-521672617/1000000000) (-260456561/500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-460364277/10000000000) (460364277/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4118769013/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4406478139/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5677090447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4748766943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (63425943/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1567191037/10000000000) := imul_nn (63425943/500000000) (1567191037/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-504773029/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-73127437/1000000000) := imul_px (-504773029/5000000000) (-73127437/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (3983657011/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6644756213/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-2688493041/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-263921151/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1218081641728004124603/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1220718127581376008777/23552000000000000000) := imul_nn (1218081641728004124603/23552000000000000000) (1220718127581376008777/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1523857/1048576) (1641327/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3091/2048) (58735/1048576) (by norm_num) hx11
  have hc11r : (438051/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (58694143/500000000) := cos_encl2 _ (3091/2048) (isub (438051/80000000) (58694143/500000000) (imul_nn (61383737/1000000000) (122960373/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-111816199/2000000000) (111816199/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9930987291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10015520591/10000000000) := sin_encl2 _ (3091/2048) (iadd (9930987291/10000000000) (10015520591/10000000000) (imul_nn (9965424841/10000000000) (9981083041/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-688751/200000000) (688751/200000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (438051/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (58694143/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9930987291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10015520591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (3901869/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (38869653/2000000000) := imul_nn (3901869/5000000000) (38869653/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1415338959/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (414542863/2500000000) := imul_nn (1415338959/10000000000) (414542863/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (3991460749/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3419552239/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-3961647123/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-490520029/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-42744403/250000000) (-74839889/1000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-1712628529/200000000) (-21159487013/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (42920559/5000000000) (427566183/2000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-21813840363/2500000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-4942513747/2500000000) := iadd (-21813840363/2500000000) (-4942513747/2500000000) (iadd (-8734120257/1000000000) (-21907885903/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (86089514077/10000000000) (73913987529/5000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (18394501/1000000000) (990411781/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (15568728549/10000000000) (4559971493/2500000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (16714804081/2500000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (132075301499/10000000000) := isub (16714804081/2500000000) (132075301499/10000000000) (isub (10637387787/1250000000) (4613875939/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-48587067/10000000000) (-1829/12500000) hM hr11 (by norm_num)
  have u2 := imul_nn (15263314723/5000000000) (7168310671/2000000000) hT hi11 (by norm_num)
  have hY := iadd (30478042379/10000000000) (7168018031/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (84157161/5000000000) (4200858543/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-414542863/10000000000) (-132688027/5000000000) hM hi11 (by norm_num)
  have hYI := isub (54211297/1250000000) (2307700703/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-29213498469/62500000) (-930674996923/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (107842115319/10000000000) (67547209367/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-90841483873/10000000000) (-3631371919/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (15263314723/10000000000) (22400970847/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-1511563383/200000000) (1173099933/625000000) g1 g2 (by norm_num)
  have g3 := imul_nn (84157161/10000000000) (262553659/1000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-77505582679/1000000000) (-20581571583/312500000) hw hi11 (by norm_num)
  have hZI := isub (658694447817/10000000000) (38884068169/500000000) g3 g4 (by norm_num)
  have hPR2 : (-52873984209/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-6973376449/2000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (34770812537/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (4304686931/312500000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6973376449/2000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (6973376449/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (34770812537/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (3/4) (13/16) (509079/23552) (2777639/16777216) (6973376449/2000000000) (34770812537/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (495/23) ≤ t) (h4 : t ≤ (509079/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (509079/23552) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (176433336766364405943/11776000000000000000) := imul_nn (34310785437671193/2300000000000000) (176433336766364405943/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (616395/262144) (633397/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (2441/1024) (8501/262144) (by norm_num) hx2
  have hc2r : (-7486365883/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-439797699/625000000) := cos_encl2 _ (2441/1024) (isub (-7486365883/10000000000) (-439797699/625000000) (imul_py (-226983567/312500000) (-7259654923/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-222891739/10000000000) (222891739/10000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6634118107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (710882281/1000000000) := sin_encl2 _ (2441/1024) (iadd (6634118107/10000000000) (710882281/1000000000) (imul_nn (6869663433/10000000000) (1718319371/2500000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-117772663/5000000000) (117772663/5000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7486365883/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-439797699/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6634118107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (710882281/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4262695329/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5995033/15625000) := imul_px (-4262695329/10000000000) (-5995033/15625000) hp2 hc2 (by norm_num)
  have hi2 : (904319351/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4047724391/10000000000) := imul_nn (904319351/2500000000) (4047724391/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5737304671/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9629967/15625000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (904319351/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4047724391/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (559280445303325341921/23552000000000000000) := imul_nn (54381308289025311/2300000000000000) (559280445303325341921/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5027225/1048576) (5134951/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2481/512) (53863/1048576) (by norm_num) hx3
  have hc3r : (204580689/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1838315687/10000000000) := cos_encl2 _ (2481/512) (isub (204580689/2500000000) (1838315687/10000000000) (imul_nn (1327442401/10000000000) (664598021/5000000000) pt33.1 hd3.1 (by norm_num)) (imul_nx (-101823929/2000000000) (101823929/2000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9979546051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2457478559/2500000000) := sin_encl2 _ (2481/512) (iadd (-9979546051/10000000000) (-2457478559/2500000000) (imul_py (-2477817057/2500000000) (-9898192059/10000000000) pt33.2 hd3.1 (by norm_num)) (imul_px (-68277823/10000000000) (68277823/10000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (204580689/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1838315687/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9979546051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2457478559/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (78231809/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (752937983/10000000000) := imul_nn (78231809/2500000000) (752937983/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1021856491/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3758966587/10000000000) := imul_px (-1021856491/2500000000) (-3758966587/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6050231907/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6916116863/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-5876857/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (72189451/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35286667353250278081/1177600000000000000) := imul_nn (68621570875388421/2300000000000000) (35286667353250278081/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4931161/1048576) (5067175/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2441/512) (68007/1048576) (by norm_num) hx4
  have hc4r : (-19425329/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1199189157/10000000000) := cos_encl2 _ (2441/512) (isub (-19425329/2000000000) (1199189157/10000000000) (imul_nn (110090237/2000000000) (551611327/10000000000) pt36.1 hd4.1 (by norm_num)) (imul_nx (-64757783/1000000000) (64757783/1000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5010275127/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9927999233/10000000000) := sin_encl2 _ (2441/512) (iadd (-5010275127/5000000000) (-9927999233/10000000000) (imul_py (-9984774657/10000000000) (-996377483/1000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-35775597/10000000000) (35775597/10000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-19425329/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1199189157/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5010275127/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9927999233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-6297887/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (194394587/5000000000) := imul_px (-6297887/2000000000) (194394587/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3248763077/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2951610553/10000000000) := imul_px (-3248763077/10000000000) (-2951610553/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (752342809/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7304906037/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3718911637/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2662852749/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (81933104302449227421/2355200000000000000) := imul_nn (159334353330883533/4600000000000000) (81933104302449227421/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (52781/16384) (55251/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (211/64) (1235/16384) (by norm_num) hx5
  have hc5r : (-9996258577/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4867515887/5000000000) := cos_encl2 _ (211/64) (isub (-9996258577/10000000000) (-4867515887/5000000000) (imul_py (-2469919757/2500000000) (-9851611323/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-116579549/10000000000) (116579549/10000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2291305123/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-797482179/10000000000) := sin_encl2 _ (211/64) (iadd (-2291305123/10000000000) (-797482179/10000000000) (imul_py (-1546590547/10000000000) (-308439351/2000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-46544661/625000000) (46544661/625000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9996258577/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4867515887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2291305123/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-797482179/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-168968043/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2380884699/10000000000) := imul_px (-168968043/625000000) (-2380884699/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-309841799/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-195039231/10000000000) := imul_px (-309841799/5000000000) (-195039231/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (414406723/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2462010669/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-867719047/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-142894599/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (182429423767120418331/4710400000000000000) := imul_nn (177384187453484979/4600000000000000) (182429423767120418331/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (904511/1048576) (1080001/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (969/1024) (87745/1048576) (by norm_num) hx6
  have hc6r : (5147648429/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (326291623/500000000) := cos_encl2 _ (969/1024) (isub (5147648429/10000000000) (326291623/500000000) (imul_nn (2913252387/5000000000) (1169395223/2000000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-135771269/2000000000) (135771269/2000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1518966787/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (172035781/200000000) := sin_encl2 _ (969/1024) (iadd (1518966787/2000000000) (172035781/200000000) (imul_nn (8084109791/10000000000) (4056256597/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-30579741/625000000) (30579741/625000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5147648429/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (326291623/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1518966787/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (172035781/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1073312453/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (190238481/1250000000) := imul_nn (1073312453/10000000000) (190238481/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (1583563827/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (501511889/2500000000) := imul_nn (1583563827/10000000000) (501511889/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (4388566237/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3222964593/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-172189463/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-106480553/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (247655498192845819029/5888000000000000000) := imul_nn (192645104756383521/4600000000000000) (247655498192845819029/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4383089/1048576) (4573839/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (8747/2048) (95375/1048576) (by norm_num) hx7
  have hc7r : (-5094384397/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3431929609/10000000000) := cos_encl2 _ (8747/2048) (isub (-5094384397/10000000000) (-3431929609/10000000000) (imul_py (-106799817/250000000) (-2127160663/5000000000) pt45.1 hd7.1 (by norm_num)) (imul_nx (-822391717/10000000000) (822391717/10000000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-943014131/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8615607683/10000000000) := sin_encl2 _ (8747/2048) (iadd (-943014131/1000000000) (-8615607683/10000000000) (imul_py (-2260393751/2500000000) (-9004173989/10000000000) pt45.2 hd7.1 (by norm_num)) (imul_nx (-194283153/5000000000) (194283153/5000000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5094384397/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3431929609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-943014131/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8615607683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-209642773/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-625283919/10000000000) := imul_px (-209642773/2000000000) (-625283919/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1940333531/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1569729439/10000000000) := imul_px (-1940333531/10000000000) (-1569729439/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (835088093/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5820645267/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4695364939/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2421573863/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1058600020597282820433/23552000000000000000) := imul_nn (205864712626211199/4600000000000000) (1058600020597282820433/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808343/1048576) (1012329/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (889/1024) (101993/1048576) (by norm_num) hx8
  have hc8r : (2844710789/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7204582697/10000000000) := cos_encl2 _ (889/1024) (isub (2844710789/5000000000) (7204582697/10000000000) (imul_nn (1607929269/2500000000) (6462287199/10000000000) pt48.1 hd8.1 (by norm_num)) (imul_px (-371147749/5000000000) (371147749/5000000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (6966762617/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8260012311/10000000000) := sin_encl2 _ (889/1024) (iadd (6966762617/10000000000) (8260012311/10000000000) (imul_nn (1898834261/2500000000) (1907859471/2500000000) pt48.2 hd8.1 (by norm_num)) (imul_px (-628574427/10000000000) (628574427/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (2844710789/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7204582697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (6966762617/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8260012311/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (28821327/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (332497603/2500000000) := imul_nn (28821327/312500000) (332497603/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1129345559/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (15248263/100000000) := imul_nn (1129345559/10000000000) (15248263/100000000) hp8 hs8 (by norm_num)
  have hS8 : (1065658709/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7150635679/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-178300969/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-896747563/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1118560890606199130769/23552000000000000000) := imul_nn (54381308289048279/1150000000000000) (1118560890606199130769/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3466015/1048576) (3681505/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1745/512) (107745/1048576) (by norm_num) hx9
  have hc9r : (-991741253/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1865010023/2000000000) := cos_encl2 _ (1745/512) (isub (-991741253/1000000000) (-1865010023/2000000000) (imul_py (-4823347261/5000000000) (-9595768123/10000000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-33839751/1250000000) (33839751/1250000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3625864787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1629490217/10000000000) := sin_encl2 _ (1745/512) (iadd (-3625864787/10000000000) (-1629490217/10000000000) (imul_py (-1317315909/5000000000) (-1310361593/5000000000) pt51.2 hd9.1 (by norm_num)) (imul_nx (-991232969/10000000000) (991232969/10000000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-991741253/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1865010023/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3625864787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1629490217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-103981641/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1363604693/10000000000) := imul_px (-103981641/625000000) (-1363604693/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-304130433/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-238280811/10000000000) := imul_px (-304130433/5000000000) (-238280811/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (129946429/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2893515493/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2087140123/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-567514187/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291785/8388608) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25482559055581957437/512000000000000000) := imul_nn (22795592420631789/460000000000000) (25482559055581957437/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2921853/524288) (3034755/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (5817/1024) (56451/524288) (by norm_num) hx10
  have hc10r : (7581136227/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1769858571/2000000000) := cos_encl2 _ (5817/1024) (isub (7581136227/10000000000) (1769858571/2000000000) (imul_nn (31997403/39062500) (4119546957/5000000000) pt54.1 hd10.1 (by norm_num)) (imul_nx (-610198941/10000000000) (610198941/10000000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1310866611/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-949449469/2000000000) := sin_encl2 _ (5817/1024) (iadd (-1310866611/2000000000) (-949449469/2000000000) (imul_py (-708401937/1250000000) (-704295613/1250000000) pt54.2 hd10.1 (by norm_num)) (imul_px (-887117559/10000000000) (887117559/10000000000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7581136227/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1769858571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1310866611/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-949449469/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (505479769/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (681363569/5000000000) := imul_nn (505479769/5000000000) (681363569/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1009319917/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-15826371/250000000) := imul_px (-1009319917/10000000000) (-15826371/250000000) hp10 hs10 (by norm_num)
  have hS10 : (1804944059/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1787439531/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-5183600163/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-884041607/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2058263/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2391051/16777216) := rpow_mid 11 (by norm_num) rp58 rp59 h1 h2
  have hx11r : (118695816003472983/2300000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1220718127581376008777/23552000000000000000) := imul_nn (118695816003472983/2300000000000000) (1220718127581376008777/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1406097/1048576) (1641327/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (93/64) (117615/1048576) (by norm_num) hx11
  have hc11r : (6588367/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2287907001/10000000000) := cos_encl2 _ (93/64) (isub (6588367/1250000000) (2287907001/10000000000) (imul_nn (1166614357/10000000000) (58699979/500000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-1113907421/10000000000) (1113907421/10000000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4868346167/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10062530457/10000000000) := sin_encl2 _ (93/64) (iadd (4868346167/5000000000) (10062530457/10000000000) (imul_nn (9868375647/10000000000) (1241355893/1250000000) pt57.2 hd11.1 (by norm_num)) (imul_px (-131683313/10000000000) (131683313/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (6588367/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2287907001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4868346167/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10062530457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (3233097/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (81516837/2500000000) := imul_nn (3233097/5000000000) (81516837/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1194517229/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (286817831/2000000000) := imul_nn (1194517229/10000000000) (286817831/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (452044289/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (116809773/156250000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1994541467/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-333994059/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-350429319/2500000000) (-452044289/10000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-2155611361/250000000) (-449258313/625000000) hT hI11 (by norm_num)
  have e3 := icmul (35564067/5000000000) (896685207/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-43777521791/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-4053436469/10000000000) := iadd (-43777521791/5000000000) (-4053436469/10000000000) (iadd (-21906542929/2500000000) (-7640177297/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38915117053/5000000000) (161590767471/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (41749257/10000000000) (747953051/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (13139689519/10000000000) (3154996141/2000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (1226146007/200000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (29681865739/2000000000) := isub (1226146007/200000000) (29681865739/2000000000) (isub (15416456211/2000000000) (80774509107/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-15284407/2500000000) (-404137/5000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (25708088189/10000000000) (30997990529/10000000000) hT hi11 (by norm_num)
  have hY := iadd (25646950561/10000000000) (6199436451/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6958187/500000000) (880997577/1250000000) hT hr11 (by norm_num)
  have v2 := imul_py (-268891717/10000000000) (-149314653/10000000000) hM hi11 (by norm_num)
  have hYI := isub (288478393/10000000000) (7316872333/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-116844228251/250000000) (-579108522123/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (26902173913/2000000000) (2026416281/125000000) hT h2s (by norm_num)
  have g1 := imul_py (-7619817527/500000000) (-74892561/250000000) hw hr11 (by norm_num)
  have g2 := imul_nn (8033777559/5000000000) (23248492897/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-68164397711/5000000000) (20252790457/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (86977337/10000000000) (2642992731/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-670260162237/10000000000) (-553404085709/10000000000) hw hi11 (by norm_num)
  have hZI := isub (276745531523/5000000000) (675546147699/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-20817285723/2000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-8361740759/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7730247287/1250000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (76691431673/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8361740759/5000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (8361740759/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (7730247287/1250000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (13/16) (7/8) (509079/23552) (2391051/16777216) (8361740759/5000000000) (7730247287/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (509079/23552) ≤ t) (h4 : t ≤ (255639/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (509079/23552) ≤ t ∧ t ≤ (255639/11776) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (176433336765901144053/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88597726045695521463/5888000000000000000) := imul_nn (176433336765901144053/11776000000000000000) (88597726045695521463/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (633257/262144) (650327/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (2507/1024) (8535/262144) (by norm_num) hx2
  have hc2r : (-197479417/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7478926719/10000000000) := cos_encl2 _ (2507/1024) (isub (-197479417/250000000) (-7478926719/10000000000) (imul_py (-7691089939/10000000000) (-384350673/500000000) pt60.1 hd2.1 (by norm_num)) (imul_px (-208086741/10000000000) (208086741/10000000000) pt60.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (383586187/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6641586283/10000000000) := sin_encl2 _ (2507/1024) (iadd (383586187/625000000) (6641586283/10000000000) (imul_nn (1596947223/2500000000) (6391176383/10000000000) pt60.2 hd2.1 (by norm_num)) (imul_nx (-2504099/100000000) (2504099/100000000) pt60.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-197479417/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7478926719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (383586187/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6641586283/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2348439909/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-13307679/31250000) := imul_px (-2348439909/5000000000) (-13307679/31250000) hp2 hc2 (by norm_num)
  have hi2 : (218411739/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3949111893/10000000000) := imul_nn (218411739/625000000) (3949111893/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2651560091/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (17942321/31250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (218411739/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3949111893/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (279640222651199154531/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280848146863054235361/11776000000000000000) := imul_nn (279640222651199154531/11776000000000000000) (280848146863054235361/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5134707/1048576) (5242509/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5067/1024) (53901/1048576) (by norm_num) hx3
  have hc3r : (366766071/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (709133883/2500000000) := cos_encl2 _ (5067/1024) (isub (366766071/2000000000) (709133883/2500000000) (imul_nn (1166819659/5000000000) (2336726569/10000000000) pt61.1 hd3.1 (by norm_num)) (imul_nx (-499808963/10000000000) (499808963/10000000000) pt61.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2460817583/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9590190059/10000000000) := sin_encl2 _ (5067/1024) (iadd (-2460817583/2500000000) (-9590190059/10000000000) (imul_py (-9723153241/10000000000) (-194206143/200000000) pt61.2 hd3.1 (by norm_num)) (imul_px (-120117091/10000000000) (120117091/10000000000) pt61.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (366766071/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (709133883/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2460817583/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9590190059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (751100331/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1244364019/10000000000) := imul_nn (751100331/10000000000) (1244364019/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1079539749/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1963975271/5000000000) := imul_px (-1079539749/2500000000) (-1963975271/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (6054220513/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6985906739/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-205892793/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (21161351/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (352866673532039009841/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (17719545209127753921/588800000000000000) := imul_nn (352866673532039009841/11776000000000000000) (17719545209127753921/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5066883/1048576) (5202813/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10029/2048) (67965/1048576) (by norm_num) hx4
  have hc4r : (597181701/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2472527187/10000000000) := cos_encl2 _ (10029/2048) (isub (597181701/5000000000) (2472527187/10000000000) (imul_nn (1831517613/10000000000) (114710811/625000000) pt62.1 hd4.1 (by norm_num)) (imul_nx (-637154211/10000000000) (637154211/10000000000) pt62.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2487272469/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-605657251/625000000) := sin_encl2 _ (10029/2048) (iadd (-2487272469/2500000000) (-605657251/625000000) (imul_py (-9830127469/10000000000) (-9809478423/10000000000) pt62.2 hd4.1 (by norm_num)) (imul_px (-118962407/10000000000) (118962407/10000000000) pt62.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (597181701/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2472527187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2487272469/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-605657251/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (387224259/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (218542681/2500000000) := imul_nn (387224259/10000000000) (218542681/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-1758767941/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3141759771/10000000000) := imul_px (-1758767941/5000000000) (-3141759771/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1610361193/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7860077463/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2170553527/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-156029921/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (819331043023564223193/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41143509849696840861/1177600000000000000) := imul_nn (819331043023564223193/23552000000000000000) (41143509849696840861/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3535807/1048576) (3693633/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1765/512) (78913/1048576) (by norm_num) hx5
  have hc5r : (-9762922053/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4641482651/5000000000) := cos_encl2 _ (1765/512) (isub (-9762922053/10000000000) (-4641482651/5000000000) (imul_py (-9536446479/10000000000) (-2377360219/2500000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-113237787/5000000000) (113237787/5000000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-465879677/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-228314099/1000000000) := sin_encl2 _ (1765/512) (iadd (-465879677/1250000000) (-228314099/1000000000) (imul_py (-3009350189/10000000000) (-3000828217/10000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-717687227/10000000000) (717687227/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9762922053/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4641482651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-465879677/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-228314099/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2919795941/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-502115143/2000000000) := imul_px (-2919795941/10000000000) (-502115143/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1114644639/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-617474927/10000000000) := imul_px (-1114644639/10000000000) (-617474927/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3521648831/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1337375437/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-5455751693/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3738073347/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (912147118834673531559/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (91608719790843654171/2355200000000000000) := imul_nn (912147118834673531559/23552000000000000000) (91608719790843654171/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1079987/1048576) (1255757/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2281/2048) (87885/1048576) (by norm_num) hx6
  have hc6r : (182260157/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (103298749/200000000) := cos_encl2 _ (2281/2048) (isub (182260157/500000000) (103298749/200000000) (imul_nn (34354067/78125000) (2206410007/5000000000) pt64.1 hd6.1 (by norm_num)) (imul_px (-188029359/2500000000) (188029359/2500000000) pt64.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1714462269/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1868707893/2000000000) := sin_encl2 _ (2281/2048) (iadd (1714462269/2000000000) (1868707893/2000000000) (imul_nn (4471082987/5000000000) (2243421209/2500000000) pt64.2 hd6.1 (by norm_num)) (imul_px (-369854629/10000000000) (369854629/10000000000) pt64.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (182260157/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (103298749/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1714462269/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1868707893/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (106263381/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (21050959/156250000) := imul_nn (106263381/1250000000) (21050959/156250000) hp6 hc6 (by norm_num)
  have hi6 : (1999170421/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2437239551/10000000000) := imul_nn (1999170421/10000000000) (2437239551/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4371755879/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1674190781/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-432072659/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-325208449/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (990621992770454206941/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (124362631148644733589/2944000000000000000) := imul_nn (990621992770454206941/23552000000000000000) (124362631148644733589/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2286753/524288) (2382175/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (9119/2048) (47711/524288) (by norm_num) hx7
  have hc7r : (-861974683/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-33565781/200000000) := cos_encl2 _ (9119/2048) (isub (-861974683/2500000000) (-33565781/200000000) (imul_py (-1284205661/5000000000) (-127888823/500000000) pt65.1 hd7.1 (by norm_num)) (imul_nx (-87948741/1000000000) (87948741/1000000000) pt65.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9898265683/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4695394859/5000000000) := sin_encl2 _ (9119/2048) (iadd (-9898265683/10000000000) (-4695394859/5000000000) (imul_py (-2416134093/2500000000) (-9624519029/10000000000) pt65.2 hd7.1 (by norm_num)) (imul_nx (-233729311/10000000000) (233729311/10000000000) pt65.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-861974683/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-33565781/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9898265683/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4695394859/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-801182129/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-345322057/10000000000) := imul_px (-801182129/10000000000) (-345322057/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-460008497/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1932233799/10000000000) := imul_px (-460008497/2000000000) (-1932233799/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2856459/8000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6351441067/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5756623757/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-646613519/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (1058600020596353242179/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (531586356273719369553/11776000000000000000) := imul_nn (1058600020596353242179/23552000000000000000) (531586356273719369553/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1011673/1048576) (1215527/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2175/2048) (101927/1048576) (by norm_num) hx8
  have hc8r : (1999609673/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5720090431/10000000000) := cos_encl2 _ (2175/2048) (isub (1999609673/5000000000) (5720090431/10000000000) (imul_nn (4848148177/10000000000) (761119/1562500) pt66.1 hd8.1 (by norm_num)) (imul_px (-848928831/10000000000) (848928831/10000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (8218609709/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9206873949/10000000000) := sin_encl2 _ (2175/2048) (iadd (8218609709/10000000000) (9206873949/10000000000) (imul_nn (4346055881/5000000000) (1091671487/1250000000) pt66.2 hd8.1 (by norm_num)) (imul_px (-473502053/10000000000) (473502053/10000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1999609673/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (5720090431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (8218609709/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9206873949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (738268269/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (15031273/125000000) := imul_nn (738268269/10000000000) (15031273/125000000) hp8 hc8 (by norm_num)
  have hi8 : (1517180789/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1935508363/10000000000) := imul_nn (1517180789/10000000000) (1935508363/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4308842019/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7553942907/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-529930371/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-20274363/156250000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (279640222651317260859/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (561696293725881718929/11776000000000000000) := imul_nn (279640222651317260859/5888000000000000000) (561696293725881718929/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3680979/1048576) (3896621/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (925/256) (107821/1048576) (by norm_num) hx9
  have hc9r : (-2343813881/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4196848391/5000000000) := cos_encl2 _ (925/256) (isub (-2343813881/2500000000) (-4196848391/5000000000) (imul_py (-4454011377/5000000000) (-553808097/625000000) pt67.1 hd9.1 (by norm_num)) (imul_nx (-46723277/1000000000) (46723277/1000000000) pt67.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1091977757/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3603912109/10000000000) := sin_encl2 _ (925/256) (iadd (-1091977757/2000000000) (-3603912109/10000000000) (imul_py (-4543911381/10000000000) (-4519889513/10000000000) pt67.2 hd9.1 (by norm_num)) (imul_nx (-228994351/2500000000) (228994351/2500000000) pt67.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2343813881/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4196848391/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1091977757/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3603912109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1804270039/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-352022793/2500000000) := imul_px (-1804270039/10000000000) (-352022793/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-262689207/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-75572137/1250000000) := imul_px (-262689207/2500000000) (-75572137/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (125228599/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1229170347/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1322549949/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-237767041/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (117219771655583944569/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (12796316317133325117/256000000000000000) := imul_nn (117219771655583944569/2355200000000000000) (12796316317133325117/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3034747/524288) (3147653/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (12075/2048) (56453/524288) (by norm_num) hx10
  have hc10r : (4399746203/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1208288679/1250000000) := cos_encl2 _ (12075/2048) (isub (4399746203/5000000000) (1208288679/1250000000) (imul_nn (143844711/156250000) (4629870167/5000000000) pt68.1 hd10.1 (by norm_num)) (imul_nx (-203284549/5000000000) (203284549/5000000000) pt68.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1193229901/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1378467757/5000000000) := sin_encl2 _ (12075/2048) (iadd (-1193229901/2500000000) (-1378467757/5000000000) (imul_py (-943967987/2500000000) (-375398317/1000000000) pt68.2 hd10.1 (by norm_num)) (imul_px (-124630957/1250000000) (124630957/1250000000) pt68.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4399746203/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1208288679/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1193229901/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1378467757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (677527803/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (343788237/2000000000) := imul_nn (677527803/5000000000) (343788237/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-848759099/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-10613683/250000000) := imul_px (-848759099/10000000000) (-10613683/250000000) hp10 hs10 (by norm_num)
  have hS10 : (1929813793/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (196619823/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1227791779/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2272152/9765625) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (610359063790222451643/11776000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (612995549643130794057/11776000000000000000) := imul_nn (610359063790222451643/11776000000000000000) (612995549643130794057/11776000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1641309/1048576) (1876131/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3435/2048) (117411/1048576) (by norm_num) hx11
  have hc11r : (-2175868873/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (57552639/10000000000) := cos_encl2 _ (3435/2048) (isub (-2175868873/10000000000) (57552639/10000000000) (imul_py (-1062488407/10000000000) (-1055827827/10000000000) pt69.1 hd11.1 (by norm_num)) (imul_px (-556690233/5000000000) (556690233/5000000000) pt69.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9762093279/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10062364517/10000000000) := sin_encl2 _ (3435/2048) (iadd (9762093279/10000000000) (10062364517/10000000000) (imul_nn (4940531039/5000000000) (4971697859/5000000000) pt69.2 hd11.1 (by norm_num)) (imul_nx (-118968799/10000000000) (118968799/10000000000) pt69.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2175868873/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (57552639/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9762093279/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10062364517/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-45029657/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (4764213/5000000000) := imul_px (-45029657/1250000000) (4764213/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (173908577/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1665926941/10000000000) := imul_nn (173908577/1250000000) (1665926941/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (349939033/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3937160673/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4747690279/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-660756707/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2227843/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1301081/8388608) := rpow_mid 12 (by norm_num) rp71 rp72 h1 h2
  have hx12r : (1265013792366948244977/23552000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (635239051045382817627/11776000000000000000) := imul_nn (1265013792366948244977/23552000000000000000) (635239051045382817627/11776000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (451669/131072) (482091/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (7295/2048) (15211/131072) (by norm_num) hx12
  have hc12r : (-4801416391/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8594052011/10000000000) := cos_encl2 _ (7295/2048) (isub (-4801416391/5000000000) (-8594052011/10000000000) (imul_py (-456458991/500000000) (-9067704973/10000000000) pt70.1 hd12.1 (by norm_num)) (imul_nx (-236826481/5000000000) (236826481/5000000000) pt70.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1028175701/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-187156177/625000000) := sin_encl2 _ (7295/2048) (iadd (-1028175701/2000000000) (-187156177/625000000) (imul_py (-4081430611/10000000000) (-2026973363/5000000000) pt70.2 hd12.1 (by norm_num)) (imul_nx (-529723947/5000000000) (529723947/5000000000) pt70.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4801416391/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8594052011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1028175701/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-187156177/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-186176051/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1141202367/10000000000) := imul_px (-186176051/1250000000) (-1141202367/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-398677549/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-49704859/1250000000) := imul_px (-398677549/5000000000) (-49704859/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (1004990961/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (6733118979/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5545045377/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1058395579/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2087567/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1225273/8388608) := rpow_mid 13 (by norm_num) rp74 rp75 h1 h2
  have hx13r : (1305761853946684278321/23552000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (65570108879233814277/1177600000000000000) := imul_nn (1305761853946684278321/23552000000000000000) (65570108879233814277/1177600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5427565/1048576) (5678739/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5423/1024) (125587/1048576) (by norm_num) hx13
  have hc13r : (4470530419/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1627268743/2500000000) := cos_encl2 _ (5423/1024) (isub (4470530419/10000000000) (1627268743/2500000000) (imul_nn (5470044533/10000000000) (2754780429/5000000000) pt73.1 hd13.1 (by norm_num)) (imul_nx (-499757057/5000000000) (499757057/5000000000) pt73.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-900521749/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1525122357/2000000000) := sin_encl2 _ (5423/1024) (iadd (-900521749/1000000000) (-1525122357/2000000000) (imul_py (-2086335591/2500000000) (-8285486911/10000000000) pt73.2 hd13.1 (by norm_num)) (imul_px (-329937563/5000000000) (329937563/5000000000) pt73.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (4470530419/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (1627268743/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-900521749/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1525122357/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (556262241/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (950741031/10000000000) := imul_nn (556262241/10000000000) (950741031/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-657668701/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-11860561/125000000) := imul_px (-657668701/5000000000) (-11860561/125000000) hp13 hs13 (by norm_num)
  have hS13 : (2566244163/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (768386001/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-6860382779/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-2007240459/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-1920965003/10000000000) (-24058539/500000000) hM hS13 (by norm_num)
  have e2 := imul_px (-148928447117/10000000000) (-4338671729/1000000000) hT hI13 (by norm_num)
  have e3 := icmul (7231409133/10000000000) (12359633403/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-143618002987/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-31508254667/10000000000) := iadd (-143618002987/10000000000) (-31508254667/10000000000) (iadd (-3771235303/250000000) (-4386788807/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13867410541/2500000000) (166804881887/10000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (188178793/5000000000) (343019139/2000000000) hM hI13 (by norm_num)
  have f3 := icmul (-8549693113/5000000000) (-154187293/125000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (66089529909/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (183527910527/10000000000) := isub (66089529909/10000000000) (183527910527/10000000000) (isub (53754546469/10000000000) (166428524301/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-118842629/5000000000) (-10429917/1000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-2855396893/1000000000) (-4101876721/2000000000) hT hi13 (by norm_num)
  have hY := iadd (-7197913547/2500000000) (-824547311/400000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12023667857/10000000000) (10319568887/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (35581683/2000000000) (328834351/10000000000) hM hi13 (by norm_num)
  have hYI := isub (5847416753/5000000000) (20461229359/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2357305029633/5000000000) (-4673534755039/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (54037767493/5000000000) (135677967901/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-448237322851/10000000000) (-129985545811/5000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-17846230581/10000000000) (-5127345901/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (-58260444179/1250000000) (-2111138933/78125000) g1 g2 (by norm_num)
  have g3 := imul_nn (751479241/1250000000) (12899461109/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (221722976191/5000000000) (15503257367/250000000) hw hi13 (by norm_num)
  have hZI := isub (-38382403797/625000000) (-430546491273/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-136298876687/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-18844644133/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (51922258429/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (174920580369/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18844644133/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (18844644133/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (51922258429/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (3/4) (13/16) (255639/11776) (1225273/8388608) (18844644133/10000000000) (51922258429/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (509079/23552) ≤ t) (h4 : t ≤ (255639/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (509079/23552) ≤ t ∧ t ≤ (255639/11776) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (176433336765901144053/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88597726045695521463/5888000000000000000) := imul_nn (176433336765901144053/11776000000000000000) (88597726045695521463/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (633257/262144) (650327/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (2507/1024) (8535/262144) (by norm_num) hx2
  have hc2r : (-197479417/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7478926719/10000000000) := cos_encl2 _ (2507/1024) (isub (-197479417/250000000) (-7478926719/10000000000) (imul_py (-7691089939/10000000000) (-384350673/500000000) pt60.1 hd2.1 (by norm_num)) (imul_px (-208086741/10000000000) (208086741/10000000000) pt60.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (383586187/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6641586283/10000000000) := sin_encl2 _ (2507/1024) (iadd (383586187/625000000) (6641586283/10000000000) (imul_nn (1596947223/2500000000) (6391176383/10000000000) pt60.2 hd2.1 (by norm_num)) (imul_nx (-2504099/100000000) (2504099/100000000) pt60.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-197479417/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7478926719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (383586187/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6641586283/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2248873757/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4077912421/10000000000) := imul_px (-2248873757/5000000000) (-4077912421/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3346428567/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3781682497/10000000000) := imul_nn (3346428567/10000000000) (3781682497/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2751126243/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5922087579/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3346428567/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3781682497/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (279640222651199154531/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280848146863054235361/11776000000000000000) := imul_nn (279640222651199154531/11776000000000000000) (280848146863054235361/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5134707/1048576) (5242509/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5067/1024) (53901/1048576) (by norm_num) hx3
  have hc3r : (366766071/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (709133883/2500000000) := cos_encl2 _ (5067/1024) (isub (366766071/2000000000) (709133883/2500000000) (imul_nn (1166819659/5000000000) (2336726569/10000000000) pt61.1 hd3.1 (by norm_num)) (imul_nx (-499808963/10000000000) (499808963/10000000000) pt61.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2460817583/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9590190059/10000000000) := sin_encl2 _ (5067/1024) (iadd (-2460817583/2500000000) (-9590190059/10000000000) (imul_py (-9723153241/10000000000) (-194206143/200000000) pt61.2 hd3.1 (by norm_num)) (imul_px (-120117091/10000000000) (120117091/10000000000) pt61.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (366766071/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (709133883/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2460817583/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9590190059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (140251621/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (36305913/312500000) := imul_nn (140251621/2000000000) (36305913/312500000) hp3 hc3 (by norm_num)
  have hi3 : (-4031610107/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3667295881/10000000000) := imul_px (-4031610107/10000000000) (-3667295881/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6203510591/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1416775359/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-34259077/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (14298327/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (352866673532039009841/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (17719545209127753921/588800000000000000) := imul_nn (352866673532039009841/11776000000000000000) (17719545209127753921/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5066883/1048576) (5202813/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10029/2048) (67965/1048576) (by norm_num) hx4
  have hc4r : (597181701/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2472527187/10000000000) := cos_encl2 _ (10029/2048) (isub (597181701/5000000000) (2472527187/10000000000) (imul_nn (1831517613/10000000000) (114710811/625000000) pt62.1 hd4.1 (by norm_num)) (imul_nx (-637154211/10000000000) (637154211/10000000000) pt62.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2487272469/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-605657251/625000000) := sin_encl2 _ (10029/2048) (iadd (-2487272469/2500000000) (-605657251/625000000) (imul_py (-9830127469/10000000000) (-9809478423/10000000000) pt62.2 hd4.1 (by norm_num)) (imul_px (-118962407/10000000000) (118962407/10000000000) pt62.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (597181701/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2472527187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2487272469/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-605657251/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (35508621/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (400809079/5000000000) := imul_nn (35508621/1000000000) (400809079/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-403199363/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2881006401/10000000000) := imul_px (-403199363/1250000000) (-2881006401/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (6558596801/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7885494953/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-977694111/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-553323957/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (819331043023564223193/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41143509849696840861/1177600000000000000) := imul_nn (819331043023564223193/23552000000000000000) (41143509849696840861/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3535807/1048576) (3693633/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1765/512) (78913/1048576) (by norm_num) hx5
  have hc5r : (-9762922053/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4641482651/5000000000) := cos_encl2 _ (1765/512) (isub (-9762922053/10000000000) (-4641482651/5000000000) (imul_py (-9536446479/10000000000) (-2377360219/2500000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-113237787/5000000000) (113237787/5000000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-465879677/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-228314099/1000000000) := sin_encl2 _ (1765/512) (iadd (-465879677/1250000000) (-228314099/1000000000) (imul_py (-3009350189/10000000000) (-3000828217/10000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-717687227/10000000000) (717687227/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9762922053/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4641482651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-465879677/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-228314099/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2640382813/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-14189521/62500000) := imul_px (-2640382813/10000000000) (-14189521/62500000) hp5 hc5 (by norm_num)
  have hi5 : (-1007977477/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-139596243/2500000000) := imul_px (-1007977477/10000000000) (-139596243/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (979553497/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5615171593/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4918753921/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3325004757/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (912147118834673531559/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (91608719790843654171/2355200000000000000) := imul_nn (912147118834673531559/23552000000000000000) (91608719790843654171/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1079987/1048576) (1255757/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2281/2048) (87885/1048576) (by norm_num) hx6
  have hc6r : (182260157/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (103298749/200000000) := cos_encl2 _ (2281/2048) (isub (182260157/500000000) (103298749/200000000) (imul_nn (34354067/78125000) (2206410007/5000000000) pt64.1 hd6.1 (by norm_num)) (imul_px (-188029359/2500000000) (188029359/2500000000) pt64.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1714462269/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1868707893/2000000000) := sin_encl2 _ (2281/2048) (iadd (1714462269/2000000000) (1868707893/2000000000) (imul_nn (4471082987/5000000000) (2243421209/2500000000) pt64.2 hd6.1 (by norm_num)) (imul_px (-369854629/10000000000) (369854629/10000000000) pt64.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (182260157/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (103298749/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1714462269/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1868707893/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (760044509/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1204529673/10000000000) := imul_nn (760044509/10000000000) (1204529673/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1787373137/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2179033269/10000000000) := imul_nn (1787373137/10000000000) (2179033269/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4678258497/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3409850633/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-195711299/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-35811609/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (990621992770454206941/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (124362631148644733589/2944000000000000000) := imul_nn (990621992770454206941/23552000000000000000) (124362631148644733589/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2286753/524288) (2382175/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (9119/2048) (47711/524288) (by norm_num) hx7
  have hc7r : (-861974683/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-33565781/200000000) := cos_encl2 _ (9119/2048) (isub (-861974683/2500000000) (-33565781/200000000) (imul_py (-1284205661/5000000000) (-127888823/500000000) pt65.1 hd7.1 (by norm_num)) (imul_nx (-87948741/1000000000) (87948741/1000000000) pt65.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9898265683/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4695394859/5000000000) := sin_encl2 _ (9119/2048) (iadd (-9898265683/10000000000) (-4695394859/5000000000) (imul_py (-2416134093/2500000000) (-9624519029/10000000000) pt65.2 hd7.1 (by norm_num)) (imul_nx (-233729311/10000000000) (233729311/10000000000) pt65.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-861974683/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-33565781/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9898265683/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4695394859/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-70943513/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-305777587/10000000000) := imul_px (-70943513/1000000000) (-305777587/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2036654189/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1710964521/10000000000) := imul_px (-2036654189/10000000000) (-1710964521/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3968823367/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6513923679/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5168034973/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2856936009/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (1058600020596353242179/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (531586356273719369553/11776000000000000000) := imul_nn (1058600020596353242179/23552000000000000000) (531586356273719369553/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1011673/1048576) (1215527/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2175/2048) (101927/1048576) (by norm_num) hx8
  have hc8r : (1999609673/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5720090431/10000000000) := cos_encl2 _ (2175/2048) (isub (1999609673/5000000000) (5720090431/10000000000) (imul_nn (4848148177/10000000000) (761119/1562500) pt66.1 hd8.1 (by norm_num)) (imul_px (-848928831/10000000000) (848928831/10000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (8218609709/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9206873949/10000000000) := sin_encl2 _ (2175/2048) (iadd (8218609709/10000000000) (9206873949/10000000000) (imul_nn (4346055881/5000000000) (1091671487/1250000000) pt66.2 hd8.1 (by norm_num)) (imul_px (-473502053/10000000000) (473502053/10000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1999609673/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (5720090431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (8218609709/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9206873949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (324146297/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1055948103/10000000000) := imul_nn (324146297/5000000000) (1055948103/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1332275963/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1699620171/10000000000) := imul_nn (1332275963/10000000000) (1699620171/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4617115961/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3784935891/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-383575901/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-578657919/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (279640222651317260859/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (561696293725881718929/11776000000000000000) := imul_nn (279640222651317260859/5888000000000000000) (561696293725881718929/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3680979/1048576) (3896621/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (925/256) (107821/1048576) (by norm_num) hx9
  have hc9r : (-2343813881/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4196848391/5000000000) := cos_encl2 _ (925/256) (isub (-2343813881/2500000000) (-4196848391/5000000000) (imul_py (-4454011377/5000000000) (-553808097/625000000) pt67.1 hd9.1 (by norm_num)) (imul_nx (-46723277/1000000000) (46723277/1000000000) pt67.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1091977757/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3603912109/10000000000) := sin_encl2 _ (925/256) (iadd (-1091977757/2000000000) (-3603912109/10000000000) (imul_py (-4543911381/10000000000) (-4519889513/10000000000) pt67.2 hd9.1 (by norm_num)) (imul_nx (-228994351/2500000000) (228994351/2500000000) pt67.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2343813881/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4196848391/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1091977757/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3603912109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-786378061/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-613706317/5000000000) := imul_px (-786378061/5000000000) (-613706317/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-114491193/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-263500539/5000000000) := imul_px (-114491193/1250000000) (-263500539/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (3044359839/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1585614787/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2375844277/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-421079229/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291785/8388608) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10r : (117219771655583944569/2355200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (12796316317133325117/256000000000000000) := imul_nn (117219771655583944569/2355200000000000000) (12796316317133325117/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3034747/524288) (3147653/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (12075/2048) (56453/524288) (by norm_num) hx10
  have hc10r : (4399746203/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1208288679/1250000000) := cos_encl2 _ (12075/2048) (isub (4399746203/5000000000) (1208288679/1250000000) (imul_nn (143844711/156250000) (4629870167/5000000000) pt68.1 hd10.1 (by norm_num)) (imul_nx (-203284549/5000000000) (203284549/5000000000) pt68.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1193229901/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1378467757/5000000000) := sin_encl2 _ (12075/2048) (iadd (-1193229901/2500000000) (-1378467757/5000000000) (imul_py (-943967987/2500000000) (-375398317/1000000000) pt68.2 hd10.1 (by norm_num)) (imul_px (-124630957/1250000000) (124630957/1250000000) pt68.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4399746203/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1208288679/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1193229901/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1378467757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1173429749/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (744270893/5000000000) := imul_nn (1173429749/10000000000) (744270893/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-734995121/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-183821407/5000000000) := imul_px (-734995121/10000000000) (-183821407/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1054447397/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3915500467/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-219467347/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-205195973/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-367078169/2500000000) (-263611849/5000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-119107534647/10000000000) (-22176664559/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (1173429749/1000000000) (744270893/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-108841549833/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-7498783739/2500000000) := iadd (-108841549833/10000000000) (-7498783739/2500000000) (iadd (-120575847323/10000000000) (-2805034551/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (22791993309/2500000000) (169999086937/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (128247483/5000000000) (102875319/1000000000) hM hI10 (by norm_num)
  have f3 := icmul (-734995121/1000000000) (-183821407/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (46907824093/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (177092543181/10000000000) := isub (46907824093/5000000000) (177092543181/10000000000) (isub (45069610023/5000000000) (169742591971/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-55820317/2000000000) (-73339359/5000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-1595562311/1000000000) (-7946638761/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-3246944939/2000000000) (-8093317479/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12681904789/5000000000) (16156985973/5000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (45955351/10000000000) (68905793/5000000000) hM hi10 (by norm_num)
  have hYI := isub (3153249749/1250000000) (6453603319/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2357109717133/5000000000) (-4673144130039/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (135094418733/10000000000) (162813561481/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-175432815407/2500000000) (-109672126871/2000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-11966717333/10000000000) (-198665969/400000000) hwi hi10 (by norm_num)
  have hZ := iadd (-713697978961/10000000000) (-27666364179/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7926190493/5000000000) (302943487/125000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (171804785819/10000000000) (346492828351/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-66128089473/2000000000) (-147569306859/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-110742374253/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-3311104163/1250000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (37463151413/5000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (81624899981/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3311104163/1250000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (3311104163/1250000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (37463151413/5000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (13/16) (7/8) (255639/11776) (1291785/8388608) (3311104163/1250000000) (37463151413/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (495/23) ≤ t) (h4 : t ≤ (509079/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (509079/23552) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (176433336766364405943/11776000000000000000) := imul_nn (34310785437671193/2300000000000000) (176433336766364405943/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (616395/262144) (633397/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (2441/1024) (8501/262144) (by norm_num) hx2
  have hc2r : (-7486365883/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-439797699/625000000) := cos_encl2 _ (2441/1024) (isub (-7486365883/10000000000) (-439797699/625000000) (imul_py (-226983567/312500000) (-7259654923/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-222891739/10000000000) (222891739/10000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6634118107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (710882281/1000000000) := sin_encl2 _ (2441/1024) (iadd (6634118107/10000000000) (710882281/1000000000) (imul_nn (6869663433/10000000000) (1718319371/2500000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-117772663/5000000000) (117772663/5000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7486365883/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-439797699/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6634118107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (710882281/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1020492721/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3518380753/10000000000) := imul_px (-1020492721/2500000000) (-3518380753/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1658529131/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3876114017/10000000000) := imul_nn (1658529131/5000000000) (3876114017/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1479507279/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6481619247/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1658529131/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3876114017/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp78 rp79 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (559280445303325341921/23552000000000000000) := imul_nn (54381308289025311/2300000000000000) (559280445303325341921/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5027225/1048576) (5134951/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2481/512) (53863/1048576) (by norm_num) hx3
  have hc3r : (204580689/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1838315687/10000000000) := cos_encl2 _ (2481/512) (isub (204580689/2500000000) (1838315687/10000000000) (imul_nn (1327442401/10000000000) (664598021/5000000000) pt33.1 hd3.1 (by norm_num)) (imul_nx (-101823929/2000000000) (101823929/2000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9979546051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2457478559/2500000000) := sin_encl2 _ (2481/512) (iadd (-9979546051/10000000000) (-2457478559/2500000000) (imul_py (-2477817057/2500000000) (-9898192059/10000000000) pt33.2 hd3.1 (by norm_num)) (imul_px (-68277823/10000000000) (68277823/10000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (204580689/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1838315687/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9979546051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2457478559/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (136387069/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (87871731/1250000000) := imul_nn (136387069/5000000000) (87871731/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (-47702361/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3276636711/10000000000) := imul_px (-47702361/125000000) (-3276636711/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3095401627/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1436918619/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-249565309/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (299738653/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp80 rp81 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35286667353250278081/1177600000000000000) := imul_nn (68621570875388421/2300000000000000) (35286667353250278081/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4931161/1048576) (5067175/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2441/512) (68007/1048576) (by norm_num) hx4
  have hc4r : (-19425329/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1199189157/10000000000) := cos_encl2 _ (2441/512) (isub (-19425329/2000000000) (1199189157/10000000000) (imul_nn (110090237/2000000000) (551611327/10000000000) pt36.1 hd4.1 (by norm_num)) (imul_nx (-64757783/1000000000) (64757783/1000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5010275127/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9927999233/10000000000) := sin_encl2 _ (2441/512) (iadd (-5010275127/5000000000) (-9927999233/10000000000) (imul_py (-9984774657/10000000000) (-996377483/1000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-35775597/10000000000) (35775597/10000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-19425329/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1199189157/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5010275127/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9927999233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-28875941/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (356521273/10000000000) := imul_px (-28875941/10000000000) (356521273/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-372391139/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-77562457/312500000) := imul_px (-372391139/1250000000) (-77562457/312500000) hp4 hs4 (by norm_num)
  have hS4 : (6161927313/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (14728739/19531250) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-347825973/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-941260659/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp82 rp83 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (81933104302449227421/2355200000000000000) := imul_nn (159334353330883533/4600000000000000) (81933104302449227421/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (52781/16384) (55251/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (211/64) (1235/16384) (by norm_num) hx5
  have hc5r : (-9996258577/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4867515887/5000000000) := cos_encl2 _ (211/64) (isub (-9996258577/10000000000) (-4867515887/5000000000) (imul_py (-2469919757/2500000000) (-9851611323/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-116579549/10000000000) (116579549/10000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2291305123/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-797482179/10000000000) := sin_encl2 _ (211/64) (iadd (-2291305123/10000000000) (-797482179/10000000000) (imul_py (-1546590547/10000000000) (-308439351/2000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-46544661/625000000) (46544661/625000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9996258577/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4867515887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2291305123/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-797482179/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-611193899/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-973502539/5000000000) := imul_px (-611193899/2500000000) (-973502539/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-140095587/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-159496331/10000000000) := imul_px (-140095587/2500000000) (-159496331/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3717151717/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (559410929/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2019321039/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2042017649/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp84 rp85 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (182429423767120418331/4710400000000000000) := imul_nn (177384187453484979/4600000000000000) (182429423767120418331/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (904511/1048576) (1080001/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (969/1024) (87745/1048576) (by norm_num) hx6
  have hc6r : (5147648429/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (326291623/500000000) := cos_encl2 _ (969/1024) (isub (5147648429/10000000000) (326291623/500000000) (imul_nn (2913252387/5000000000) (1169395223/2000000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-135771269/2000000000) (135771269/2000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1518966787/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (172035781/200000000) := sin_encl2 _ (969/1024) (iadd (1518966787/2000000000) (172035781/200000000) (imul_nn (8084109791/10000000000) (4056256597/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-30579741/625000000) (30579741/625000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5147648429/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (326291623/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1518966787/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (172035781/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (428970293/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1360673201/10000000000) := imul_nn (428970293/5000000000) (1360673201/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (39556389/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (896760981/5000000000) := imul_nn (39556389/312500000) (896760981/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4575092303/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6954782491/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-277283763/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-248495687/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp86 rp87 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (247655498192845819029/5888000000000000000) := imul_nn (192645104756383521/4600000000000000) (247655498192845819029/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4383089/1048576) (4573839/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (8747/2048) (95375/1048576) (by norm_num) hx7
  have hc7r : (-5094384397/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3431929609/10000000000) := cos_encl2 _ (8747/2048) (isub (-5094384397/10000000000) (-3431929609/10000000000) (imul_py (-106799817/250000000) (-2127160663/5000000000) pt45.1 hd7.1 (by norm_num)) (imul_nx (-822391717/10000000000) (822391717/10000000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-943014131/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8615607683/10000000000) := sin_encl2 _ (8747/2048) (iadd (-943014131/1000000000) (-8615607683/10000000000) (imul_py (-2260393751/2500000000) (-9004173989/10000000000) pt45.2 hd7.1 (by norm_num)) (imul_nx (-194283153/5000000000) (194283153/5000000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5094384397/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3431929609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-943014131/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8615607683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-464089043/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-24513761/500000000) := imul_px (-464089043/5000000000) (-24513761/500000000) hp7 hc7 (by norm_num)
  have hi7 : (-429534259/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1230799997/10000000000) := imul_px (-429534259/2500000000) (-1230799997/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3646914217/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6464507271/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-2245487333/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-369823921/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 8 (by norm_num) rp88 rp89 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1058600020597282820433/23552000000000000000) := imul_nn (205864712626211199/4600000000000000) (1058600020597282820433/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808343/1048576) (1012329/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (889/1024) (101993/1048576) (by norm_num) hx8
  have hc8r : (2844710789/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7204582697/10000000000) := cos_encl2 _ (889/1024) (isub (2844710789/5000000000) (7204582697/10000000000) (imul_nn (1607929269/2500000000) (6462287199/10000000000) pt48.1 hd8.1 (by norm_num)) (imul_px (-371147749/5000000000) (371147749/5000000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (6966762617/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8260012311/10000000000) := sin_encl2 _ (889/1024) (iadd (6966762617/10000000000) (8260012311/10000000000) (imul_nn (1898834261/2500000000) (1907859471/2500000000) pt48.2 hd8.1 (by norm_num)) (imul_px (-628574427/10000000000) (628574427/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (2844710789/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7204582697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (6966762617/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8260012311/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (711177019/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (29197487/250000000) := imul_nn (711177019/10000000000) (29197487/250000000) hp8 hc8 (by norm_num)
  have hi8 : (54427781/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (669494993/5000000000) := imul_nn (54427781/625000000) (669494993/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1089522809/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7632406751/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-362013017/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-70152849/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1226671/8388608) := rpow_mid 9 (by norm_num) rp90 rp91 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1118560890606199130769/23552000000000000000) := imul_nn (54381308289048279/1150000000000000) (1118560890606199130769/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3466015/1048576) (3681505/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1745/512) (107745/1048576) (by norm_num) hx9
  have hc9r : (-991741253/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1865010023/2000000000) := cos_encl2 _ (1745/512) (isub (-991741253/1000000000) (-1865010023/2000000000) (imul_py (-4823347261/5000000000) (-9595768123/10000000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-33839751/1250000000) (33839751/1250000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3625864787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1629490217/10000000000) := sin_encl2 _ (1745/512) (iadd (-3625864787/10000000000) (-1629490217/10000000000) (imul_py (-1317315909/5000000000) (-1310361593/5000000000) pt51.2 hd9.1 (by norm_num)) (imul_nx (-991232969/10000000000) (991232969/10000000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-991741253/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1865010023/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3625864787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1629490217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1450228971/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-518057753/5000000000) := imul_px (-1450228971/10000000000) (-518057753/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-265106153/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-181054263/10000000000) := imul_px (-265106153/5000000000) (-181054263/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (581572453/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1319258249/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1037585619/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-321359961/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1677719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (69915/524288) := rpow_mid 10 (by norm_num) rp92 rp93 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25482559055581957437/512000000000000000) := imul_nn (22795592420631789/460000000000000) (25482559055581957437/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2921853/524288) (3034755/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (5817/1024) (56451/524288) (by norm_num) hx10
  have hc10r : (7581136227/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1769858571/2000000000) := cos_encl2 _ (5817/1024) (isub (7581136227/10000000000) (1769858571/2000000000) (imul_nn (31997403/39062500) (4119546957/5000000000) pt54.1 hd10.1 (by norm_num)) (imul_nx (-610198941/10000000000) (610198941/10000000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1310866611/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-949449469/2000000000) := sin_encl2 _ (5817/1024) (iadd (-1310866611/2000000000) (-949449469/2000000000) (imul_py (-708401937/1250000000) (-704295613/1250000000) pt54.2 hd10.1 (by norm_num)) (imul_px (-887117559/10000000000) (887117559/10000000000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7581136227/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1769858571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1310866611/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-949449469/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (758112447/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (36877293/312500000) := imul_nn (758112447/10000000000) (36877293/312500000) hp10 hc10 (by norm_num)
  have hi10 : (-174807051/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-237361999/5000000000) := imul_px (-174807051/2000000000) (-237361999/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (458246839/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7776364621/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-5024377731/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-796083959/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-486022789/5000000000) (0) hM hS10 (by norm_num)
  have e2 := imul_px (-108602462251/10000000000) (-17133111291/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (758112447/1000000000) (36877293/31250000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-101993383359/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-5332377531/10000000000) := iadd (-101993383359/10000000000) (-5332377531/10000000000) (iadd (-109574507829/10000000000) (-17133111291/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7889815141/1000000000) (168086953333/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (0) (628047217/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (-174807051/200000000) (-237361999/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (83017344173/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (176827305883/10000000000) := isub (83017344173/10000000000) (176827305883/10000000000) (isub (78270104193/10000000000) (168086953333/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-36877293/2500000000) (0) hM hr10 (by norm_num)
  have u2 := imul_px (-18892365557/10000000000) (-10216886043/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-19039874729/10000000000) (-10216886043/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3263179663/2000000000) (25507412287/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (0) (109254407/10000000000) hM hi10 (by norm_num)
  have hYI := isub (4051660977/2500000000) (25507412287/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-58417231313/125000000) (-289490784499/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (80706521739/5000000000) (216151069973/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-551492954977/10000000000) (-10973328351/312500000) hw hr10 (by norm_num)
  have g2 := imul_px (-18892365557/10000000000) (-1915666133/2500000000) hwi hi10 (by norm_num)
  have hZ := iadd (-285192660267/5000000000) (-89702292941/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1529615467/1250000000) (25507412287/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (109942578081/5000000000) (408469757337/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-396232833601/10000000000) (-1555021951/80000000) g3 g4 (by norm_num)
  have hPR2 : (-101638151343/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (1197483403/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16740424437/2500000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (167104169397/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_zero
  have hdI : (16740424437/2500000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (7/8) (1) (509079/23552) (69915/524288) (0) (16740424437/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (509079/23552) ≤ t) (h4 : t ≤ (255639/11776)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (509079/23552) ≤ t ∧ t ≤ (255639/11776) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (176433336765901144053/11776000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88597726045695521463/5888000000000000000) := imul_nn (176433336765901144053/11776000000000000000) (88597726045695521463/5888000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (633257/262144) (650327/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (2507/1024) (8535/262144) (by norm_num) hx2
  have hc2r : (-197479417/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7478926719/10000000000) := cos_encl2 _ (2507/1024) (isub (-197479417/250000000) (-7478926719/10000000000) (imul_py (-7691089939/10000000000) (-384350673/500000000) pt60.1 hd2.1 (by norm_num)) (imul_px (-208086741/10000000000) (208086741/10000000000) pt60.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (383586187/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6641586283/10000000000) := sin_encl2 _ (2507/1024) (iadd (383586187/625000000) (6641586283/10000000000) (imul_nn (1596947223/2500000000) (6391176383/10000000000) pt60.2 hd2.1 (by norm_num)) (imul_nx (-2504099/100000000) (2504099/100000000) pt60.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-197479417/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7478926719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (383586187/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6641586283/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4307057619/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3739462467/10000000000) := imul_px (-4307057619/10000000000) (-3739462467/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (767172191/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (724270287/2000000000) := imul_nn (767172191/2500000000) (724270287/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (5692942381/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6260537533/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (767172191/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (724270287/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp78 rp79 h1 h2
  have hx3r : (279640222651199154531/11776000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280848146863054235361/11776000000000000000) := imul_nn (279640222651199154531/11776000000000000000) (280848146863054235361/11776000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5134707/1048576) (5242509/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5067/1024) (53901/1048576) (by norm_num) hx3
  have hc3r : (366766071/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (709133883/2500000000) := cos_encl2 _ (5067/1024) (isub (366766071/2000000000) (709133883/2500000000) (imul_nn (1166819659/5000000000) (2336726569/10000000000) pt61.1 hd3.1 (by norm_num)) (imul_nx (-499808963/10000000000) (499808963/10000000000) pt61.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2460817583/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9590190059/10000000000) := sin_encl2 _ (5067/1024) (iadd (-2460817583/2500000000) (-9590190059/10000000000) (imul_py (-9723153241/10000000000) (-194206143/200000000) pt61.2 hd3.1 (by norm_num)) (imul_px (-120117091/10000000000) (120117091/10000000000) pt61.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (366766071/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (709133883/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2460817583/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9590190059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (611276529/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (271173541/2500000000) := imul_nn (611276529/10000000000) (271173541/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-1882038451/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-639345737/2000000000) := imul_px (-1882038451/5000000000) (-639345737/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (630421891/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7345231697/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-347694069/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1698491/40000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp80 rp81 h1 h2
  have hx4r : (352866673532039009841/11776000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (17719545209127753921/588800000000000000) := imul_nn (352866673532039009841/11776000000000000000) (17719545209127753921/588800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5066883/1048576) (5202813/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10029/2048) (67965/1048576) (by norm_num) hx4
  have hc4r : (597181701/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2472527187/10000000000) := cos_encl2 _ (10029/2048) (isub (597181701/5000000000) (2472527187/10000000000) (imul_nn (1831517613/10000000000) (114710811/625000000) pt62.1 hd4.1 (by norm_num)) (imul_nx (-637154211/10000000000) (637154211/10000000000) pt62.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2487272469/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-605657251/625000000) := sin_encl2 _ (10029/2048) (iadd (-2487272469/2500000000) (-605657251/625000000) (imul_py (-9830127469/10000000000) (-9809478423/10000000000) pt62.2 hd4.1 (by norm_num)) (imul_px (-118962407/10000000000) (118962407/10000000000) pt62.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (597181701/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2472527187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2487272469/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-605657251/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (74647677/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (14701743/200000000) := imul_nn (74647677/2500000000) (14701743/200000000) hp4 hc4 (by norm_num)
  have hi4 : (-1478941901/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-302828481/1250000000) := imul_px (-1478941901/5000000000) (-302828481/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3301404809/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8080318847/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-182663597/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-999002549/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp82 rp83 h1 h2
  have hx5r : (819331043023564223193/23552000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (41143509849696840861/1177600000000000000) := imul_nn (819331043023564223193/23552000000000000000) (41143509849696840861/1177600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3535807/1048576) (3693633/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1765/512) (78913/1048576) (by norm_num) hx5
  have hc5r : (-9762922053/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4641482651/5000000000) := cos_encl2 _ (1765/512) (isub (-9762922053/10000000000) (-4641482651/5000000000) (imul_py (-9536446479/10000000000) (-2377360219/2500000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-113237787/5000000000) (113237787/5000000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-465879677/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-228314099/1000000000) := sin_encl2 _ (1765/512) (iadd (-465879677/1250000000) (-228314099/1000000000) (imul_py (-3009350189/10000000000) (-3000828217/10000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-717687227/10000000000) (717687227/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9762922053/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4641482651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-465879677/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-228314099/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2387708701/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1856591843/10000000000) := imul_px (-2387708701/10000000000) (-1856591843/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-18230361/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-228313949/5000000000) := imul_px (-18230361/200000000) (-228313949/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4215100917/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1555931751/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-456478999/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-613658249/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp84 rp85 h1 h2
  have hx6r : (912147118834673531559/23552000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (91608719790843654171/2355200000000000000) := imul_nn (912147118834673531559/23552000000000000000) (91608719790843654171/2355200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1079987/1048576) (1255757/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2281/2048) (87885/1048576) (by norm_num) hx6
  have hc6r : (182260157/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (103298749/200000000) := cos_encl2 _ (2281/2048) (isub (182260157/500000000) (103298749/200000000) (imul_nn (34354067/78125000) (2206410007/5000000000) pt64.1 hd6.1 (by norm_num)) (imul_px (-188029359/2500000000) (188029359/2500000000) pt64.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1714462269/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1868707893/2000000000) := sin_encl2 _ (2281/2048) (iadd (1714462269/2000000000) (1868707893/2000000000) (imul_nn (4471082987/5000000000) (2243421209/2500000000) pt64.2 hd6.1 (by norm_num)) (imul_px (-369854629/10000000000) (369854629/10000000000) pt64.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (182260157/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (103298749/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1714462269/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1868707893/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (607533277/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (16826857/156250000) := imul_nn (607533277/10000000000) (16826857/156250000) hp6 hc6 (by norm_num)
  have hi6 : (714358597/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (389636229/2000000000) := imul_nn (714358597/5000000000) (389636229/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2411317097/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1825161463/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-784018199/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-506451851/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp86 rp87 h1 h2
  have hx7r : (990621992770454206941/23552000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (124362631148644733589/2944000000000000000) := imul_nn (990621992770454206941/23552000000000000000) (124362631148644733589/2944000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2286753/524288) (2382175/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (9119/2048) (47711/524288) (by norm_num) hx7
  have hc7r : (-861974683/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-33565781/200000000) := cos_encl2 _ (9119/2048) (isub (-861974683/2500000000) (-33565781/200000000) (imul_py (-1284205661/5000000000) (-127888823/500000000) pt65.1 hd7.1 (by norm_num)) (imul_nx (-87948741/1000000000) (87948741/1000000000) pt65.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9898265683/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4695394859/5000000000) := sin_encl2 _ (9119/2048) (iadd (-9898265683/10000000000) (-4695394859/5000000000) (imul_py (-2416134093/2500000000) (-9624519029/10000000000) pt65.2 hd7.1 (by norm_num)) (imul_nx (-233729311/10000000000) (233729311/10000000000) pt65.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-861974683/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-33565781/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9898265683/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4695394859/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-314097229/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-59938841/2500000000) := imul_px (-314097229/5000000000) (-59938841/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (-1803427573/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-335385047/2500000000) := imul_px (-1803427573/10000000000) (-335385047/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (524304967/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (882611311/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4939500369/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1847992039/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 8 (by norm_num) rp88 rp89 h1 h2
  have hx8r : (1058600020596353242179/23552000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (531586356273719369553/11776000000000000000) := imul_nn (1058600020596353242179/23552000000000000000) (531586356273719369553/11776000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1011673/1048576) (1215527/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2175/2048) (101927/1048576) (by norm_num) hx8
  have hc8r : (1999609673/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5720090431/10000000000) := cos_encl2 _ (2175/2048) (isub (1999609673/5000000000) (5720090431/10000000000) (imul_nn (4848148177/10000000000) (761119/1562500) pt66.1 hd8.1 (by norm_num)) (imul_px (-848928831/10000000000) (848928831/10000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (8218609709/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9206873949/10000000000) := sin_encl2 _ (2175/2048) (iadd (8218609709/10000000000) (9206873949/10000000000) (imul_nn (4346055881/5000000000) (1091671487/1250000000) pt66.2 hd8.1 (by norm_num)) (imul_px (-473502053/10000000000) (473502053/10000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1999609673/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (5720090431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (8218609709/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9206873949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (499901941/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (927255737/10000000000) := imul_nn (499901941/10000000000) (927255737/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1027325233/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (149248107/1000000000) := imul_nn (1027325233/10000000000) (149248107/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (4694341677/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (319525849/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-122255473/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-355510969/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1226671/8388608) := rpow_mid 9 (by norm_num) rp90 rp91 h1 h2
  have hx9r : (279640222651317260859/5888000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (561696293725881718929/11776000000000000000) := imul_nn (279640222651317260859/5888000000000000000) (561696293725881718929/11776000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3680979/1048576) (3896621/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (925/256) (107821/1048576) (by norm_num) hx9
  have hc9r : (-2343813881/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4196848391/5000000000) := cos_encl2 _ (925/256) (isub (-2343813881/2500000000) (-4196848391/5000000000) (imul_py (-4454011377/5000000000) (-553808097/625000000) pt67.1 hd9.1 (by norm_num)) (imul_nx (-46723277/1000000000) (46723277/1000000000) pt67.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1091977757/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3603912109/10000000000) := sin_encl2 _ (925/256) (iadd (-1091977757/2000000000) (-3603912109/10000000000) (imul_py (-4543911381/10000000000) (-4519889513/10000000000) pt67.2 hd9.1 (by norm_num)) (imul_nx (-228994351/2500000000) (228994351/2500000000) pt67.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2343813881/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4196848391/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1091977757/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3603912109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1370949039/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-932631919/10000000000) := imul_px (-1370949039/10000000000) (-932631919/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-99800337/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-16017369/400000000) := imul_px (-99800337/1250000000) (-16017369/400000000) hp9 hs9 (by norm_num)
  have hS9 : (1661696319/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3527757153/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-588822229/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-377972597/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-881939289/10000000000) (0) hM hS9 (by norm_num)
  have e2 := imul_px (-51129730231/5000000000) (-4084959063/2500000000) hT hI9 (by norm_num)
  have e3 := icmul (-12338541351/10000000000) (-8393687271/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-57739970551/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-24733523523/10000000000) := iadd (-57739970551/5000000000) (-24733523523/10000000000) (iadd (-103141399751/10000000000) (-4084959063/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8979435933/1250000000) (76582227483/5000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (0) (588822229/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-898203033/1250000000) (-144156321/400000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (3742528663/500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (16035007923/1000000000) := isub (3742528663/500000000) (16035007923/1000000000) (isub (14249333047/2000000000) (76582227483/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (17136863/1000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-8666052429/5000000000) (-4327714309/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-8666052429/5000000000) (-2121014997/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-14880606377/5000000000) (-10079469359/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (0) (99800337/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-29861013091/10000000000) (-10079469359/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2356914404633/5000000000) (-4672128505039/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (162113302479/10000000000) (108542374321/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (217868808673/5000000000) (80780238451/1250000000) hw hr9 (by norm_num)
  have g2 := imul_px (-8666052429/5000000000) (-811446433/1250000000) hwi hi9 (by norm_num)
  have hZ := iadd (52300689061/1250000000) (39984396009/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-14880606377/5000000000) (-7559602019/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (187088015701/10000000000) (376353362981/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-81222915147/2000000000) (-202207219739/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-107363785993/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-1014385687/1000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (81169722473/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (34681659341/2000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1014385687/1000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (1014385687/1000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (81169722473/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (7/8) (1) (255639/11776) (1226671/8388608) (1014385687/1000000000) (81169722473/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (255639/11776) ≤ t) (h4 : t ≤ (513477/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (255639/11776) ≤ t ∧ t ≤ (513477/23552) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (88597726045462889973/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (177957567416417679909/11776000000000000000) := imul_nn (88597726045462889973/5888000000000000000) (177957567416417679909/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2601303/1048576) (2669225/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5147/2048) (33961/1048576) (by norm_num) hx2
  have hc2r : (-1656006367/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7895000877/10000000000) := cos_encl2 _ (5147/2048) (isub (-1656006367/2000000000) (-7895000877/10000000000) (imul_py (-4044818897/5000000000) (-4042697459/5000000000) pt94.1 hd2.1 (by norm_num)) (imul_px (-190394041/10000000000) (190394041/10000000000) pt94.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1122699329/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (767573741/1250000000) := sin_encl2 _ (5147/2048) (iadd (1122699329/2000000000) (767573741/1250000000) (imul_nn (2937750839/5000000000) (1175716979/2000000000) pt94.2 hd2.1 (by norm_num)) (imul_nx (-262005033/10000000000) (262005033/10000000000) pt94.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1656006367/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7895000877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1122699329/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (767573741/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4923337709/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4495367481/10000000000) := imul_px (-4923337709/10000000000) (-4495367481/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3196292269/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1825608799/5000000000) := imul_nn (3196292269/10000000000) (1825608799/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (5076662291/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5504632519/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3196292269/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1825608799/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (140424073431294358371/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (564112142148891599523/23552000000000000000) := imul_nn (140424073431294358371/5888000000000000000) (564112142148891599523/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2621095/524288) (2675033/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (1293/256) (26969/524288) (by norm_num) hx3
  have hc3r : (22110127/78125000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (475616387/1250000000) := cos_encl2 _ (1293/256) (isub (22110127/78125000) (475616387/1250000000) (imul_nn (3315317687/10000000000) (663941933/2000000000) pt95.1 hd3.1 (by norm_num)) (imul_nx (-485221431/10000000000) (485221431/10000000000) pt95.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-600228721/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9249652827/10000000000) := sin_encl2 _ (1293/256) (iadd (-600228721/625000000) (-9249652827/10000000000) (imul_py (-9432896043/10000000000) (-29438801/31250000) pt95.2 hd3.1 (by norm_num)) (imul_px (-170763493/10000000000) (170763493/10000000000) pt95.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (22110127/78125000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (475616387/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-600228721/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9249652827/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1159150971/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (834595459/5000000000) := imul_nn (1159150971/10000000000) (834595459/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2106521889/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-947118321/2500000000) := imul_px (-2106521889/5000000000) (-947118321/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (3117906631/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7173823437/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1016751509/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-68627843/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (177195452091044652081/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35591513483260737603/1177600000000000000) := imul_nn (177195452091044652081/5888000000000000000) (35591513483260737603/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2601303/524288) (2669225/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (5147/1024) (33961/524288) (by norm_num) hx4
  have hc4r : (493176209/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1852267729/5000000000) := cos_encl2 _ (5147/1024) (isub (493176209/2000000000) (1852267729/5000000000) (imul_nn (48155759/156250000) (3088447927/10000000000) pt96.1 hd4.1 (by norm_num)) (imul_nx (-616087531/10000000000) (616087531/10000000000) pt96.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1942236033/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9291115171/10000000000) := sin_encl2 _ (5147/1024) (iadd (-1942236033/2000000000) (-9291115171/10000000000) (imul_py (-2377781127/2500000000) (-2372792707/2500000000) pt96.2 hd4.1 (by norm_num)) (imul_px (-200055657/10000000000) (200055657/10000000000) pt96.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (493176209/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1852267729/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1942236033/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9291115171/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (199865669/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (654875801/5000000000) := imul_nn (199865669/2500000000) (654875801/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-3433422063/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-753067531/2500000000) := imul_px (-3433422063/10000000000) (-753067531/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3517637969/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8483575039/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1112543393/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-314952581/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (411435098496502378713/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (82640935096338136023/2355200000000000000) := imul_nn (411435098496502378713/11776000000000000000) (82640935096338136023/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1846811/524288) (1925605/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (921/256) (39397/524288) (by norm_num) hx5
  have hc5r : (-9308877569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8621637263/10000000000) := cos_encl2 _ (921/256) (isub (-9308877569/10000000000) (-8621637263/10000000000) (imul_py (-8977931097/10000000000) (-1790516747/2000000000) pt97.1 hd5.1 (by norm_num)) (imul_nx (-41368309/1250000000) (41368309/1250000000) pt97.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5078810509/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-743420849/2000000000) := sin_encl2 _ (921/256) (iadd (-5078810509/10000000000) (-743420849/2000000000) (imul_py (-4404174523/10000000000) (-4391740231/10000000000) pt97.2 hd5.1 (by norm_num)) (imul_nx (-337317993/5000000000) (337317993/5000000000) pt97.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9308877569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8621637263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5078810509/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-743420849/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2784004911/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2331719707/10000000000) := imul_px (-2784004911/10000000000) (-2331719707/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1518919257/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1005289941/10000000000) := imul_px (-1518919257/10000000000) (-1005289941/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4251271027/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1537963833/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-5969092829/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4154815751/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (458043598953751985319/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (184005455396254198353/4710400000000000000) := imul_nn (458043598953751985319/11776000000000000000) (184005455396254198353/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1255113/1048576) (1430839/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2623/2048) (87863/1048576) (by norm_num) hx6
  have hc6r : (102344203/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3662783873/10000000000) := cos_encl2 _ (2623/2048) (isub (102344203/500000000) (3662783873/10000000000) (imul_nn (1424907027/5000000000) (2859853879/10000000000) pt98.1 hd6.1 (by norm_num)) (imul_px (-401464997/5000000000) (401464997/5000000000) pt98.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1861813023/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9821974627/10000000000) := sin_encl2 _ (2623/2048) (iadd (1861813023/2000000000) (9821974627/10000000000) (imul_nn (1909739991/2000000000) (9582339787/10000000000) pt98.2 hd6.1 (by norm_num)) (imul_px (-5990871/250000000) (5990871/250000000) pt98.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (102344203/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3662783873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1861813023/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9821974627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (477359011/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (238857067/2500000000) := imul_nn (477359011/10000000000) (238857067/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (2170990633/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (12810191/50000000) := imul_nn (2170990633/10000000000) (12810191/50000000) hp6 hs6 (by norm_num)
  have hS6 : (2364315019/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17768209/25000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-949525549/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1592777551/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (497450524594112393181/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (249795026401733115327/5888000000000000000) := imul_nn (497450524594112393181/11776000000000000000) (249795026401733115327/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4763923/1048576) (4954861/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (9491/2048) (95469/1048576) (by norm_num) hx7
  have hc7r : (-1688009471/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (16324889/1250000000) := cos_encl2 _ (9491/2048) (isub (-1688009471/10000000000) (16324889/1250000000) (imul_py (-48770143/625000000) (-777088071/10000000000) pt99.1 hd7.1 (by norm_num)) (imul_nx (-907687183/10000000000) (907687183/10000000000) pt99.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-5020276927/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-985714209/1000000000) := sin_encl2 _ (9491/2048) (iadd (-5020276927/5000000000) (-985714209/1000000000) (imul_py (-996950837/1000000000) (-4964093787/5000000000) pt99.2 hd7.1 (by norm_num)) (imul_nx (-17761371/2500000000) (17761371/2500000000) pt99.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1688009471/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (16324889/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-5020276927/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-985714209/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-15689591/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (6069417/2000000000) := imul_px (-15689591/400000000) (6069417/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (-291638217/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1014094857/5000000000) := imul_px (-291638217/1250000000) (-1014094857/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (4336390263/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1427526137/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1532801983/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-724193453/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (531586356273252572739/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1067745404497594657779/23552000000000000000) := imul_nn (531586356273252572739/11776000000000000000) (1067745404497594657779/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1215511/1048576) (1419241/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2573/2048) (101865/1048576) (by norm_num) hx8
  have hc8r : (2154500951/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2008374497/5000000000) := cos_encl2 _ (2573/2048) (isub (2154500951/10000000000) (2008374497/5000000000) (imul_nn (3078327723/10000000000) (1546461111/5000000000) pt100.1 hd8.1 (by norm_num)) (imul_px (-230956693/2500000000) (230956693/2500000000) pt100.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (916433227/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9810135583/10000000000) := sin_encl2 _ (2573/2048) (iadd (916433227/1000000000) (9810135583/10000000000) (imul_nn (9464797399/10000000000) (4754835227/5000000000) pt100.2 hd8.1 (by norm_num)) (imul_px (-300465129/10000000000) (300465129/10000000000) pt100.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (2154500951/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2008374497/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (916433227/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9810135583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (397727543/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (844418129/10000000000) := imul_nn (397727543/10000000000) (844418129/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1691764101/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (10311643/50000000) := imul_nn (1691764101/10000000000) (10311643/50000000) hp8 hs8 (by norm_num)
  have hS8 : (2367058903/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3991024407/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4439443831/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-311727733/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (140424073431353666619/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1128224284297327744947/23552000000000000000) := imul_nn (140424073431353666619/2944000000000000000) (1128224284297327744947/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3896605/1048576) (4112099/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7821/2048) (107747/1048576) (by norm_num) hx9
  have hc9r : (-33747529/40000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7107892431/10000000000) := cos_encl2 _ (7821/2048) (isub (-33747529/40000000) (-7107892431/10000000000) (imul_py (-7792958223/10000000000) (-3875908229/5000000000) pt101.1 hd9.1 (by norm_num)) (imul_nx (-643924027/10000000000) (643924027/10000000000) pt101.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7067331909/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5432709161/10000000000) := sin_encl2 _ (7821/2048) (iadd (-7067331909/10000000000) (-5432709161/10000000000) (imul_py (-6266562227/10000000000) (-6233478843/10000000000) pt101.2 hd9.1 (by norm_num)) (imul_nx (-400384841/5000000000) (400384841/5000000000) pt101.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-33747529/40000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7107892431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7067331909/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-5432709161/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1623679891/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1192390057/10000000000) := imul_px (-1623679891/10000000000) (-1192390057/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1360109619/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-113921047/1250000000) := imul_px (-1360109619/10000000000) (-113921047/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (622087583/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6789658757/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-115991069/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2470007041/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (58863055058766564729/1177600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25702706212951343031/512000000000000000) := imul_nn (58863055058766564729/1177600000000000000) (25702706212951343031/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (6294925/1048576) (6520435/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12515/2048) (112755/1048576) (by norm_num) hx10
  have hc10r : (9610484149/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5018131053/5000000000) := cos_encl2 _ (12515/2048) (isub (9610484149/10000000000) (5018131053/5000000000) (imul_nn (9794893801/10000000000) (4925926227/5000000000) pt102.1 hd10.1 (by norm_num)) (imul_nx (-46102413/2500000000) (46102413/2500000000) pt102.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-86697509/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645635477/10000000000) := sin_encl2 _ (12515/2048) (iadd (-86697509/312500000) (-645635477/10000000000) (imul_py (-1714935347/10000000000) (-852510209/5000000000) pt102.2 hd10.1 (by norm_num)) (imul_px (-1059384941/10000000000) (1059384941/10000000000) pt102.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9610484149/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5018131053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-86697509/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-645635477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1479942231/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (446182289/2500000000) := imul_nn (1479942231/10000000000) (446182289/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-493352033/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-24855751/2500000000) := imul_px (-493352033/10000000000) (-24855751/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2295190073/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8574387913/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6292905483/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-513886009/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (306497774821331615163/5888000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1231264070991147167451/23552000000000000000) := imul_nn (306497774821331615163/5888000000000000000) (1231264070991147167451/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1875581/1048576) (2110851/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3893/2048) (117635/1048576) (by norm_num) hx11
  have hc11r : (-2151251807/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159523139/10000000000) := cos_encl2 _ (3893/2048) (isub (-2151251807/5000000000) (-2159523139/10000000000) (imul_py (-324121151/1000000000) (-3220815243/10000000000) pt103.1 hd11.1 (by norm_num)) (imul_px (-132661513/1250000000) (132661513/1250000000) pt103.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2259252041/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (392950907/400000000) := sin_encl2 _ (3893/2048) (iadd (2259252041/2500000000) (392950907/400000000) (imul_nn (2350156257/2500000000) (9460155811/10000000000) pt103.2 hd11.1 (by norm_num)) (imul_nx (-11363027/312500000) (11363027/312500000) pt103.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2151251807/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2159523139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2259252041/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (392950907/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-712323299/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-12310789/400000000) := imul_px (-712323299/10000000000) (-12310789/400000000) hp11 hc11 (by norm_num)
  have hi11 : (160991417/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1626425631/10000000000) := imul_nn (160991417/1250000000) (1626425631/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3878056847/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2066654547/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5004974147/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-471502207/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-2066654547/10000000000) (-363567829/5000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-54558829613/5000000000) (-10235593809/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-7835556289/10000000000) (-135418679/400000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-59509935031/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-24583790251/10000000000) := iadd (-59509935031/5000000000) (-24583790251/10000000000) (iadd (-111184313773/10000000000) (-5299580819/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1315417181/156250000) (45056877413/2500000000) hT hS11 (by norm_num)
  have f2 := imul_nx (176813327/10000000000) (1251243537/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (1770905587/1250000000) (17890681941/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (32522387053/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (165883451629/10000000000) := isub (32522387053/5000000000) (165883451629/10000000000) (isub (82935456047/10000000000) (7202027853/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (57706823/10000000000) (7123233/400000000) hM hr11 (by norm_num)
  have u2 := imul_nn (13979512517/5000000000) (35459075821/10000000000) hT hi11 (by norm_num)
  have hY := iadd (28016731857/10000000000) (17818578323/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-15529960539/10000000000) (-6681211339/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-50825801/1250000000) (-1931897/80000000) hM hi11 (by norm_num)
  have hYI := isub (-7644236707/5000000000) (-6274604931/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-594404339333/1250000000) (-942797011853/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1356779679/125000000) (136261517069/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (72541094267/5000000000) (338726447947/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (13979512517/10000000000) (5540480597/2500000000) hwi hi11 (by norm_num)
  have hZ := iadd (159061701051/10000000000) (72177674067/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-9706225337/10000000000) (-3340605669/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-96675445267/1250000000) (-303564453763/5000000000) hw hi11 (by norm_num)
  have hZI := isub (597422682189/10000000000) (770062956467/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-135633435499/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-35858153373/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (72708005981/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (179361498613/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (35858153373/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (35858153373/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (72708005981/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (3/4) (13/16) (513477/23552) (2777639/16777216) (35858153373/10000000000) (72708005981/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (255639/11776) ≤ t) (h4 : t ≤ (513477/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (255639/11776) ≤ t ∧ t ≤ (513477/23552) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (88597726045462889973/5888000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (177957567416417679909/11776000000000000000) := imul_nn (88597726045462889973/5888000000000000000) (177957567416417679909/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2601303/1048576) (2669225/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5147/2048) (33961/1048576) (by norm_num) hx2
  have hc2r : (-1656006367/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7895000877/10000000000) := cos_encl2 _ (5147/2048) (isub (-1656006367/2000000000) (-7895000877/10000000000) (imul_py (-4044818897/5000000000) (-4042697459/5000000000) pt94.1 hd2.1 (by norm_num)) (imul_px (-190394041/10000000000) (190394041/10000000000) pt94.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1122699329/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (767573741/1250000000) := sin_encl2 _ (5147/2048) (iadd (1122699329/2000000000) (767573741/1250000000) (imul_nn (2937750839/5000000000) (1175716979/2000000000) pt94.2 hd2.1 (by norm_num)) (imul_nx (-262005033/10000000000) (262005033/10000000000) pt94.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1656006367/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7895000877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1122699329/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (767573741/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4714604333/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-538097299/1250000000) := imul_px (-4714604333/10000000000) (-538097299/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (1530389891/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (437052243/1250000000) := imul_nn (1530389891/5000000000) (437052243/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (5285395667/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (711902701/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1530389891/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (437052243/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (140424073431294358371/5888000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (564112142148891599523/23552000000000000000) := imul_nn (140424073431294358371/5888000000000000000) (564112142148891599523/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2621095/524288) (2675033/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (1293/256) (26969/524288) (by norm_num) hx3
  have hc3r : (22110127/78125000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (475616387/1250000000) := cos_encl2 _ (1293/256) (isub (22110127/78125000) (475616387/1250000000) (imul_nn (3315317687/10000000000) (663941933/2000000000) pt95.1 hd3.1 (by norm_num)) (imul_nx (-485221431/10000000000) (485221431/10000000000) pt95.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-600228721/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9249652827/10000000000) := sin_encl2 _ (1293/256) (iadd (-600228721/625000000) (-9249652827/10000000000) (imul_py (-9432896043/10000000000) (-29438801/31250000) pt95.2 hd3.1 (by norm_num)) (imul_px (-170763493/10000000000) (170763493/10000000000) pt95.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (22110127/78125000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (475616387/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-600228721/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9249652827/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (541115467/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (155842501/1000000000) := imul_nn (541115467/5000000000) (155842501/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1966735117/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-884268547/2500000000) := imul_px (-1966735117/5000000000) (-884268547/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (6367626601/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3626823309/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-218172613/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-10164061/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (177195452091044652081/5888000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35591513483260737603/1177600000000000000) := imul_nn (177195452091044652081/5888000000000000000) (35591513483260737603/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2601303/524288) (2669225/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (5147/1024) (33961/524288) (by norm_num) hx4
  have hc4r : (493176209/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1852267729/5000000000) := cos_encl2 _ (5147/1024) (isub (493176209/2000000000) (1852267729/5000000000) (imul_nn (48155759/156250000) (3088447927/10000000000) pt96.1 hd4.1 (by norm_num)) (imul_nx (-616087531/10000000000) (616087531/10000000000) pt96.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1942236033/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9291115171/10000000000) := sin_encl2 _ (5147/1024) (iadd (-1942236033/2000000000) (-9291115171/10000000000) (imul_py (-2377781127/2500000000) (-2372792707/2500000000) pt96.2 hd4.1 (by norm_num)) (imul_px (-200055657/10000000000) (200055657/10000000000) pt96.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (493176209/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1852267729/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1942236033/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9291115171/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (733110503/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (600523809/5000000000) := imul_nn (733110503/10000000000) (600523809/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-629692437/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2762263871/10000000000) := imul_px (-629692437/2000000000) (-2762263871/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (443796069/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2113673559/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4021152637/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-560584023/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (411435098496502378713/11776000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (82640935096338136023/2355200000000000000) := imul_nn (411435098496502378713/11776000000000000000) (82640935096338136023/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1846811/524288) (1925605/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (921/256) (39397/524288) (by norm_num) hx5
  have hc5r : (-9308877569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8621637263/10000000000) := cos_encl2 _ (921/256) (isub (-9308877569/10000000000) (-8621637263/10000000000) (imul_py (-8977931097/10000000000) (-1790516747/2000000000) pt97.1 hd5.1 (by norm_num)) (imul_nx (-41368309/1250000000) (41368309/1250000000) pt97.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5078810509/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-743420849/2000000000) := sin_encl2 _ (921/256) (iadd (-5078810509/10000000000) (-743420849/2000000000) (imul_py (-4404174523/10000000000) (-4391740231/10000000000) pt97.2 hd5.1 (by norm_num)) (imul_nx (-337317993/5000000000) (337317993/5000000000) pt97.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9308877569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8621637263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5078810509/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-743420849/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2517586457/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2108583179/10000000000) := imul_px (-2517586457/10000000000) (-2108583179/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-274712917/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-181817519/2000000000) := imul_px (-274712917/2000000000) (-181817519/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (4583150647/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6346111057/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2697358611/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-371200771/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (458043598953751985319/11776000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (184005455396254198353/4710400000000000000) := imul_nn (458043598953751985319/11776000000000000000) (184005455396254198353/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1255113/1048576) (1430839/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2623/2048) (87863/1048576) (by norm_num) hx6
  have hc6r : (102344203/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3662783873/10000000000) := cos_encl2 _ (2623/2048) (isub (102344203/500000000) (3662783873/10000000000) (imul_nn (1424907027/5000000000) (2859853879/10000000000) pt98.1 hd6.1 (by norm_num)) (imul_px (-401464997/5000000000) (401464997/5000000000) pt98.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1861813023/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9821974627/10000000000) := sin_encl2 _ (2623/2048) (iadd (1861813023/2000000000) (9821974627/10000000000) (imul_nn (1909739991/2000000000) (9582339787/10000000000) pt98.2 hd6.1 (by norm_num)) (imul_px (-5990871/250000000) (5990871/250000000) pt98.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (102344203/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3662783873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1861813023/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9821974627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (426786363/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (213552047/2500000000) := imul_nn (426786363/10000000000) (213552047/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1940990271/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1145305243/5000000000) := imul_nn (1940990271/10000000000) (1145305243/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (500993701/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1440063849/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3453726951/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-177674653/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (497450524594112393181/11776000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (249795026401733115327/5888000000000000000) := imul_nn (497450524594112393181/11776000000000000000) (249795026401733115327/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4763923/1048576) (4954861/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (9491/2048) (95469/1048576) (by norm_num) hx7
  have hc7r : (-1688009471/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (16324889/1250000000) := cos_encl2 _ (9491/2048) (isub (-1688009471/10000000000) (16324889/1250000000) (imul_py (-48770143/625000000) (-777088071/10000000000) pt99.1 hd7.1 (by norm_num)) (imul_nx (-907687183/10000000000) (907687183/10000000000) pt99.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-5020276927/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-985714209/1000000000) := sin_encl2 _ (9491/2048) (iadd (-5020276927/5000000000) (-985714209/1000000000) (imul_py (-996950837/1000000000) (-4964093787/5000000000) pt99.2 hd7.1 (by norm_num)) (imul_nx (-17761371/2500000000) (17761371/2500000000) pt99.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1688009471/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (16324889/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-5020276927/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-985714209/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-347322619/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (26871903/10000000000) := imul_px (-347322619/10000000000) (26871903/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2065931217/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-448983017/2500000000) := imul_px (-2065931217/10000000000) (-448983017/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (4662614391/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1806797787/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-689957271/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-804332323/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (531586356273252572739/11776000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1067745404497594657779/23552000000000000000) := imul_nn (531586356273252572739/11776000000000000000) (1067745404497594657779/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (1215511/1048576) (1419241/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2573/2048) (101865/1048576) (by norm_num) hx8
  have hc8r : (2154500951/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2008374497/5000000000) := cos_encl2 _ (2573/2048) (isub (2154500951/10000000000) (2008374497/5000000000) (imul_nn (3078327723/10000000000) (1546461111/5000000000) pt100.1 hd8.1 (by norm_num)) (imul_px (-230956693/2500000000) (230956693/2500000000) pt100.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (916433227/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9810135583/10000000000) := sin_encl2 _ (2573/2048) (iadd (916433227/1000000000) (9810135583/10000000000) (imul_nn (9464797399/10000000000) (4754835227/5000000000) pt100.2 hd8.1 (by norm_num)) (imul_px (-300465129/10000000000) (300465129/10000000000) pt100.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (2154500951/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2008374497/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (916433227/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9810135583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (174627457/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (370752747/5000000000) := imul_nn (174627457/5000000000) (370752747/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (371395529/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (452746079/2500000000) := imul_nn (371395529/2500000000) (452746079/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (1002373861/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3984348321/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1008519013/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-87896561/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (140424073431353666619/2944000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1128224284297327744947/23552000000000000000) := imul_nn (140424073431353666619/2944000000000000000) (1128224284297327744947/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3896605/1048576) (4112099/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7821/2048) (107747/1048576) (by norm_num) hx9
  have hc9r : (-33747529/40000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7107892431/10000000000) := cos_encl2 _ (7821/2048) (isub (-33747529/40000000) (-7107892431/10000000000) (imul_py (-7792958223/10000000000) (-3875908229/5000000000) pt101.1 hd9.1 (by norm_num)) (imul_nx (-643924027/10000000000) (643924027/10000000000) pt101.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7067331909/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5432709161/10000000000) := sin_encl2 _ (7821/2048) (iadd (-7067331909/10000000000) (-5432709161/10000000000) (imul_py (-6266562227/10000000000) (-6233478843/10000000000) pt101.2 hd9.1 (by norm_num)) (imul_nx (-400384841/5000000000) (400384841/5000000000) pt101.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-33747529/40000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7107892431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7067331909/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-5432709161/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1415338299/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1039389103/10000000000) := imul_px (-1415338299/10000000000) (-1039389103/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-592793951/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-794426583/10000000000) := imul_px (-592793951/5000000000) (-794426583/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1798265503/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6929307539/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2609831977/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2200771559/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-324811291/2500000000) (-3596531/80000000) hM hS9 (by norm_num)
  have e2 := imul_px (-56899146317/5000000000) (-4777539407/1000000000) hT hI9 (by norm_num)
  have e3 := icmul (-12738044691/10000000000) (-9354501927/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-127835582489/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-14394865593/2500000000) := iadd (-127835582489/10000000000) (-14394865593/2500000000) (iadd (-57548768899/5000000000) (-9644992089/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (78075202941/10000000000) (377679183/25000000) hT hS9 (by norm_num)
  have f2 := imul_nx (68774111/2500000000) (61167937/625000000) hM hI9 (by norm_num)
  have f3 := icmul (-5335145559/5000000000) (-7149839247/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (21061588799/2500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (80733433937/5000000000) := isub (21061588799/2500000000) (80733433937/5000000000) (isub (77096515949/10000000000) (37699144189/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (129923637/10000000000) (66343983/2500000000) hM hr9 (by norm_num)
  have u2 := imul_px (-3231000123/1250000000) (-4311447377/2500000000) hT hi9 (by norm_num)
  have hY := iadd (-25718077347/10000000000) (-2122551697/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-15428491503/5000000000) (-2820444027/1250000000) hT hr9 (by norm_num)
  have v2 := imul_nx (49651661/5000000000) (55574433/2500000000) hM hi9 (by norm_num)
  have hYI := isub (-15539640369/5000000000) (-11331427769/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-74294438901/156250000) (-942718886853/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1356779679/100000000) (163513820483/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (489925869093/10000000000) (168242823647/2500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-9693000369/5000000000) (-5389309221/5000000000) hwi hi9 (by norm_num)
  have hZ := iadd (94107973671/2000000000) (331096338073/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4628547451/2000000000) (-2820444027/2000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (187230236003/5000000000) (563728562861/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-146717825029/2500000000) (-388562692141/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-114988525069/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-38589010029/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (18028757889/2000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (86704352769/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (38589010029/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (38589010029/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (18028757889/2000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (13/16) (7/8) (513477/23552) (175905/1048576) (38589010029/10000000000) (18028757889/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

end RB2_H2_c9
end EM

#print axioms EM.RB2_H2_c9.tile0
#print axioms EM.RB2_H2_c9.tile1
#print axioms EM.RB2_H2_c9.tile2
#print axioms EM.RB2_H2_c9.tile3
#print axioms EM.RB2_H2_c9.tile4
#print axioms EM.RB2_H2_c9.tile5
#print axioms EM.RB2_H2_c9.tile6
#print axioms EM.RB2_H2_c9.tile7
