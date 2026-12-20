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
namespace RB2_H_c1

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

theorem pt0 : ((3365561187/10000000000) ≤ Real.cos (1257/1024) ∧ Real.cos (1257/1024) ≤ (841390297/2500000000)) ∧ ((4708317053/5000000000) ≤ Real.sin (1257/1024) ∧ Real.sin (1257/1024) ≤ (9416634107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1577416271/2000000000) ≤ Real.cos (1439/256) ∧ Real.cos (1439/256) ≤ (1971770339/2500000000)) ∧ ((-6147678237/10000000000) ≤ Real.sin (1439/256) ∧ Real.sin (1439/256) ≤ (-1536919559/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 4 4 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 3 4 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((126887447/2500000000) ≤ Real.cos (3113/2048) ∧ Real.cos (3113/2048) ≤ (507549789/10000000000)) ∧ ((4993555677/5000000000) ≤ Real.sin (3113/2048) ∧ Real.sin (3113/2048) ≤ (1997422271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((9804177959/10000000000) ≤ Real.cos (6231/1024) ∧ Real.cos (6231/1024) ≤ (245104449/250000000)) ∧ ((-984643913/5000000000) ≤ Real.sin (6231/1024) ∧ Real.sin (6231/1024) ≤ (-78771513/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 3 4 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 2 4 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-9948478643/10000000000) ≤ Real.cos (3113/1024) ∧ Real.cos (3113/1024) ≤ (-4974239321/5000000000)) ∧ ((1013791251/10000000000) ≤ Real.sin (3113/1024) ∧ Real.sin (3113/1024) ≤ (253447813/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 3 4 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 2 4 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((232671169/312500000) ≤ Real.cos (11371/2048) ∧ Real.cos (11371/2048) ≤ (7445477409/10000000000)) ∧ ((-3337846093/5000000000) ≤ Real.sin (11371/2048) ∧ Real.sin (11371/2048) ≤ (-1335138437/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 3 4 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 2 4 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 4 4 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 3 4 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt20 : ((-419164533/2500000000) ≤ Real.cos (1781/1024) ∧ Real.cos (1781/1024) ≤ (-1676658131/10000000000)) ∧ ((4929219449/5000000000) ≤ Real.sin (1781/1024) ∧ Real.sin (1781/1024) ≤ (9858438899/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt21 : ((1236073087/1250000000) ≤ Real.cos (153/1024) ∧ Real.cos (153/1024) ≤ (9888584697/10000000000)) ∧ ((46518359/312500000) ≤ Real.sin (153/1024) ∧ Real.sin (153/1024) ≤ (1488587489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((-1887229639/2000000000) ≤ Real.cos (7125/2048) ∧ Real.cos (7125/2048) ≤ (-4718074097/5000000000)) ∧ ((-1655227119/5000000000) ≤ Real.sin (7125/2048) ∧ Real.sin (7125/2048) ≤ (-3310454237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((4877667163/5000000000) ≤ Real.cos (6207/1024) ∧ Real.cos (6207/1024) ≤ (9755334327/10000000000)) ∧ ((-1099255677/5000000000) ≤ Real.sin (6207/1024) ∧ Real.sin (6207/1024) ≤ (-2198511353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((-1548824977/5000000000) ≤ Real.cos (1931/1024) ∧ Real.cos (1931/1024) ≤ (-3097649953/10000000000)) ∧ ((9508131507/10000000000) ≤ Real.sin (1931/1024) ∧ Real.sin (1931/1024) ≤ (2377032877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((9283455329/10000000000) ≤ Real.cos (195/512) ∧ Real.cos (195/512) ≤ (928345533/1000000000)) ∧ ((743436807/2000000000) ≤ Real.sin (195/512) ∧ Real.sin (195/512) ≤ (929296009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((-4040456477/5000000000) ≤ Real.cos (1931/512) ∧ Real.cos (1931/512) ≤ (-8080912953/10000000000)) ∧ ((-47124581/80000000) ≤ Real.sin (1931/512) ∧ Real.sin (1931/512) ≤ (-368160789/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((9930820993/10000000000) ≤ Real.cos (13109/2048) ∧ Real.cos (13109/2048) ≤ (4965410497/5000000000)) ∧ ((1174220761/10000000000) ≤ Real.sin (13109/2048) ∧ Real.sin (13109/2048) ≤ (587110381/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((-3205018481/5000000000) ≤ Real.cos (2321/1024) ∧ Real.cos (2321/1024) ≤ (-6410036961/10000000000)) ∧ ((1918844479/2500000000) ≤ Real.sin (2321/1024) ∧ Real.sin (2321/1024) ≤ (7675377917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp29 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 3 4 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 2 4 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt31 : ((-5882498191/10000000000) ≤ Real.cos (8363/2048) ∧ Real.cos (8363/2048) ≤ (-588249819/1000000000)) ∧ ((-8086792631/10000000000) ≤ Real.sin (8363/2048) ∧ Real.sin (8363/2048) ≤ (-808679263/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp32 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 3 4 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 2 4 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt34 : ((-74799101/312500000) ≤ Real.cos (29/16) ∧ Real.cos (29/16) ≤ (-2393571231/10000000000)) ∧ ((9709315977/10000000000) ≤ Real.sin (29/16) ∧ Real.sin (29/16) ≤ (4854657989/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((9650566839/10000000000) ≤ Real.cos (543/2048) ∧ Real.cos (543/2048) ≤ (241264171/250000000)) ∧ ((2620412119/10000000000) ≤ Real.sin (543/2048) ∧ Real.sin (543/2048) ≤ (65510303/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((-8854163353/10000000000) ≤ Real.cos (29/8) ∧ Real.cos (29/8) ≤ (-1106770419/1250000000)) ∧ ((-4647987881/10000000000) ≤ Real.sin (29/8) ∧ Real.sin (29/8) ≤ (-116199697/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((-2223959753/5000000000) ≤ Real.cos (4161/2048) ∧ Real.cos (4161/2048) ≤ (-889583901/2000000000)) ∧ ((8956339211/10000000000) ≤ Real.sin (4161/2048) ∧ Real.sin (4161/2048) ≤ (2239084803/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp38 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 5 8 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 4 8 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt40 : ((8180448221/10000000000) ≤ Real.cos (1255/2048) ∧ Real.cos (1255/2048) ≤ (4090224111/5000000000)) ∧ ((287577237/500000000) ≤ Real.sin (1255/2048) ∧ Real.sin (1255/2048) ≤ (5751544741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 5 8 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 4 8 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((-1509827839/2500000000) ≤ Real.cos (8323/2048) ∧ Real.cos (8323/2048) ≤ (-1207862271/2000000000)) ∧ ((-498147813/625000000) ≤ Real.sin (8323/2048) ∧ Real.sin (8323/2048) ≤ (-7970365007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 5 8 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 4 8 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((560719337/625000000) ≤ Real.cos (937/2048) ∧ Real.cos (937/2048) ≤ (8971509393/10000000000)) ∧ ((1104310283/2500000000) ≤ Real.sin (937/2048) ∧ Real.sin (937/2048) ≤ (4417241133/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 5 8 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 4 8 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((-878987609/1000000000) ≤ Real.cos (677/256) ∧ Real.cos (677/256) ≤ (-8789876089/10000000000)) ∧ ((4768446113/10000000000) ≤ Real.sin (677/256) ∧ Real.sin (677/256) ≤ (2384223057/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 5 8 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 4 8 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((-216123921/400000000) ≤ Real.cos (2193/1024) ∧ Real.cos (2193/1024) ≤ (-675387253/1250000000)) ∧ ((525916357/625000000) ≤ Real.sin (2193/1024) ∧ Real.sin (2193/1024) ≤ (8414661713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((3531207551/5000000000) ≤ Real.cos (1611/2048) ∧ Real.cos (1611/2048) ≤ (7062415103/10000000000)) ∧ ((1415941989/2000000000) ≤ Real.sin (1611/2048) ∧ Real.sin (1611/2048) ≤ (3539854973/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-1040326587/2500000000) ≤ Real.cos (2193/512) ∧ Real.cos (2193/512) ≤ (-4161306347/10000000000)) ∧ ((-284157763/312500000) ≤ Real.sin (2193/512) ∧ Real.sin (2193/512) ≤ (-1818609683/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((7571128369/10000000000) ≤ Real.cos (729/1024) ∧ Real.cos (729/1024) ≤ (757112837/1000000000)) ∧ ((6532841281/10000000000) ≤ Real.sin (729/1024) ∧ Real.sin (729/1024) ≤ (3266420641/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-300218481/500000000) ≤ Real.cos (567/256) ∧ Real.cos (567/256) ≤ (-6004369619/10000000000)) ∧ ((7996720919/10000000000) ≤ Real.sin (567/256) ∧ Real.sin (567/256) ≤ (199918023/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((3098861701/5000000000) ≤ Real.cos (231/256) ∧ Real.cos (231/256) ≤ (6197723403/10000000000)) ∧ ((7847816551/10000000000) ≤ Real.sin (231/256) ∧ Real.sin (231/256) ≤ (980977069/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-2794197753/10000000000) ≤ Real.cos (9071/2048) ∧ Real.cos (9071/2048) ≤ (-349274719/1250000000)) ∧ ((-480084521/500000000) ≤ Real.sin (9071/2048) ∧ Real.sin (9071/2048) ≤ (-9601690419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((6357350427/10000000000) ≤ Real.cos (903/1024) ∧ Real.cos (903/1024) ≤ (1589337607/2500000000)) ∧ ((7719073489/10000000000) ≤ Real.sin (903/1024) ∧ Real.sin (903/1024) ≤ (771907349/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (85/8) ≤ t) (h4 : t ≤ (707/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (85/8) ≤ t ∧ t ≤ (707/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (5891751034751619/800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (245027528328254819/32000000000000000) := imul_nn (5891751034751619/800000000000000) (245027528328254819/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1133669/1048576) (1440667/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1257/1024) (153499/1048576) (by norm_num) hx2
  have hc2r : (1951017361/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (474404393/1000000000) := cos_encl2 _ (1257/1024) (isub (1951017361/10000000000) (474404393/1000000000) (imul_nn (3329500103/10000000000) (841390297/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-689241371/5000000000) (689241371/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (176461189/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (495465603/500000000) := sin_encl2 _ (1257/1024) (iadd (176461189/200000000) (495465603/500000000) (imul_nn (9315737403/10000000000) (9416634107/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-492677953/10000000000) (492677953/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1951017361/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (474404393/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (176461189/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (495465603/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (975508447/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (705206539/2500000000) := imul_nn (975508447/10000000000) (705206539/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4411528673/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1473028447/2500000000) := imul_nn (4411528673/10000000000) (1473028447/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (10975508447/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3205206539/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4411528673/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1473028447/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (9338204453671013/800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (776718888088982293/64000000000000000) := imul_nn (9338204453671013/800000000000000) (776718888088982293/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 1 (5650921/1048576) (6137367/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1439/256) (243223/1048576) (by norm_num) hx3
  have hc3r : (3124458817/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (931306931/1000000000) := cos_encl2 _ (1439/256) (isub (3124458817/5000000000) (931306931/1000000000) (imul_nn (1918726397/2500000000) (1971770339/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-712993977/5000000000) (712993977/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-199428259/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2076421609/5000000000) := sin_encl2 _ (1439/256) (iadd (-199428259/250000000) (-2076421609/5000000000) (imul_py (-6147678237/10000000000) (-5982295341/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1829452123/10000000000) (1829452123/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3124458817/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (931306931/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-199428259/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2076421609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (83318867/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1021391079/2500000000) := imul_nn (83318867/400000000) (1021391079/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-3499499259/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-276856099/2000000000) := imul_px (-3499499259/10000000000) (-276856099/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (6529240061/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2113298809/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (456014707/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4507833293/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-2113298809/5000000000) (0) hM hS3 (by norm_num)
  have e2 := imul_nn (9690312523/10000000000) (49797470909/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (249956601/400000000) (3064173237/2500000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1171262993/1000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (62054163857/10000000000) := iadd (1171262993/1000000000) (62054163857/10000000000) (iadd (1092742981/2000000000) (49797470909/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2167911739/156250000) (93381391123/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-281739581/2500000000) (0) hM hI3 (by norm_num)
  have f3 := icmul (-10498497777/10000000000) (-830568297/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (142899192781/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (198388238347/10000000000) := isub (142899192781/10000000000) (198388238347/10000000000) (isub (2167911739/156250000) (18788974057/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1021391079/10000000000) (0) hM hr3 (by norm_num)
  have u2 := imul_px (-38658530877/10000000000) (-14707980259/10000000000) hT hi3 (by norm_num)
  have hY := iadd (-9919980489/2500000000) (-14707980259/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11065787023/5000000000) (1410397447/312500000) hT hr3 (by norm_num)
  have v2 := imul_nx (0) (174974963/2000000000) hM hi3 (by norm_num)
  have hYI := isub (21256699231/10000000000) (1410397447/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1222834472657/10000000000) (-7225/64) hm hsq (by norm_num)
  have hwi := imul_nn (85/16) (707/64) hT h2s (by norm_num)
  have g1 := imul_py (-499596888587/10000000000) (-29393496781/1250000000) hw hr3 (by norm_num)
  have g2 := imul_px (-38658530877/10000000000) (-7353990129/10000000000) hwi hi3 (by norm_num)
  have hZ := iadd (-67281927433/1250000000) (-242501964377/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (11065787023/10000000000) (1410397447/312500000) hwi hr3 (by norm_num)
  have g4 := imul_nx (31254458051/2000000000) (85586166619/2000000000) hw hi3 (by norm_num)
  have hZI := isub (-52108130759/1250000000) (-111139571951/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4115080629/10000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (37578979579/5000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (21750649803/2000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (184672678401/10000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4115080629/10000000000)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (21750649803/2000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (3/4) (1) (707/64) (3680011/8388608) (4115080629/10000000000) (21750649803/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (707/64) ≤ t) (h4 : t ≤ (367/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (707/64) ≤ t ∧ t ≤ (367/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2r : (245027528327611449/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (127192507632913039/16000000000000000) := imul_nn (245027528327611449/32000000000000000) (127192507632913039/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1440419/1048576) (1747293/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3113/2048) (153437/1048576) (by norm_num) hx2
  have hc2r : (-2997773/31250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1968953069/10000000000) := cos_encl2 _ (3113/2048) (isub (-2997773/31250000) (1968953069/10000000000) (imul_nn (6276449/125000000) (507549789/10000000000) pt6.1 hd2.1 (by norm_num)) (imul_px (-18267541/125000000) (18267541/125000000) pt6.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9805919351/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (10061380571/10000000000) := sin_encl2 _ (3113/2048) (iadd (9805919351/10000000000) (10061380571/10000000000) (imul_nn (9880188567/10000000000) (1997422271/2000000000) pt6.2 hd2.1 (by norm_num)) (imul_px (-2320913/312500000) (2320913/312500000) pt6.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2997773/31250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1968953069/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9805919351/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (10061380571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-339159379/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (348065099/2500000000) := imul_px (-339159379/5000000000) (348065099/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (233225327/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1778618027/2500000000) := imul_nn (233225327/400000000) (1778618027/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (4660840621/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2848065099/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (233225327/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1778618027/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp10 rp11 h1 h2
  have hx3r : (388359444043847423/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (403190709941522633/32000000000000000) := imul_nn (388359444043847423/32000000000000000) (403190709941522633/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 1 (1534341/262144) (1655931/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (6231/1024) (60795/262144) (by norm_num) hx3
  have hc3r : (9083815873/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (5130442201/5000000000) := cos_encl2 _ (6231/1024) (isub (9083815873/10000000000) (5130442201/5000000000) (imul_nn (1908104463/2000000000) (245104449/250000000) pt9.1 hd3.1 (by norm_num)) (imul_nx (-228353221/5000000000) (228353221/5000000000) pt9.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-848603811/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (44675229/1250000000) := sin_encl2 _ (6231/1024) (iadd (-848603811/2000000000) (44675229/1250000000) (imul_py (-984643913/5000000000) (-1916329397/10000000000) pt9.2 hd3.1 (by norm_num)) (imul_px (-2273731229/10000000000) (2273731229/10000000000) pt9.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (9083815873/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5130442201/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-848603811/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (44675229/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (159399603/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (5924126101/10000000000) := imul_nn (159399603/400000000) (5924126101/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2449708909/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (41269221/2000000000) := imul_px (-2449708909/10000000000) (41269221/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (13306671317/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17316386497/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1690462133/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7320818213/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp13 rp14 h1 h2
  have hx4r : (490055056655551653/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (25438501526566313/1600000000000000) := imul_nn (490055056655551653/32000000000000000) (25438501526566313/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (2880839/1048576) (3494585/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3113/1024) (306873/1048576) (by norm_num) hx4
  have hc4r : (-10245171647/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1153218961/1250000000) := cos_encl2 _ (3113/1024) (isub (-10245171647/10000000000) (-1153218961/1250000000) (imul_py (-9948478643/10000000000) (-2380611173/2500000000) pt12.1 hd4.1 (by norm_num)) (imul_px (-74173251/2500000000) (74173251/2500000000) pt12.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-970557141/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3925282157/10000000000) := sin_encl2 _ (3113/1024) (iadd (-970557141/5000000000) (3925282157/10000000000) (imul_nn (970376623/10000000000) (253447813/2500000000) pt12.2 hd4.1 (by norm_num)) (imul_nx (-582298181/2000000000) (582298181/2000000000) pt12.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-10245171647/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1153218961/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-970557141/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3925282157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1024517409/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3261794359/10000000000) := imul_px (-1024517409/2000000000) (-3261794359/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-970557373/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1962641547/10000000000) := imul_px (-970557373/10000000000) (1962641547/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (511505267/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7027296069/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2410366893/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (116043247/125000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp16 rp17 h1 h2
  have hx5r : (1137872604090249069/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (59066371386364133/3200000000000000) := imul_nn (1137872604090249069/64000000000000000) (59066371386364133/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 2 (5465827/1048576) (6178077/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (11371/2048) (356125/1048576) (by norm_num) hx5
  have hc5r : (1187206193/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1942544899/2000000000) := cos_encl2 _ (11371/2048) (isub (1187206193/2500000000) (1942544899/2000000000) (imul_nn (3508035929/5000000000) (7445477409/10000000000) pt15.1 hd5.1 (by norm_num)) (imul_nx (-1133623543/5000000000) (1133623543/5000000000) pt15.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4602189661/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58781181/156250000) := sin_encl2 _ (11371/2048) (iadd (-4602189661/5000000000) (-58781181/156250000) (imul_py (-3337846093/5000000000) (-39316767/62500000) pt15.2 hd5.1 (by norm_num)) (imul_px (-79021473/312500000) (79021473/312500000) pt15.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1187206193/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1942544899/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4602189661/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-58781181/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (710114523/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (4343664129/10000000000) := imul_nn (710114523/5000000000) (4343664129/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-257270323/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-281274613/2500000000) := imul_px (-257270323/625000000) (-281274613/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (4802156659/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18398256267/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-68238331/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2039590327/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-4599564067/5000000000) (-2401078329/10000000000) hM hS5 (by norm_num)
  have e2 := imul_px (-19565208967/10000000000) (23391551563/2500000000) hT hI5 (by norm_num)
  have e3 := icmul (710114523/1000000000) (4343664129/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (-21663191871/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (14110431071/1250000000) := iadd (-21663191871/10000000000) (14110431071/1250000000) (iadd (-28764337101/10000000000) (91165127923/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (26524412171/2500000000) (211005001563/10000000000) hT hS5 (by norm_num)
  have f2 := imul_nx (-2039590327/5000000000) (426489569/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (-257270323/125000000) (-281274613/500000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (55435080903/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (235665808057/10000000000) := isub (55435080903/5000000000) (235665808057/10000000000) (isub (52622334773/5000000000) (215084182217/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-434366413/2000000000) (-355057261/10000000000) hM hr5 (by norm_num)
  have u2 := imul_px (-47209104271/10000000000) (-12428821961/10000000000) hT hi5 (by norm_num)
  have hY := iadd (-3086308521/625000000) (-6391939611/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7844546371/5000000000) (2490819899/500000000) hT hr5 (by norm_num)
  have v2 := imul_nx (281274613/10000000000) (257270323/1250000000) hM hi5 (by norm_num)
  have hYI := isub (6815465079/5000000000) (49535123367/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-135073/1024) (-76349029541/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (367/64) hT h2s (by norm_num)
  have g1 := imul_py (-71620086047/1250000000) (-8674648751/500000000) hw hr5 (by norm_num)
  have g2 := imul_px (-2950569017/1250000000) (0) hwi hi5 (by norm_num)
  have hZ := iadd (-9321331883/156250000) (-8674648751/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (2490819899/1000000000) hwi hr5 (by norm_num)
  have g4 := imul_nx (137440279917/10000000000) (542973036541/10000000000) hw hi5 (by norm_num)
  have hZI := isub (-542973036541/10000000000) (-112532080927/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-25214006269/10000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (134682367153/10000000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9631631189/1250000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (28371851037/1250000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_zero
  have hdI : (9631631189/1250000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (1/2) (3/4) (367/32) (3751501/8388608) (0) (9631631189/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (707/64) ≤ t) (h4 : t ≤ (367/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (707/64) ≤ t ∧ t ≤ (367/32) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (245027528327611449/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (127192507632913039/16000000000000000) := imul_nn (245027528327611449/32000000000000000) (127192507632913039/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1440419/1048576) (1747293/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3113/2048) (153437/1048576) (by norm_num) hx2
  have hc2r : (-2997773/31250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1968953069/10000000000) := cos_encl2 _ (3113/2048) (isub (-2997773/31250000) (1968953069/10000000000) (imul_nn (6276449/125000000) (507549789/10000000000) pt6.1 hd2.1 (by norm_num)) (imul_px (-18267541/125000000) (18267541/125000000) pt6.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9805919351/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (10061380571/10000000000) := sin_encl2 _ (3113/2048) (iadd (9805919351/10000000000) (10061380571/10000000000) (imul_nn (9880188567/10000000000) (1997422271/2000000000) pt6.2 hd2.1 (by norm_num)) (imul_px (-2320913/312500000) (2320913/312500000) pt6.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2997773/31250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1968953069/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9805919351/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (10061380571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-570395831/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (234149363/2000000000) := imul_px (-570395831/10000000000) (234149363/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2451479253/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5982534289/10000000000) := imul_nn (2451479253/5000000000) (5982534289/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (9429604169/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2234149363/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2451479253/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5982534289/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (388359444043847423/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (403190709941522633/32000000000000000) := imul_nn (388359444043847423/32000000000000000) (403190709941522633/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 1 (1534341/262144) (1655931/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (6231/1024) (60795/262144) (by norm_num) hx3
  have hc3r : (9083815873/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (5130442201/5000000000) := cos_encl2 _ (6231/1024) (isub (9083815873/10000000000) (5130442201/5000000000) (imul_nn (1908104463/2000000000) (245104449/250000000) pt9.1 hd3.1 (by norm_num)) (imul_nx (-228353221/5000000000) (228353221/5000000000) pt9.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-848603811/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (44675229/1250000000) := sin_encl2 _ (6231/1024) (iadd (-848603811/2000000000) (44675229/1250000000) (imul_py (-984643913/5000000000) (-1916329397/10000000000) pt9.2 hd3.1 (by norm_num)) (imul_px (-2273731229/10000000000) (2273731229/10000000000) pt9.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (9083815873/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5130442201/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-848603811/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (44675229/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (37849217/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2250681369/5000000000) := imul_nn (37849217/125000000) (2250681369/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1861376381/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (31357829/2000000000) := imul_px (-1861376381/10000000000) (31357829/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (12457541529/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (15672109553/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (24332657/80000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3069661717/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp18 rp19 h1 h2
  have hx4r : (490055056655551653/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (25438501526566313/1600000000000000) := imul_nn (490055056655551653/32000000000000000) (25438501526566313/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (2880839/1048576) (3494585/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3113/1024) (306873/1048576) (by norm_num) hx4
  have hc4r : (-10245171647/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1153218961/1250000000) := cos_encl2 _ (3113/1024) (isub (-10245171647/10000000000) (-1153218961/1250000000) (imul_py (-9948478643/10000000000) (-2380611173/2500000000) pt12.1 hd4.1 (by norm_num)) (imul_px (-74173251/2500000000) (74173251/2500000000) pt12.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-970557141/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3925282157/10000000000) := sin_encl2 _ (3113/1024) (iadd (-970557141/5000000000) (3925282157/10000000000) (imul_nn (970376623/10000000000) (253447813/2500000000) pt12.2 hd4.1 (by norm_num)) (imul_nx (-582298181/2000000000) (582298181/2000000000) pt12.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-10245171647/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1153218961/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-970557141/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3925282157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1811108319/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1153218411/5000000000) := imul_px (-1811108319/5000000000) (-1153218411/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-343143907/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1387797377/10000000000) := imul_px (-343143907/5000000000) (1387797377/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8835324891/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (13365672731/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2355294311/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7527120811/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-3341418183/10000000000) (0) hM hS4 (by norm_num)
  have e2 := imul_nn (26018641841/10000000000) (43163333401/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (-1811108319/1250000000) (-1153218411/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (4094178553/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (38550459757/5000000000) := iadd (4094178553/5000000000) (38550459757/5000000000) (iadd (11338611829/5000000000) (43163333401/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19520545931/2000000000) (76643779567/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1881780203/10000000000) (0) hM hI4 (by norm_num)
  have f3 := icmul (-343143907/1250000000) (1387797377/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (92051540147/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (157914490593/10000000000) := isub (92051540147/10000000000) (157914490593/10000000000) (isub (19520545931/2000000000) (155169339337/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (11319427/125000000) hM hr4 (by norm_num)
  have u2 := imul_px (-7870863367/10000000000) (994768823/625000000) hT hi4 (by norm_num)
  have hY := iadd (-7870863367/10000000000) (525682979/312500000) u1 u2 (by norm_num)
  have v1 := imul_px (-10385574267/2500000000) (-6369729817/2500000000) hT hr4 (by norm_num)
  have v2 := imul_nx (-69389869/2000000000) (85785977/5000000000) hM hi4 (by norm_num)
  have hYI := isub (-20856934511/5000000000) (-25131969923/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-134945/1024) (-76270904541/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (707/128) (367/32) hT h2s (by norm_num)
  have g1 := imul_nx (4397850567/156250000) (29833985853/625000000) hw hr4 (by norm_num)
  have g2 := imul_px (-7870863367/10000000000) (994768823/625000000) hwi hi4 (by norm_num)
  have hZ := iadd (273591572921/10000000000) (7707188669/156250000) g1 g2 (by norm_num)
  have g3 := imul_px (-10385574267/2500000000) (-6369729817/5000000000) hwi hr4 (by norm_num)
  have g4 := imul_nx (-182887028359/10000000000) (706566689/78125000) hw hi4 (by norm_num)
  have hZI := isub (-6599141663/500000000) (6805902749/400000000) g3 g4 (by norm_num)
  have hPR2 : (5477253877/10000000000) ≤ PRe2 4 σ t ∧ PRe2 4 σ t ≤ (91312602757/10000000000) := PRe2_encl 4 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25466970687/2500000000) ≤ PIm2 4 σ t ∧ PIm2 4 σ t ≤ (4557904153/250000000) := PIm2_encl 4 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5477253877/10000000000)^2 ≤ PRe2 4 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (25466970687/2500000000)^2 ≤ PIm2 4 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 4 σ t (3/4) (1) (367/32) (1482911/4194304) (5477253877/10000000000) (25466970687/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (367/32) ≤ t) (h4 : t ≤ (1495/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (367/32) ≤ t ∧ t ≤ (1495/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2r : (127192507632579069/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (103625503493844683/12800000000000000) := imul_nn (127192507632579069/16000000000000000) (103625503493844683/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (873441/524288) (950303/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1781/1024) (38431/524288) (by norm_num) hx2
  have hc2r : (-2399294671/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47475859/500000000) := cos_encl2 _ (1781/1024) (isub (-2399294671/10000000000) (-47475859/500000000) (imul_py (-419164533/2500000000) (-1672153719/10000000000) pt20.1 hd2.1 (by norm_num)) (imul_px (-722636539/10000000000) (722636539/10000000000) pt20.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4854526273/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (4990670073/5000000000) := sin_encl2 _ (1781/1024) (iadd (4854526273/5000000000) (4990670073/5000000000) (imul_nn (9831953793/10000000000) (9858438899/10000000000) pt20.2 hd2.1 (by norm_num)) (imul_nx (-122901247/10000000000) (122901247/10000000000) pt20.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2399294671/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-47475859/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4854526273/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4990670073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-424139483/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-564586161/10000000000) := imul_px (-424139483/2500000000) (-564586161/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2886517921/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (7057874967/10000000000) := imul_nn (2886517921/5000000000) (7057874967/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2075860517/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9435413839/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2886517921/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (7057874967/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp10 rp11 h1 h2
  have hx3r : (201595354970427163/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (328485074312030701/25600000000000000) := imul_nn (201595354970427163/16000000000000000) (328485074312030701/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (34957/1048576) (278387/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (153/1024) (121715/1048576) (by norm_num) hx3
  have hc3r : (2412294143/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5030687339/5000000000) := cos_encl2 _ (153/1024) (isub (2412294143/2500000000) (5030687339/5000000000) (imul_nn (9821966553/10000000000) (9888584697/10000000000) pt21.1 hd3.1 (by norm_num)) (imul_px (-172789981/10000000000) (172789981/10000000000) pt21.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (165363531/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2636419489/10000000000) := sin_encl2 _ (153/1024) (iadd (165363531/5000000000) (2636419489/10000000000) (imul_nn (739279531/5000000000) (1488587489/10000000000) pt21.2 hd3.1 (by norm_num)) (imul_px (-143479/1250000) (143479/1250000) pt21.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2412294143/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5030687339/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (165363531/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2636419489/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2116504419/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2904469537/5000000000) := imul_nn (2116504419/5000000000) (2904469537/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (145087051/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (761068973/5000000000) := imul_nn (145087051/10000000000) (761068973/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (6268225453/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (15244352913/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5918122893/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8580012913/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp13 rp14 h1 h2
  have hx4r : (254385015265328793/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (20725100698755661/1280000000000000) := imul_nn (254385015265328793/16000000000000000) (20725100698755661/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (873645/262144) (950355/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (7125/2048) (38355/262144) (by norm_num) hx4
  have hc4r : (-4960254869/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8850784903/10000000000) := cos_encl2 _ (7125/2048) (isub (-4960254869/5000000000) (-8850784903/10000000000) (imul_py (-1887229639/2000000000) (-4667573223/5000000000) pt22.1 hd4.1 (by norm_num)) (imul_nx (-484361543/10000000000) (484361543/10000000000) pt22.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4691082687/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-947195831/5000000000) := sin_encl2 _ (7125/2048) (iadd (-4691082687/10000000000) (-947195831/5000000000) (imul_py (-1655227119/5000000000) (-3275020111/10000000000) pt22.2 hd4.1 (by norm_num)) (imul_nx (-1380628449/10000000000) (1380628449/10000000000) pt22.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4960254869/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8850784903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4691082687/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-947195831/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1240064013/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3129223639/10000000000) := imul_px (-1240064013/2500000000) (-3129223639/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2345541903/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-669768301/10000000000) := imul_px (-2345541903/10000000000) (-669768301/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3788097427/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6057564637/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (357258099/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1977561153/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp16 rp17 h1 h2
  have hx5r : (590663713862972289/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (48122193581806201/2560000000000000) := imul_nn (590663713862972289/32000000000000000) (48122193581806201/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 2 (6177877/1048576) (6534059/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6207/1024) (178091/1048576) (by norm_num) hx5
  have hc5r : (4620618331/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10128731283/10000000000) := cos_encl2 _ (6207/1024) (isub (4620618331/5000000000) (10128731283/10000000000) (imul_nn (4807316809/5000000000) (9755334327/10000000000) pt23.1 hd5.1 (by norm_num)) (imul_nx (-93349239/2500000000) (93349239/2500000000) pt23.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-771073053/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25497421/500000000) := sin_encl2 _ (6207/1024) (iadd (-771073053/2000000000) (-25497421/500000000) (imul_py (-1099255677/5000000000) (-2166802331/10000000000) pt23.2 hd5.1 (by norm_num)) (imul_px (-1656853911/10000000000) (1656853911/10000000000) pt23.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (4620618331/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (10128731283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-771073053/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-25497421/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1381886399/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1132427023/2500000000) := imul_nn (1381886399/5000000000) (1132427023/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1724172431/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-152510061/10000000000) := imul_px (-1724172431/10000000000) (-152510061/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2584991913/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8322418683/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1848408559/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (7757734551/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-8322418683/10000000000) (-2584991913/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (21198935661/10000000000) (353937169/39062500) hT hI5 (by norm_num)
  have e3 := icmul (1381886399/1000000000) (1132427023/500000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (3336922621/1250000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (110671463811/10000000000) := iadd (3336922621/1250000000) (110671463811/10000000000) (iadd (6438258489/5000000000) (88022923351/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14823313001/1250000000) (48601624731/2500000000) hT hS5 (by norm_num)
  have f2 := imul_py (-969716819/2500000000) (-462102139/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (-1724172431/2000000000) (-152510061/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (29952789113/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (41381245671/2000000000) := isub (29952789113/2500000000) (41381245671/2000000000) (isub (119048606147/10000000000) (991426831/50000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1132427023/5000000000) (-690943199/10000000000) hM hr5 (by norm_num)
  have u2 := imul_px (-20137795191/10000000000) (-874549881/5000000000) hT hi5 (by norm_num)
  have hY := iadd (-22402649237/10000000000) (-2440042961/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (31697019277/10000000000) (52905574981/10000000000) hT hr5 (by norm_num)
  have v2 := imul_nx (7625503/2000000000) (107760777/1250000000) hM hi5 (by norm_num)
  have hYI := isub (30834933061/10000000000) (26433723733/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1367901000977/10000000000) (-134817/1024) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1495/256) hT h2s (by norm_num)
  have g1 := imul_py (-619619223319/10000000000) (-363870661433/10000000000) hw hr5 (by norm_num)
  have g2 := imul_px (-2517224399/2500000000) (0) hwi hi5 (by norm_num)
  have hZ := iadd (-125937624183/2000000000) (-363870661433/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (26452787491/10000000000) hwi hr5 (by norm_num)
  have g4 := imul_nx (10039525827/5000000000) (235849719423/10000000000) hw hi5 (by norm_num)
  have hZI := isub (-235849719423/10000000000) (6373735837/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1088787527/625000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (115808277407/10000000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (89446604061/10000000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (47898747689/2500000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1088787527/625000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (89446604061/10000000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (1/2) (3/4) (1495/128) (3751501/8388608) (1088787527/625000000) (89446604061/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1495/128) ≤ t) (h4 : t ≤ (761/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1495/128) ≤ t ∧ t ≤ (761/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2r : (103625503493572593/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (263742502203397337/32000000000000000) := imul_nn (103625503493572593/12800000000000000) (263742502203397337/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1900603/1048576) (2054085/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1931/1024) (76741/1048576) (by norm_num) hx2
  have hc2r : (-3793511313/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-239349281/1000000000) := cos_encl2 _ (1931/1024) (isub (-3793511313/10000000000) (-239349281/1000000000) (imul_py (-1548824977/5000000000) (-3089354169/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-695861359/10000000000) (695861359/10000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1851192703/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (304213621/312500000) := sin_encl2 _ (1931/1024) (iadd (1851192703/2000000000) (304213621/312500000) (imul_nn (9482667879/10000000000) (2377032877/2500000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-56676091/2500000000) (56676091/2500000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3793511313/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-239349281/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1851192703/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (304213621/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2682418207/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5559293/39062500) := imul_px (-2682418207/10000000000) (-5559293/39062500) hp2 hc2 (by norm_num)
  have hi2 : (2751813777/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3441785041/5000000000) := imul_nn (2751813777/5000000000) (3441785041/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7317581793/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (33503207/39062500) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2751813777/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3441785041/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp10 rp11 h1 h2
  have hx3r : (164242537155743111/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (836043951677108239/64000000000000000) := imul_nn (164242537155743111/12800000000000000) (836043951677108239/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (277767/1048576) (520953/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (195/512) (121593/1048576) (by norm_num) hx3
  have hc3r : (4394997033/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4857250221/5000000000) := cos_encl2 _ (195/512) (isub (4394997033/5000000000) (4857250221/5000000000) (imul_nn (4610519589/5000000000) (928345533/1000000000) pt25.1 hd3.1 (by norm_num)) (imul_px (-53880639/1250000000) (53880639/1250000000) pt25.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (20435011/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4793694641/10000000000) := sin_encl2 _ (195/512) (iadd (20435011/78125000) (4793694641/10000000000) (imul_nn (3692192013/10000000000) (929296009/2500000000) pt25.2 hd3.1 (by norm_num)) (imul_px (-215302121/2000000000) (215302121/2000000000) pt25.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4394997033/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4857250221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (20435011/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4793694641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1928046517/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2804335541/5000000000) := imul_nn (1928046517/5000000000) (2804335541/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (286869103/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2767641699/10000000000) := imul_nn (286869103/2500000000) (2767641699/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (11173674827/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7092746037/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3325551983/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9651211781/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp13 rp14 h1 h2
  have hx4r : (207251006987284221/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (52748500440645679/3200000000000000) := imul_nn (207251006987284221/12800000000000000) (52748500440645679/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1900603/524288) (2054085/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1931/512) (76741/524288) (by norm_num) hx4
  have hc4r : (-8943126917/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7132133357/10000000000) := cos_encl2 _ (1931/512) (isub (-8943126917/10000000000) (-7132133357/10000000000) (imul_py (-4040456477/5000000000) (-199858683/250000000) pt26.1 hd4.1 (by norm_num)) (imul_nx (-862213963/10000000000) (862213963/10000000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1414678147/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4644652591/10000000000) := sin_encl2 _ (1931/512) (iadd (-1414678147/2000000000) (-4644652591/10000000000) (imul_py (-47124581/80000000) (-5827470701/10000000000) pt26.2 hd4.1 (by norm_num)) (imul_nx (-118281811/1000000000) (118281811/1000000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-8943126917/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-7132133357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1414678147/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4644652591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-178862581/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-315198603/1250000000) := imul_px (-178862581/400000000) (-315198603/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-3536696211/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1642131951/10000000000) := imul_px (-3536696211/10000000000) (-1642131951/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3351055151/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (46655613/40000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (622881551/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (800907983/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp16 rp17 h1 h2
  have hx5r : (481221935817516933/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (122478225136302739/6400000000000000) := imul_nn (481221935817516933/25600000000000000) (122478225136302739/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 2 (6533575/1048576) (6890041/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (13109/2048) (178233/1048576) (by norm_num) hx5
  have hc5r : (2396942781/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5065205309/5000000000) := cos_encl2 _ (13109/2048) (isub (2396942781/2500000000) (5065205309/5000000000) (imul_nn (2446840187/2500000000) (4965410497/5000000000) pt27.1 hd5.1 (by norm_num)) (imul_px (-24948703/1250000000) (24948703/1250000000) pt27.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-66343193/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8944451/31250000) := sin_encl2 _ (13109/2048) (iadd (-66343193/1250000000) (8944451/31250000) (imul_nn (578629007/5000000000) (587110381/5000000000) pt27.2 hd5.1 (by norm_num)) (imul_px (-844001779/5000000000) (844001779/5000000000) pt27.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2396942781/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5065205309/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-66343193/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (8944451/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (573482143/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2265229557/5000000000) := imul_nn (573482143/2000000000) (2265229557/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-59339179/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (640013063/5000000000) := imul_px (-59339179/2500000000) (640013063/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (9569521017/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4048590591/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2877051039/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2322276489/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp29 rp30 h1 h2
  have hx6r : (535736081298909179/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (272705791216645429/12800000000000000) := imul_nn (535736081298909179/25600000000000000) (272705791216645429/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2178537/1048576) (2574871/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2321/1024) (198167/1048576) (by norm_num) hx6
  have hc6r : (-7860581907/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37851731/78125000) := cos_encl2 _ (2321/1024) (isub (-7860581907/10000000000) (-37851731/78125000) (imul_py (-3205018481/5000000000) (-6295566513/10000000000) pt28.1 hd6.1 (by norm_num)) (imul_px (-290108989/2000000000) (290108989/2000000000) pt28.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (3163449387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8886790151/10000000000) := sin_encl2 _ (2321/1024) (iadd (3163449387/5000000000) (8886790151/10000000000) (imul_nn (235572219/312500000) (7675377917/10000000000) pt28.2 hd6.1 (by norm_num)) (imul_nx (-605706117/5000000000) (605706117/5000000000) pt28.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-7860581907/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-37851731/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (3163449387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8886790151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-160453509/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1263810651/10000000000) := imul_px (-160453509/500000000) (-1263810651/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (66014171/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3628018079/10000000000) := imul_nn (66014171/400000000) (3628018079/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6360450837/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14930551713/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2263702657/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2583424807/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp32 rp33 h1 h2
  have hx7r : (581827134567259321/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (370209405857942811/16000000000000000) := imul_nn (581827134567259321/25600000000000000) (370209405857942811/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 3 (4066445/1048576) (4497267/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (8363/2048) (215411/1048576) (by norm_num) hx7
  have hc7r : (-301751347/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1024271321/2500000000) := cos_encl2 _ (8363/2048) (isub (-301751347/400000000) (-1024271321/2500000000) (imul_py (-5882498191/10000000000) (-359898173/625000000) pt31.1 hd7.1 (by norm_num)) (imul_nx (-415321371/2500000000) (415321371/2500000000) pt31.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2323811409/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1676924769/2500000000) := sin_encl2 _ (8363/2048) (iadd (-2323811409/2500000000) (-1676924769/2500000000) (imul_py (-8086792631/10000000000) (-7916152081/10000000000) pt31.2 hd7.1 (by norm_num)) (imul_nx (-241690601/2000000000) (241690601/2000000000) pt31.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-301751347/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1024271321/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2323811409/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1676924769/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2851283299/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-952031237/10000000000) := imul_px (-2851283299/10000000000) (-952031237/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1756636973/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-194831771/1250000000) := imul_px (-1756636973/5000000000) (-194831771/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1754583769/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3494630119/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (126766421/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (11358469867/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-3494630119/5000000000) (-219322971/2500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (5922368731/5000000000) (135059305763/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-19958983093/10000000000) (-6664218659/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-15103505869/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (6375889761/500000000) := iadd (-15103505869/10000000000) (6375889761/500000000) (iadd (606934653/1250000000) (134182013879/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10246495057/2500000000) (33242669007/2000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2839617467/5000000000) (-126766421/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (-12296458811/5000000000) (-1363822397/1250000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (26075046123/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (196485497591/10000000000) := isub (26075046123/5000000000) (196485497591/10000000000) (isub (4123951307/1000000000) (171892579969/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (238007809/10000000000) (28512833/200000000) hM hr7 (by norm_num)
  have u2 := imul_px (-8355004603/2000000000) (-9102296801/5000000000) hT hi7 (by norm_num)
  have hY := iadd (-20768507603/5000000000) (-1048684497/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-16951770239/5000000000) (-5559713669/5000000000) hT hr7 (by norm_num)
  have v2 := imul_nx (194831771/5000000000) (1756636973/10000000000) hM hi7 (by norm_num)
  have hYI := isub (-35660177451/10000000000) (-35965909/31250000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1417619628907/10000000000) (-85337562561/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (761/128) hT h2s (by norm_num)
  have g1 := imul_nx (32497610099/2500000000) (50525439653/1250000000) hw hr7 (by norm_num)
  have g2 := imul_px (-5221877877/2500000000) (0) hwi hi7 (by norm_num)
  have hZ := iadd (13637866111/1250000000) (50525439653/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-16951770239/10000000000) (0) hwi hr7 (by norm_num)
  have g4 := imul_nx (53204699029/2500000000) (249024305379/5000000000) hw hi7 (by norm_num)
  have hZI := isub (-515000380997/10000000000) (-53204699029/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-2707592751/5000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (153098249457/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (51773680769/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (211782029221/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_zero
  have hdI : (51773680769/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (3/4) (761/64) (3170597/8388608) (0) (51773680769/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (367/32) ≤ t) (h4 : t ≤ (761/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (367/32) ≤ t ∧ t ≤ (761/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (127192507632579069/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (263742502203397337/32000000000000000) := imul_nn (127192507632579069/16000000000000000) (263742502203397337/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1747169/1048576) (2053919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (29/16) (153375/1048576) (by norm_num) hx2
  have hc2r : (-1906875461/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-947786487/10000000000) := cos_encl2 _ (29/16) (isub (-1906875461/5000000000) (-947786487/10000000000) (imul_py (-74799101/312500000) (-2367966177/10000000000) pt34.1 hd2.1 (by norm_num)) (imul_px (-142017969/1000000000) (142017969/1000000000) pt34.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (289229503/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (251485579/250000000) := sin_encl2 _ (29/16) (iadd (289229503/312500000) (251485579/250000000) (imul_nn (4802725639/5000000000) (4854657989/5000000000) pt34.2 hd2.1 (by norm_num)) (imul_nx (-175053591/5000000000) (175053591/5000000000) pt34.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1906875461/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-947786487/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (289229503/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (251485579/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-566917619/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-47389313/1000000000) := imul_px (-566917619/2500000000) (-47389313/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (144614717/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2990685203/5000000000) := imul_nn (144614717/312500000) (2990685203/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1933082381/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (952610687/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (144614717/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2990685203/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (201595354970427163/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (836043951677108239/64000000000000000) := imul_nn (201595354970427163/16000000000000000) (836043951677108239/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (34957/1048576) (521075/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (543/2048) (243059/1048576) (by norm_num) hx3
  have hc3r : (4391945547/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10257976079/10000000000) := cos_encl2 _ (543/2048) (isub (4391945547/5000000000) (10257976079/10000000000) (imul_nn (9391300333/10000000000) (241264171/250000000) pt35.1 hd3.1 (by norm_num)) (imul_px (-607409239/10000000000) (607409239/10000000000) pt35.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (313020697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1214351269/2500000000) := sin_encl2 _ (543/2048) (iadd (313020697/10000000000) (1214351269/2500000000) (imul_nn (2550013653/10000000000) (65510303/250000000) pt35.2 hd3.1 (by norm_num)) (imul_px (-559248239/2500000000) (559248239/2500000000) pt35.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4391945547/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (10257976079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (313020697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1214351269/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (731990619/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4500086881/10000000000) := imul_nn (731990619/2500000000) (4500086881/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (26085047/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (66590697/312500000) := imul_nn (26085047/2500000000) (66590697/312500000) hp3 hs3 (by norm_num)
  have hS3 : (2665073/2500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (14026193751/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1183002783/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (811227271/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp18 rp19 h1 h2
  have hx4r : (254385015265328793/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (52748500440645679/3200000000000000) := imul_nn (254385015265328793/16000000000000000) (52748500440645679/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3494339/1048576) (4107837/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (29/8) (306749/1048576) (by norm_num) hx4
  have hc4r : (-510693971/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1778895673/2500000000) := cos_encl2 _ (29/8) (isub (-510693971/500000000) (-1778895673/2500000000) (imul_py (-8854163353/10000000000) (-8475298759/10000000000) pt36.1 hd4.1 (by norm_num)) (imul_nx (-1359716067/10000000000) (1359716067/10000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-7238172813/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1858918201/10000000000) := sin_encl2 _ (29/8) (iadd (-7238172813/10000000000) (-1858918201/10000000000) (imul_py (-4647987881/10000000000) (-4449103133/10000000000) pt36.2 hd4.1 (by norm_num)) (imul_nx (-647546233/2500000000) (647546233/2500000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-510693971/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1778895673/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-7238172813/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1858918201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-3611153161/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-222361853/1250000000) := imul_px (-3611153161/10000000000) (-222361853/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-102363263/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-29045583/625000000) := imul_px (-102363263/400000000) (-29045583/625000000) hp4 hs4 (by norm_num)
  have hS4 : (7049138839/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (12247298927/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2172929557/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3823771691/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-765456183/2500000000) (0) hM hS4 (by norm_num)
  have e2 := imul_nn (389387279/156250000) (90934070527/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (-3611153161/2500000000) (-222361853/312500000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (23169839/31250000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (83818491231/10000000000) := iadd (23169839/31250000) (83818491231/10000000000) (iadd (5464740281/2500000000) (90934070527/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (80844811059/10000000000) (36407009701/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-955942923/5000000000) (0) hM hI4 (by norm_num)
  have f3 := icmul (-102363263/100000000) (-29045583/156250000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (82703728371/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (3155525019/200000000) := isub (82703728371/10000000000) (3155525019/200000000) (isub (80844811059/10000000000) (2950798493/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (902788291/10000000000) hM hr4 (by norm_num)
  have u2 := imul_px (-30429079353/10000000000) (-33311653/62500000) hT hi4 (by norm_num)
  have hY := iadd (-30429079353/10000000000) (-4427076189/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5367358507/1250000000) (-5100425003/2500000000) hT hr4 (by norm_num)
  have v2 := imul_nx (0) (319885197/5000000000) hM hi4 (by norm_num)
  have hYI := isub (-871572769/200000000) (-5100425003/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1416369628907/10000000000) (-134689/1024) hm hsq (by norm_num)
  have hwi := imul_nn (367/64) (761/64) hT h2s (by norm_num)
  have g1 := imul_nx (233981997021/10000000000) (255736383129/5000000000) hw hr4 (by norm_num)
  have g2 := imul_px (-30429079353/10000000000) (-33311653/125000000) hwi hi4 (by norm_num)
  have hZ := iadd (50888229417/2500000000) (254403917009/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5367358507/1250000000) (-5100425003/5000000000) hwi hr4 (by norm_num)
  have g4 := imul_nx (3056344163/500000000) (362460542073/10000000000) hw hi4 (by norm_num)
  have hZI := isub (-405399410129/10000000000) (-35663866633/5000000000) g3 g4 (by norm_num)
  have hPR2 : (6934286179/5000000000) ≤ PRe2 4 σ t ∧ PRe2 4 σ t ≤ (109633194117/10000000000) := PRe2_encl 4 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (21114689333/2500000000) ≤ PIm2 4 σ t ∧ PIm2 4 σ t ≤ (44519893933/2500000000) := PIm2_encl 4 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6934286179/5000000000)^2 ≤ PRe2 4 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (21114689333/2500000000)^2 ≤ PIm2 4 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 4 σ t (3/4) (1) (761/64) (1482911/4194304) (6934286179/5000000000) (21114689333/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (761/64) ≤ t) (h4 : t ≤ (1549/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (761/64) ≤ t ∧ t ≤ (1549/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp38 rp39 h1 h2
  have hx2r : (263742502202704827/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (536842491344365933/64000000000000000) := imul_nn (263742502202704827/32000000000000000) (536842491344365933/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4011/2048) (4311/2048) hx2r (by norm_num)
  have hd2 := dtrig _ (4161/2048) (75/1024) (by norm_num) hx2
  have hc2r : (-2551950691/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3780007379/10000000000) := cos_encl2 _ (4161/2048) (isub (-2551950691/5000000000) (-3780007379/10000000000) (imul_py (-2223959753/5000000000) (-887197851/2000000000) pt37.1 hd2.1 (by norm_num)) (imul_px (-163995469/2500000000) (163995469/2500000000) pt37.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4303270541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (9282114567/10000000000) := sin_encl2 _ (4161/2048) (iadd (4303270541/5000000000) (9282114567/10000000000) (imul_nn (8932316437/10000000000) (2239084803/2500000000) pt37.2 hd2.1 (by norm_num)) (imul_nx (-65155071/2000000000) (65155071/2000000000) pt37.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2551950691/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3780007379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4303270541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9282114567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3609004129/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2451030943/10000000000) := imul_px (-3609004129/10000000000) (-2451030943/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1116130017/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3281723851/5000000000) := imul_nn (1116130017/2000000000) (3281723851/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (6390995871/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7548969057/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1116130017/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3281723851/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3r : (418021975837861229/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1701750435148279451/128000000000000000) := imul_nn (418021975837861229/32000000000000000) (1701750435148279451/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (130237/262144) (191043/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1255/2048) (30403/262144) (by norm_num) hx3
  have hc3r : (7458376769/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1105937783/1250000000) := cos_encl2 _ (1255/2048) (isub (7458376769/10000000000) (1105937783/1250000000) (imul_nn (8125430811/10000000000) (4090224111/5000000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-333527021/5000000000) (333527021/5000000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2382054433/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6700298737/10000000000) := sin_encl2 _ (1255/2048) (iadd (2382054433/5000000000) (6700298737/10000000000) (imul_nn (2856431431/5000000000) (5751544741/10000000000) pt40.2 hd3.1 (by norm_num)) (imul_px (-237188499/2500000000) (237188499/2500000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (7458376769/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1105937783/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2382054433/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6700298737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1876780081/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1021621861/2000000000) := imul_nn (1876780081/5000000000) (1021621861/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2397622137/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3868420409/10000000000) := imul_nn (2397622137/10000000000) (3868420409/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (10144556033/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6328539181/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3989136111/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10431868111/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp44 rp45 h1 h2
  have hx4r : (527485004405763519/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (107368498268804411/6400000000000000) := imul_nn (527485004405763519/32000000000000000) (107368498268804411/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (513479/131072) (551865/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (8323/2048) (19193/131072) (by norm_num) hx4
  have hc4r : (-720641963/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4807455537/10000000000) := cos_encl2 _ (8323/2048) (isub (-720641963/1000000000) (-4807455537/10000000000) (imul_py (-1509827839/2500000000) (-5974563811/10000000000) pt43.1 hd4.1 (by norm_num)) (imul_nx (-583554137/5000000000) (583554137/5000000000) pt43.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1106838403/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7000572393/10000000000) := sin_encl2 _ (8323/2048) (iadd (-1106838403/1250000000) (-7000572393/10000000000) (imul_py (-498147813/625000000) (-7884914609/10000000000) pt43.2 hd4.1 (by norm_num)) (imul_nx (-110542777/1250000000) (110542777/1250000000) pt43.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-720641963/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4807455537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1106838403/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-7000572393/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-144128427/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2021285377/10000000000) := imul_px (-144128427/400000000) (-2021285377/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1106838667/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-588675423/2000000000) := imul_px (-1106838667/2500000000) (-588675423/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (3270672679/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2127158597/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1775458777/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1872122749/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp47 rp48 h1 h2
  have hx5r : (1224782251361640087/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (249301932636179951/12800000000000000) := imul_nn (1224782251361640087/64000000000000000) (249301932636179951/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (150819/524288) (328925/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (937/2048) (89053/524288) (by norm_num) hx5
  have hc5r : (4045900471/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860900203/5000000000) := cos_encl2 _ (937/2048) (isub (4045900471/5000000000) (4860900203/5000000000) (imul_nn (1768418391/2000000000) (8971509393/10000000000) pt46.1 hd5.1 (by norm_num)) (imul_px (-750291013/10000000000) (750291013/10000000000) pt46.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1414831981/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2970548959/5000000000) := sin_encl2 _ (937/2048) (iadd (1414831981/5000000000) (2970548959/5000000000) (imul_nn (4353520747/10000000000) (4417241133/10000000000) pt46.2 hd5.1 (by norm_num)) (imul_px (-304771357/2000000000) (304771357/2000000000) pt46.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (4045900471/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4860900203/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1414831981/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2970548959/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (369912313/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (4347723001/10000000000) := imul_nn (369912313/1250000000) (4347723001/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1034852487/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (332117599/1250000000) := imul_nn (1034852487/10000000000) (332117599/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (4750321931/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7491757993/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4585770041/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2536357947/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp50 rp51 h1 h2
  have hx6r : (1363528956081839081/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (555087083567127161/25600000000000000) := imul_nn (1363528956081839081/64000000000000000) (555087083567127161/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (643701/262144) (742795/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (677/256) (49547/262144) (by norm_num) hx6
  have hc6r : (-9691144857/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3865802217/5000000000) := cos_encl2 _ (677/256) (isub (-9691144857/10000000000) (-3865802217/5000000000) (imul_py (-878987609/1000000000) (-8632873201/10000000000) pt49.1 hd6.1 (by norm_num)) (imul_px (-901268767/10000000000) (901268767/10000000000) pt49.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (3021926747/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3214896257/5000000000) := sin_encl2 _ (677/256) (iadd (3021926747/10000000000) (3214896257/5000000000) (imul_nn (4683273147/10000000000) (2384223057/5000000000) pt49.2 hd6.1 (by norm_num)) (imul_nx (-2076683/12500000) (2076683/12500000) pt49.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-9691144857/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3865802217/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (3021926747/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (3214896257/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-197819731/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2523044383/10000000000) := imul_px (-197819731/500000000) (-2523044383/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (986141411/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (328119083/1250000000) := imul_nn (986141411/10000000000) (328119083/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2772124621/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12460471603/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1392977863/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3192596113/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-3115117901/5000000000) (-415818693/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (8281688701/1250000000) (30908321119/2000000000) hT hI6 (by norm_num)
  have e3 := icmul (-593459193/250000000) (-7569133149/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (18142453043/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (17165530729/1250000000) := iadd (18142453043/5000000000) (17165530729/1250000000) (iadd (30011636903/5000000000) (15246251213/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (65924588643/10000000000) (37697793971/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-3192596113/5000000000) (-1044733397/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (2958424233/5000000000) (984357249/625000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (52264339453/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (37814879911/2500000000) := isub (52264339453/10000000000) (37814879911/2500000000) (isub (68014055437/10000000000) (15717636811/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (946141643/10000000000) (197819731/1000000000) hM hr6 (by norm_num)
  have u2 := imul_nn (2345167543/2000000000) (31766028723/10000000000) hT hi6 (by norm_num)
  have hY := iadd (6335989679/5000000000) (33744226033/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-47878556769/10000000000) (-3750071827/1250000000) hT hr6 (by norm_num)
  have v2 := imul_py (-328119083/2500000000) (-369803029/10000000000) hM hi6 (by norm_num)
  have hYI := isub (-2375437687/500000000) (-7172024571/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-293520629883/2000000000) (-707872314453/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1549/512) hT h2s (by norm_num)
  have g1 := imul_nx (89299663343/2500000000) (116128344093/2000000000) hw hr6 (by norm_num)
  have g2 := imul_nn (0) (7941507181/10000000000) hwi hi6 (by norm_num)
  have hZ := iadd (89299663343/2500000000) (294291613823/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-11969639193/10000000000) (0) hwi hr6 (by norm_num)
  have g4 := imul_py (-96309719919/2500000000) (-34903110149/2500000000) hw hi6 (by norm_num)
  have hZI := isub (127642801403/10000000000) (96309719919/2500000000) g3 g4 (by norm_num)
  have hPR2 : (6093471369/2500000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (34790755801/2500000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (68381205281/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (18036443651/1000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6093471369/2500000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (68381205281/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (1/2) (5/8) (1549/128) (856159/2097152) (6093471369/2500000000) (68381205281/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (761/64) ≤ t) (h4 : t ≤ (1549/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (761/64) ≤ t ∧ t ≤ (1549/128) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp52 rp53 h1 h2
  have hx2r : (263742502202704827/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (536842491344365933/64000000000000000) := imul_nn (263742502202704827/32000000000000000) (536842491344365933/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4011/2048) (4311/2048) hx2r (by norm_num)
  have hd2 := dtrig _ (4161/2048) (75/1024) (by norm_num) hx2
  have hc2r : (-2551950691/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3780007379/10000000000) := cos_encl2 _ (4161/2048) (isub (-2551950691/5000000000) (-3780007379/10000000000) (imul_py (-2223959753/5000000000) (-887197851/2000000000) pt37.1 hd2.1 (by norm_num)) (imul_px (-163995469/2500000000) (163995469/2500000000) pt37.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4303270541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (9282114567/10000000000) := sin_encl2 _ (4161/2048) (iadd (4303270541/5000000000) (9282114567/10000000000) (imul_nn (8932316437/10000000000) (2239084803/2500000000) pt37.2 hd2.1 (by norm_num)) (imul_nx (-65155071/2000000000) (65155071/2000000000) pt37.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2551950691/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3780007379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4303270541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9282114567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3309471309/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-35118833/156250000) := imul_px (-3309471309/10000000000) (-35118833/156250000) hp2 hc2 (by norm_num)
  have hi2 : (1023495751/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3009353977/5000000000) := imul_nn (1023495751/2000000000) (3009353977/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (6690528691/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (121131167/156250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1023495751/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3009353977/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp54 rp55 h1 h2
  have hx3r : (418021975837861229/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1701750435148279451/128000000000000000) := imul_nn (418021975837861229/32000000000000000) (1701750435148279451/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (130237/262144) (191043/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1255/2048) (30403/262144) (by norm_num) hx3
  have hc3r : (7458376769/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1105937783/1250000000) := cos_encl2 _ (1255/2048) (isub (7458376769/10000000000) (1105937783/1250000000) (imul_nn (8125430811/10000000000) (4090224111/5000000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-333527021/5000000000) (333527021/5000000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2382054433/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6700298737/10000000000) := sin_encl2 _ (1255/2048) (iadd (2382054433/5000000000) (6700298737/10000000000) (imul_nn (2856431431/5000000000) (5751544741/10000000000) pt40.2 hd3.1 (by norm_num)) (imul_px (-237188499/2500000000) (237188499/2500000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (7458376769/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1105937783/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2382054433/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6700298737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1635962123/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4452664801/10000000000) := imul_nn (1635962123/5000000000) (4452664801/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2089972629/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (210752873/625000000) := imul_nn (2089972629/10000000000) (210752873/625000000) hp3 hs3 (by norm_num)
  have hS3 : (9962452937/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (12205059489/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (900931423/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4695376961/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp56 rp57 h1 h2
  have hx4r : (527485004405763519/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (107368498268804411/6400000000000000) := imul_nn (527485004405763519/32000000000000000) (107368498268804411/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (513479/131072) (551865/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (8323/2048) (19193/131072) (by norm_num) hx4
  have hc4r : (-720641963/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4807455537/10000000000) := cos_encl2 _ (8323/2048) (isub (-720641963/1000000000) (-4807455537/10000000000) (imul_py (-1509827839/2500000000) (-5974563811/10000000000) pt43.1 hd4.1 (by norm_num)) (imul_nx (-583554137/5000000000) (583554137/5000000000) pt43.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1106838403/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7000572393/10000000000) := sin_encl2 _ (8323/2048) (iadd (-1106838403/1250000000) (-7000572393/10000000000) (imul_py (-498147813/625000000) (-7884914609/10000000000) pt43.2 hd4.1 (by norm_num)) (imul_nx (-110542777/1250000000) (110542777/1250000000) pt43.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-720641963/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4807455537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1106838403/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-7000572393/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-378740917/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1699691459/10000000000) := imul_px (-378740917/1250000000) (-1699691459/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-930736789/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-123753751/500000000) := imul_px (-930736789/2500000000) (-123753751/500000000) hp4 hs4 (by norm_num)
  have hS4 : (6932525601/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1050536803/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (871126057/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3457839451/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-984878253/2500000000) (-8665657/50000000) hM hS4 (by norm_num)
  have e2 := imul_nn (20716466543/5000000000) (83690520463/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (-378740917/312500000) (-1699691459/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (2537371073/1000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (75158623227/10000000000) := iadd (2537371073/1000000000) (75158623227/10000000000) (iadd (18746710037/5000000000) (81957389063/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5152003889/625000000) (127131367801/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-2593379589/10000000000) (-871126057/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (-930736789/625000000) (-123753751/125000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (93203488361/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (72308268007/5000000000) := isub (93203488361/10000000000) (72308268007/5000000000) (isub (83303188281/10000000000) (12972474739/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (26557679/625000000) (1136222751/10000000000) hM hr4 (by norm_num)
  have u2 := imul_px (-45053477693/10000000000) (-29430188909/10000000000) hT hi4 (by norm_num)
  have hY := iadd (-44628554829/10000000000) (-14146983079/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9166713757/2500000000) (-10105196877/5000000000) hT hr4 (by norm_num)
  have v2 := imul_nx (123753751/2000000000) (43628287/312500000) hM hi4 (by norm_num)
  have hYI := isub (-9515740053/2500000000) (-20829162509/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-293458129883/2000000000) (-707716064453/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (761/256) (1549/256) hT h2s (by norm_num)
  have g1 := imul_nx (240579790029/10000000000) (111144601213/2500000000) hw hr4 (by norm_num)
  have g2 := imul_px (-22526738847/10000000000) (-7357547227/10000000000) hwi hi4 (by norm_num)
  have hZ := iadd (109026525591/5000000000) (3497766861/80000000) g1 g2 (by norm_num)
  have g3 := imul_px (-9166713757/5000000000) (-2526299219/5000000000) hwi hr4 (by norm_num)
  have g4 := imul_nx (87582517619/2500000000) (546264555027/10000000000) hw hi4 (by norm_num)
  have hZI := isub (-564597982541/10000000000) (-177691334457/5000000000) g3 g4 (by norm_num)
  have hPR2 : (11015866427/2500000000) ≤ PRe2 4 σ t ∧ PRe2 4 σ t ≤ (10658166851/1000000000) := PRe2_encl 4 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (18371122329/2000000000) ≤ PIm2 4 σ t ∧ PIm2 4 σ t ≤ (78122105259/5000000000) := PIm2_encl 4 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11015866427/2500000000)^2 ≤ PRe2 4 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (18371122329/2000000000)^2 ≤ PIm2 4 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 4 σ t (5/8) (3/4) (1549/128) (7053953/16777216) (11015866427/2500000000) (18371122329/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1549/128) ≤ t) (h4 : t ≤ (3125/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1549/128) ≤ t ∧ t ≤ (3125/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp38 rp39 h1 h2
  have hx2r : (536842491342956343/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/40960000000000) := imul_nn (536842491342956343/64000000000000000) (346573590280417/40960000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2207229/1048576) (2284035/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2193/1024) (38403/1048576) (by norm_num) hx2
  have hc2r : (-713909527/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5091296207/10000000000) := cos_encl2 _ (2193/1024) (isub (-713909527/1250000000) (-5091296207/10000000000) (imul_py (-216123921/400000000) (-2699737199/5000000000) pt58.1 hd2.1 (by norm_num)) (imul_px (-308178191/10000000000) (308178191/10000000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (8211135541/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (8612544531/10000000000) := sin_encl2 _ (2193/1024) (iadd (8211135541/10000000000) (8612544531/10000000000) (imul_nn (8409018359/10000000000) (8414661713/10000000000) pt58.2 hd2.1 (by norm_num)) (imul_nx (-98941409/5000000000) (98941409/5000000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-713909527/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-5091296207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (8211135541/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (8612544531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2019241547/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-412662043/1250000000) := imul_px (-2019241547/5000000000) (-412662043/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (42594091/80000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6089990077/10000000000) := imul_nn (42594091/80000000) (6089990077/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2980758453/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (837337957/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (42594091/80000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6089990077/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3r : (850875217572729361/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/81920000000000) := imul_nn (850875217572729361/64000000000000000) (1098612288668999/81920000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (763943/1048576) (885721/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1611/2048) (60889/1048576) (by norm_num) hx3
  have hc3r : (1659850397/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7473521651/10000000000) := cos_encl2 _ (1611/2048) (isub (1659850397/2500000000) (7473521651/10000000000) (imul_nn (881313517/1250000000) (7062415103/10000000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-102776637/2500000000) (102776637/2500000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3328835777/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1872453053/2500000000) := sin_encl2 _ (1611/2048) (iadd (3328835777/5000000000) (1872453053/2500000000) (imul_nn (353388691/500000000) (3539854973/5000000000) pt59.2 hd3.1 (by norm_num)) (imul_px (-205051133/5000000000) (205051133/5000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1659850397/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7473521651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3328835777/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1872453053/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1670698201/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1078710249/2500000000) := imul_nn (1670698201/5000000000) (1078710249/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1675295543/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4324246359/10000000000) := imul_nn (1675295543/5000000000) (4324246359/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2325728327/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2753386163/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8674852461/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2603559109/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp44 rp45 h1 h2
  have hx4r : (1073684982686632971/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (69314718056039/4096000000000) := imul_nn (1073684982686632971/64000000000000000) (69314718056039/4096000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (2207229/524288) (2284035/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2193/512) (38403/524288) (by norm_num) hx4
  have hc4r : (-301709571/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3484096321/10000000000) := cos_encl2 _ (2193/512) (isub (-301709571/625000000) (-3484096321/10000000000) (imul_py (-1040326587/2500000000) (-4150143109/10000000000) pt60.1 hd4.1 (by norm_num)) (imul_nx (-166511697/2500000000) (166511697/2500000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9397855407/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2190962039/2500000000) := sin_encl2 _ (2193/512) (iadd (-9397855407/10000000000) (-2190962039/2500000000) (imul_py (-284157763/312500000) (-9068655147/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_nx (-304806991/10000000000) (304806991/10000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-301709571/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3484096321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9397855407/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2190962039/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-301709643/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-292976311/2000000000) := imul_px (-301709643/1250000000) (-292976311/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-587366103/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3684742997/10000000000) := imul_px (-587366103/1250000000) (-3684742997/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1722309041/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9548663097/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3975923637/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6729493439/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp47 rp48 h1 h2
  have hx5r : (2493019326358975683/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (160943791243499/8192000000000) := imul_nn (2493019326358975683/128000000000000000) (160943791243499/8192000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (328687/524288) (417809/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (729/1024) (44561/524288) (by norm_num) hx5
  have hc5r : (218391681/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8126376517/10000000000) := cos_encl2 _ (729/1024) (isub (218391681/312500000) (8126376517/10000000000) (imul_nn (7543781939/10000000000) (757112837/1000000000) pt61.1 hd5.1 (by norm_num)) (imul_px (-555248147/10000000000) (555248147/10000000000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (5865749419/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (358816847/500000000) := sin_encl2 _ (729/1024) (iadd (5865749419/10000000000) (358816847/500000000) (imul_nn (6509245077/10000000000) (3266420641/5000000000) pt61.2 hd5.1 (by norm_num)) (imul_px (-321747829/5000000000) (321747829/5000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (218391681/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (8126376517/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (5865749419/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (358816847/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (511163281/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3634227471/10000000000) := imul_nn (511163281/2000000000) (3634227471/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (268149569/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3209356691/10000000000) := imul_nn (268149569/1250000000) (3209356691/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9445052569/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1647861321/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6121120189/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (993885013/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1647861321/2500000000) (-3541894713/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (74075118537/10000000000) (60661927063/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (511163281/400000000) (3634227471/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (40131377639/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (2124267137/156250000) := iadd (40131377639/5000000000) (2124267137/156250000) (iadd (67483673253/10000000000) (117781959413/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (114299893979/10000000000) (160923957129/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-993885013/2000000000) (-229542007/1000000000) hM hI5 (by norm_num)
  have f3 := icmul (268149569/250000000) (3209356691/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (50274265297/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (77583699717/5000000000) := isub (50274265297/5000000000) (77583699717/5000000000) (isub (116595314049/10000000000) (82946691097/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-227139217/1250000000) (-958431151/10000000000) hM hr5 (by norm_num)
  have u2 := imul_nn (6490057537/2500000000) (1958835871/500000000) hT hi5 (by norm_num)
  have hY := iadd (6035779103/2500000000) (38218286269/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (30929371963/10000000000) (44363128309/10000000000) hT hr5 (by norm_num)
  have v2 := imul_py (-802339173/5000000000) (-804448707/10000000000) hM hi5 (by norm_num)
  have hYI := isub (3173382067/1000000000) (9193561331/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-298648223877/2000000000) (-733176574707/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (3125/1024) hT h2s (by norm_num)
  have g1 := imul_py (-54267778969/1000000000) (-374772943479/10000000000) hw hr5 (by norm_num)
  have g2 := imul_nn (0) (1958835871/2000000000) hwi hi5 (by norm_num)
  have hZ := iadd (-54267778969/1000000000) (-91244691031/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (5545391039/5000000000) hwi hr5 (by norm_num)
  have g4 := imul_py (-239617168889/5000000000) (-314561572013/10000000000) hw hi5 (by norm_num)
  have hZI := isub (314561572013/10000000000) (30645319991/625000000) g3 g4 (by norm_num)
  have hPR2 : (26054491157/5000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (2944963979/250000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20701830033/2500000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (14747257443/1000000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (26054491157/5000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (20701830033/2500000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (1/2) (5/8) (3125/256) (3751501/8388608) (26054491157/5000000000) (20701830033/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3125/256) ≤ t) (h4 : t ≤ (197/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3125/256) ≤ t ∧ t ≤ (197/16) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp38 rp39 h1 h2
  have hx2r : (346573590279507/40960000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (68274997285242149/8000000000000000) := imul_nn (346573590279507/40960000000000) (68274997285242149/8000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2283885/1048576) (2360979/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (567/256) (38547/1048576) (by norm_num) hx2
  have hc2r : (-1574584837/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2853171381/5000000000) := cos_encl2 _ (567/256) (isub (-1574584837/2500000000) (-2853171381/5000000000) (imul_py (-300218481/500000000) (-600031249/1000000000) pt62.1 hd2.1 (by norm_num)) (imul_px (-4593277/156250000) (4593277/156250000) pt62.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (7770589229/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (8217449257/10000000000) := sin_encl2 _ (567/256) (iadd (7770589229/10000000000) (8217449257/10000000000) (imul_nn (3995658783/5000000000) (199918023/250000000) pt62.2 hd2.1 (by norm_num)) (imul_nx (-220728337/10000000000) (220728337/10000000000) pt62.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1574584837/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2853171381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (7770589229/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (8217449257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2226799757/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3700104597/10000000000) := imul_px (-2226799757/5000000000) (-3700104597/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (629825313/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (726326933/1250000000) := imul_nn (629825313/1250000000) (726326933/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (2773200243/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6299895403/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (629825313/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (726326933/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3r : (549306144333589/40960000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (216426620867792803/16000000000000000) := imul_nn (549306144333589/40960000000000) (216426620867792803/16000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (27669/32768) (31467/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (231/256) (1899/32768) (by norm_num) hx3
  have hc3r : (716564023/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6652526981/10000000000) := cos_encl2 _ (231/256) (isub (716564023/1250000000) (6652526981/10000000000) (imul_nn (3093657881/5000000000) (6197723403/10000000000) pt63.1 hd3.1 (by norm_num)) (imul_px (-227401789/5000000000) (227401789/5000000000) pt63.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1868865509/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4103496239/5000000000) := sin_encl2 _ (231/256) (iadd (1868865509/2500000000) (4103496239/5000000000) (imul_nn (3917318981/5000000000) (980977069/1250000000) pt63.2 hd3.1 (by norm_num)) (imul_px (-179587963/5000000000) (179587963/5000000000) pt63.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (716564023/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6652526981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1868865509/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4103496239/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2884988253/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (960209841/2500000000) := imul_nn (2884988253/10000000000) (960209841/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (30097269/80000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4738310699/10000000000) := imul_nn (30097269/80000000) (4738310699/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8431388739/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10140734767/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8800761129/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10548926163/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp44 rp45 h1 h2
  have hx4r : (693147180559479/40960000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (13654999457039683/800000000000000) := imul_nn (693147180559479/40960000000000) (13654999457039683/800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (4567615/1048576) (4721089/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9071/2048) (76737/1048576) (by norm_num) hx4
  have hc4r : (-43710871/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2084043493/10000000000) := cos_encl2 _ (9071/2048) (isub (-43710871/125000000) (-2084043493/10000000000) (imul_py (-2794197753/10000000000) (-139335771/500000000) pt64.1 hd4.1 (by norm_num)) (imul_nx (-702671927/10000000000) (702671927/10000000000) pt64.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9806175697/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2342873409/2500000000) := sin_encl2 _ (9071/2048) (iadd (-9806175697/10000000000) (-2342873409/2500000000) (imul_py (-480084521/500000000) (-9575978913/10000000000) pt64.2 hd4.1 (by norm_num)) (imul_nx (-204485277/10000000000) (204485277/10000000000) pt64.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-43710871/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2084043493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9806175697/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2342873409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1748435257/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-876232053/10000000000) := imul_px (-1748435257/10000000000) (-876232053/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2451544509/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3940226363/10000000000) := imul_px (-2451544509/5000000000) (-3940226363/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3341476741/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4632251357/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3897672111/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (33043499/50000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp47 rp48 h1 h2
  have hx5r : (1609437912433167/81920000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (31705926874969303/1600000000000000) := imul_nn (1609437912433167/81920000000000) (31705926874969303/1600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (835611/1048576) (1013733/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (903/1024) (89061/1048576) (by norm_num) hx5
  have hc5r : (2839399273/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7012971389/10000000000) := cos_encl2 _ (903/1024) (isub (2839399273/5000000000) (7012971389/10000000000) (imul_nn (6334419507/10000000000) (1589337607/2500000000) pt65.1 hd5.1 (by norm_num)) (imul_px (-655620961/10000000000) (655620961/10000000000) pt65.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (893908511/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4129518123/5000000000) := sin_encl2 _ (903/1024) (iadd (893908511/1250000000) (4129518123/5000000000) (imul_nn (1922807711/2500000000) (771907349/1000000000) pt65.2 hd5.1 (by norm_num)) (imul_px (-134990689/2500000000) (134990689/2500000000) pt65.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2839399273/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (7012971389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (893908511/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4129518123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1038412843/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3136297367/10000000000) := imul_nn (1038412843/5000000000) (3136297367/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2615330889/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (461694341/1250000000) := imul_nn (2615330889/10000000000) (461694341/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (273743099/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (12400800081/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6513003/10000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (160972727/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-6200400041/10000000000) (-821229297/2500000000) hM hS5 (by norm_num)
  have e2 := imul_nn (4969026947/625000000) (31711627219/2500000000) hT hI5 (by norm_num)
  have e3 := icmul (1038412843/1000000000) (3136297367/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (83688159541/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (139243078523/10000000000) := iadd (83688159541/10000000000) (139243078523/10000000000) (iadd (73304031111/10000000000) (15445198961/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (53465449023/5000000000) (76342425499/5000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-160972727/312500000) (-19539009/80000000) hM hI5 (by norm_num)
  have f3 := icmul (2615330889/2000000000) (461694341/250000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (90905500531/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (144759323817/10000000000) := isub (90905500531/10000000000) (144759323817/10000000000) (isub (109373274171/10000000000) (78917989131/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-392037171/2500000000) (-24337801/312500000) hM hr5 (by norm_num)
  have u2 := imul_nn (31925425891/10000000000) (45476892589/10000000000) hT hi5 (by norm_num)
  have hY := iadd (30357277207/10000000000) (44698082957/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (25351876049/10000000000) (9653915333/2500000000) hT hr5 (by norm_num)
  have v2 := imul_py (-461694341/2500000000) (-980749083/10000000000) hM hi5 (by norm_num)
  have hYI := isub (6583156283/2500000000) (5057804837/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-38889/256) (-186498889923/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (197/64) hT h2s (by norm_num)
  have g1 := imul_py (-119108855767/2500000000) (-154930274001/5000000000) hw hr5 (by norm_num)
  have g2 := imul_nn (0) (2842305787/2500000000) hwi hi5 (by norm_num)
  have hZ := iadd (-119108855767/2500000000) (-149245662427/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (9653915333/10000000000) hwi hr5 (by norm_num)
  have g4 := imul_py (-561088475849/10000000000) (-390205046063/10000000000) hw hi5 (by norm_num)
  have hZI := isub (390205046063/10000000000) (285371195591/5000000000) g3 g4 (by norm_num)
  have hPR2 : (53398527677/10000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (59544792253/5000000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (77177698617/10000000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (70552692219/5000000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (53398527677/10000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (77177698617/10000000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (1/2) (5/8) (197/16) (3751501/8388608) (53398527677/10000000000) (77177698617/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

end RB2_H_c1
end EM

#print axioms EM.RB2_H_c1.tile0
#print axioms EM.RB2_H_c1.tile1
#print axioms EM.RB2_H_c1.tile2
#print axioms EM.RB2_H_c1.tile3
#print axioms EM.RB2_H_c1.tile4
#print axioms EM.RB2_H_c1.tile5
#print axioms EM.RB2_H_c1.tile6
#print axioms EM.RB2_H_c1.tile7
#print axioms EM.RB2_H_c1.tile8
#print axioms EM.RB2_H_c1.tile9
