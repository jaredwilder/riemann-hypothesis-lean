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
namespace RB2_H_c10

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

theorem pt0 : ((-9945465861/10000000000) ≤ Real.cos (1555/512) ∧ Real.cos (1555/512) ≤ (-497273293/500000000)) ∧ ((130366599/1250000000) ≤ Real.sin (1555/512) ∧ Real.sin (1555/512) ≤ (1042932793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 21 32 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 20 32 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1186770987/2000000000) ≤ Real.cos (2259/1024) ∧ Real.cos (2259/1024) ≤ (-2966927467/5000000000)) ∧ ((4024592079/5000000000) ≤ Real.sin (2259/1024) ∧ Real.sin (2259/1024) ≤ (8049184159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 21 32 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 20 32 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4891229119/5000000000) ≤ Real.cos (1555/256) ∧ Real.cos (1555/256) ≤ (9782458239/10000000000)) ∧ ((-2074490497/10000000000) ≤ Real.sin (1555/256) ∧ Real.sin (1555/256) ≤ (-16206957/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 21 32 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 20 32 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9393422779/10000000000) ≤ Real.cos (5717/2048) ∧ Real.cos (5717/2048) ≤ (-4696711389/5000000000)) ∧ ((3429811729/10000000000) ≤ Real.sin (5717/2048) ∧ Real.sin (5717/2048) ≤ (342981173/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 21 32 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 20 32 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1265504839/2500000000) ≤ Real.cos (5369/1024) ∧ Real.cos (5369/1024) ≤ (5062019357/10000000000)) ∧ ((-1078018727/1250000000) ≤ Real.sin (5369/1024) ∧ Real.sin (5369/1024) ≤ (-1724829963/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 21 32 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 20 32 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((2562447589/5000000000) ≤ Real.cos (2115/2048) ∧ Real.cos (2115/2048) ≤ (5124895179/10000000000)) ∧ ((1073366851/1250000000) ≤ Real.sin (2115/2048) ∧ Real.sin (2115/2048) ≤ (8586934809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 21 32 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 20 32 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9512700087/10000000000) ≤ Real.cos (181/64) ∧ Real.cos (181/64) ≤ (-4756350043/5000000000)) ∧ ((1541795793/5000000000) ≤ Real.sin (181/64) ∧ Real.sin (181/64) ≤ (3083591587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 21 32 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 20 32 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-370317137/1250000000) ≤ Real.cos (9035/2048) ∧ Real.cos (9035/2048) ≤ (-592507419/2000000000)) ∧ ((-1910218563/2000000000) ≤ Real.sin (9035/2048) ∧ Real.sin (9035/2048) ≤ (-4775546407/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 21 32 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 20 32 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 22 32 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 21 32 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 22 32 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 21 32 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 22 32 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 21 32 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 22 32 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 21 32 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 22 32 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 21 32 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 22 32 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 21 32 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 22 32 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 21 32 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt38 : ((-9900612849/10000000000) ≤ Real.cos (6145/2048) ∧ Real.cos (6145/2048) ≤ (-618788303/625000000)) ∧ ((351591491/2500000000) ≤ Real.sin (6145/2048) ∧ Real.sin (6145/2048) ≤ (281273193/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp39 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt41 : ((-2728201097/5000000000) ≤ Real.cos (4399/2048) ∧ Real.cos (4399/2048) ≤ (-5456402193/10000000000)) ∧ ((8380195409/10000000000) ≤ Real.sin (4399/2048) ∧ Real.sin (4399/2048) ≤ (838019541/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp42 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt44 : ((4802213477/5000000000) ≤ Real.cos (6145/1024) ∧ Real.cos (6145/1024) ≤ (1920885391/2000000000)) ∧ ((-2784776989/10000000000) ≤ Real.sin (6145/1024) ∧ Real.sin (6145/1024) ≤ (-696194247/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt47 : ((-1813698207/2000000000) ≤ Real.cos (5543/2048) ∧ Real.cos (5543/2048) ≤ (-4534245517/5000000000)) ∧ ((842910917/2000000000) ≤ Real.sin (5543/2048) ∧ Real.sin (5543/2048) ≤ (2107277293/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp48 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 12 16 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 11 16 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((844722081/2000000000) ≤ Real.cos (659/128) ∧ Real.cos (659/128) ≤ (2111805203/5000000000)) ∧ ((-9064276869/10000000000) ≤ Real.sin (659/128) ∧ Real.sin (659/128) ≤ (-2266069217/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 12 16 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 11 16 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((5980844593/10000000000) ≤ Real.cos (119/128) ∧ Real.cos (119/128) ≤ (2990422297/5000000000)) ∧ ((4007165393/5000000000) ≤ Real.sin (119/128) ∧ Real.sin (119/128) ≤ (8014330787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 12 16 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 11 16 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-455862827/500000000) ≤ Real.cos (5567/2048) ∧ Real.cos (5567/2048) ≤ (-9117256539/10000000000)) ∧ ((4107996251/10000000000) ≤ Real.sin (5567/2048) ∧ Real.sin (5567/2048) ≤ (1026999063/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 12 16 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 11 16 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-1995396491/2000000000) ≤ Real.cos (6295/2048) ∧ Real.cos (6295/2048) ≤ (-4988491227/5000000000)) ∧ ((339050547/5000000000) ≤ Real.sin (6295/2048) ∧ Real.sin (6295/2048) ≤ (135620219/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-3193761513/5000000000) ≤ Real.cos (1159/512) ∧ Real.cos (1159/512) ≤ (-255500921/400000000)) ∧ ((1538824871/2000000000) ≤ Real.sin (1159/512) ∧ Real.sin (1159/512) ≤ (1923531089/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((9908035781/10000000000) ≤ Real.cos (6295/1024) ∧ Real.cos (6295/1024) ≤ (4954017891/5000000000)) ∧ ((-676540273/5000000000) ≤ Real.sin (6295/1024) ∧ Real.sin (6295/1024) ≤ (-270616109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-1930118037/2000000000) ≤ Real.cos (5891/2048) ∧ Real.cos (5891/2048) ≤ (-1206323773/1250000000)) ∧ ((2620326143/10000000000) ≤ Real.sin (5891/2048) ∧ Real.sin (5891/2048) ≤ (10235649/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((58510811/100000000) ≤ Real.cos (10931/2048) ∧ Real.cos (10931/2048) ≤ (5851081101/10000000000)) ∧ ((-4054776503/5000000000) ≤ Real.sin (10931/2048) ∧ Real.sin (10931/2048) ≤ (-1621910601/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((2109511221/5000000000) ≤ Real.cos (2325/2048) ∧ Real.cos (2325/2048) ≤ (4219022443/10000000000)) ∧ ((1133301659/1250000000) ≤ Real.sin (2325/2048) ∧ Real.sin (2325/2048) ≤ (9066413273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-78339623/80000000) ≤ Real.cos (47/16) ∧ Real.cos (47/16) ≤ (-4896226437/5000000000)) ∧ ((2026787287/10000000000) ≤ Real.sin (47/16) ∧ Real.sin (47/16) ≤ (253348411/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-229388781/1250000000) ≤ Real.cos (9273/2048) ∧ Real.cos (9273/2048) ≤ (-1835110247/10000000000)) ∧ ((-9830176519/10000000000) ≤ Real.sin (9273/2048) ∧ Real.sin (9273/2048) ≤ (-4915088259/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 22 32 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 21 32 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-9995120369/10000000000) ≤ Real.cos (3185/1024) ∧ Real.cos (3185/1024) ≤ (-624695023/625000000)) ∧ ((156180047/5000000000) ≤ Real.sin (3185/1024) ∧ Real.sin (3185/1024) ≤ (62472019/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-6823562311/10000000000) ≤ Real.cos (4755/2048) ∧ Real.cos (4755/2048) ≤ (-682356231/1000000000)) ∧ ((7310198177/10000000000) ≤ Real.sin (4755/2048) ∧ Real.sin (4755/2048) ≤ (3655099089/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-4918630949/5000000000) ≤ Real.cos (379/128) ∧ Real.cos (379/128) ≤ (-9837261897/10000000000)) ∧ ((449185259/2500000000) ≤ Real.sin (379/128) ∧ Real.sin (379/128) ≤ (1796741037/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((1647972811/2500000000) ≤ Real.cos (11125/2048) ∧ Real.cos (11125/2048) ≤ (1318378249/2000000000)) ∧ ((-7519771927/10000000000) ≤ Real.sin (11125/2048) ∧ Real.sin (11125/2048) ≤ (-3759885963/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((653765733/2000000000) ≤ Real.cos (2535/2048) ∧ Real.cos (2535/2048) ≤ (1634414333/5000000000)) ∧ ((945064861/1000000000) ≤ Real.sin (2535/2048) ∧ Real.sin (2535/2048) ≤ (9450648611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-1244454621/1250000000) ≤ Real.cos (6241/2048) ∧ Real.cos (6241/2048) ≤ (-9955636967/10000000000)) ∧ ((940899877/10000000000) ≤ Real.sin (6241/2048) ∧ Real.sin (6241/2048) ≤ (470449939/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-343899739/5000000000) ≤ Real.cos (4755/1024) ∧ Real.cos (4755/1024) ≤ (-687799477/10000000000)) ∧ ((-4988159277/5000000000) ≤ Real.sin (4755/1024) ∧ Real.sin (4755/1024) ≤ (-9976318553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((305510583/312500000) ≤ Real.cos (6217/1024) ∧ Real.cos (6217/1024) ≤ (9776338657/10000000000)) ∧ ((-2103141099/10000000000) ≤ Real.sin (6217/1024) ∧ Real.sin (6217/1024) ≤ (-1051570549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 21 32 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 20 32 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((94338013/200000000) ≤ Real.cos (2211/2048) ∧ Real.cos (2211/2048) ≤ (4716900651/10000000000)) ∧ ((551102759/625000000) ≤ Real.sin (2211/2048) ∧ Real.sin (2211/2048) ≤ (1763528829/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 21 32 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 20 32 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 12 16 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 11 16 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 23 32 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 22 32 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 23 32 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 22 32 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 23 32 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 22 32 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 23 32 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 22 32 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 23 32 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 22 32 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 23 32 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 22 32 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 23 32 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 22 32 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (6871/512) ≤ t) (h4 : t ≤ (3449/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6871/512) ≤ t ∧ t ≤ (3449/256) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2381307138810492597/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1195332312877158233/128000000000000000) := imul_nn (2381307138810492597/256000000000000000) (1195332312877158233/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3165435/1048576) (3203845/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1555/512) (19205/1048576) (by norm_num) hx2
  have hc2r : (-622785469/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9924696109/10000000000) := cos_encl2 _ (1555/512) (isub (-622785469/625000000) (-9924696109/10000000000) (imul_py (-9945465861/10000000000) (-1242974719/1250000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19101643/10000000000) (19101643/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (430301761/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (38283973/312500000) := sin_encl2 _ (1555/512) (iadd (430301761/5000000000) (38283973/312500000) (imul_nn (208551573/2000000000) (1042932793/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-182154343/10000000000) (182154343/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-622785469/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9924696109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (430301761/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (38283973/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6461224031/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3148735679/5000000000) := imul_px (-6461224031/10000000000) (-3148735679/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (273037379/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (794370899/10000000000) := imul_nn (273037379/5000000000) (794370899/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3538775969/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1851264321/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (273037379/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (794370899/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3774282517716090019/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3789113783619377551/256000000000000000) := imul_nn (3774282517716090019/256000000000000000) (3789113783619377551/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2282665/1048576) (2343767/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2259/1024) (30551/1048576) (by norm_num) hx3
  have hc3r : (-6168373583/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5696817693/10000000000) := cos_encl2 _ (2259/1024) (isub (-6168373583/10000000000) (-5696817693/10000000000) (imul_py (-1186770987/2000000000) (-5931336341/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-29314831/1250000000) (29314831/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7872880683/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8222071201/10000000000) := sin_encl2 _ (2259/1024) (iadd (7872880683/10000000000) (8222071201/10000000000) (imul_nn (321830709/400000000) (8049184159/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-86443521/5000000000) (86443521/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6168373583/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5696817693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7872880683/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8222071201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1552172529/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2770265283/10000000000) := imul_px (-1552172529/5000000000) (-2770265283/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3828447601/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2068952679/5000000000) := imul_nn (3828447601/10000000000) (2068952679/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (434430911/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (932263359/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4374522359/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4932276257/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4762614277624180209/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239066462575278511/12800000000000000) := imul_nn (4762614277624180209/256000000000000000) (239066462575278511/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6330871/1048576) (6407689/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1555/256) (38409/1048576) (by norm_num) hx4
  have hc4r : (2424976899/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2464611539/2500000000) := cos_encl2 _ (1555/256) (isub (2424976899/2500000000) (2464611539/2500000000) (imul_nn (9775895513/10000000000) (9782458239/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-75987917/10000000000) (75987917/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2432818781/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-342954101/2000000000) := sin_encl2 _ (1555/256) (iadd (-2432818781/10000000000) (-342954101/2000000000) (imul_py (-2074490497/10000000000) (-2073098789/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-89582071/2500000000) (89582071/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2424976899/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2464611539/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2432818781/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-342954101/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (390540067/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4144967547/10000000000) := imul_nn (390540067/1000000000) (4144967547/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-511437337/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-690405121/10000000000) := imul_px (-511437337/5000000000) (-690405121/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4339831581/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2538615453/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (670329537/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (132558473/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11058447896328290457/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (555095135998828051/25600000000000000) := imul_nn (11058447896328290457/512000000000000000) (555095135998828051/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2882507/1048576) (2971701/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5717/2048) (44597/1048576) (by norm_num) hx5
  have hc5r : (-2384824037/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2309763397/2500000000) := cos_encl2 _ (5717/2048) (isub (-2384824037/2500000000) (-2309763397/2500000000) (imul_py (-9393422779/10000000000) (-9384926957/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-145873369/10000000000) (145873369/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1513598933/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829323521/10000000000) := sin_encl2 _ (5717/2048) (iadd (1513598933/5000000000) (3829323521/10000000000) (imul_nn (3426709657/10000000000) (342981173/1000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-399511791/10000000000) (399511791/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2384824037/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2309763397/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1513598933/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3829323521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-697734609/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3213129321/10000000000) := imul_px (-697734609/2000000000) (-3213129321/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (526394729/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1400444807/10000000000) := imul_nn (526394729/5000000000) (1400444807/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (106394817/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (372820317/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4404437143/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5642315943/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12311179313059548391/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1235955681874126261/51200000000000000) := imul_nn (12311179313059548391/512000000000000000) (1235955681874126261/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5448101/1048576) (5547611/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5369/1024) (49755/1048576) (by norm_num) hx6
  have hc6r : (464710429/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (683904479/1250000000) := cos_encl2 _ (5369/1024) (isub (464710429/1000000000) (683904479/1250000000) (imul_nn (1011264153/2000000000) (5062019357/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-16368659/400000000) (16368659/400000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8864342967/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8374247989/10000000000) := sin_encl2 _ (5369/1024) (iadd (-8864342967/10000000000) (-8374247989/10000000000) (imul_py (-1078018727/1250000000) (-430722057/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-240193151/10000000000) (240193151/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (464710429/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (683904479/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8864342967/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8374247989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (14339053/100000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1785422879/10000000000) := imul_nn (14339053/100000000) (1785422879/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2892692113/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2583948591/10000000000) := imul_px (-2892692113/10000000000) (-2583948591/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (571265959/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (228095279/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (151174503/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (382295919/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13370348634152638109/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1677861026023711899/64000000000000000) := imul_nn (13370348634152638109/512000000000000000) (1677861026023711899/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1028881/1048576) (1136879/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2115/2048) (53999/1048576) (by norm_num) hx7
  have hc7r : (4675894269/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2783550253/5000000000) := cos_encl2 _ (2115/2048) (isub (4675894269/10000000000) (2783550253/5000000000) (imul_nn (1279524899/2500000000) (5124895179/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-442205327/10000000000) (442205327/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (16623259/20000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8850853891/10000000000) := sin_encl2 _ (2115/2048) (iadd (16623259/20000000) (8850853891/10000000000) (imul_nn (4287774291/5000000000) (8586934809/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-131959541/5000000000) (131959541/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (4675894269/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2783550253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (16623259/20000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8850853891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (651986909/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (824922213/5000000000) := imul_nn (651986909/5000000000) (824922213/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2317876887/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2623004909/10000000000) := imul_nn (2317876887/10000000000) (2623004909/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1794518827/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (529936889/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3829621917/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5681372261/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14287842832875728771/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7171993877256827423/256000000000000000) := imul_nn (14287842832875728771/512000000000000000) (7171993877256827423/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2907909/1048576) (3023099/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (181/64) (57595/1048576) (by norm_num) hx8
  have hc8r : (-9682072129/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-116612229/125000000) := cos_encl2 _ (181/64) (isub (-9682072129/10000000000) (-116612229/125000000) (imul_py (-9512700087/10000000000) (-4749175181/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-84686021/5000000000) (84686021/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (39944331/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (72121889/200000000) := sin_encl2 _ (181/64) (iadd (39944331/156250000) (72121889/200000000) (imul_nn (3078940047/10000000000) (3083591587/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-522502863/10000000000) (522502863/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9682072129/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-116612229/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (39944331/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (72121889/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1319797409/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-297914101/1250000000) := imul_px (-1319797409/5000000000) (-297914101/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (653103617/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (983118913/10000000000) := imul_nn (653103617/10000000000) (983118913/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (237360709/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1458028041/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2241362767/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3332245587/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3774282517717684091/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7578227567235695839/256000000000000000) := imul_nn (3774282517717684091/128000000000000000) (7578227567235695839/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4565003/1048576) (4686837/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9035/2048) (60917/1048576) (by norm_num) hx9
  have hc9r : (-3517407627/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2402667243/10000000000) := cos_encl2 _ (9035/2048) (isub (-3517407627/10000000000) (-2402667243/10000000000) (imul_py (-370317137/1250000000) (-1478768887/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-554870531/10000000000) (554870531/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-151925021/156250000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9362866689/10000000000) := sin_encl2 _ (9035/2048) (iadd (-151925021/156250000) (-9362866689/10000000000) (imul_py (-1910218563/2000000000) (-4767487609/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-172108529/10000000000) (172108529/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-3517407627/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2402667243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-151925021/156250000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9362866689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-178176909/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-113632281/2000000000) := imul_px (-178176909/2000000000) (-113632281/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2462680111/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2214047539/10000000000) := imul_px (-2462680111/10000000000) (-2214047539/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (58558291/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2347894677/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2020045423/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (890088727/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-110057563/1250000000) (-5032353/2500000000) hM hS9 (by norm_num)
  have e2 := imul_nn (338860647/125000000) (11991859451/2000000000) hT hI9 (by norm_num)
  have e3 := icmul (-1603592181/2000000000) (-1022690529/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (18210430351/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (27412857599/5000000000) := iadd (18210430351/10000000000) (27412857599/5000000000) (iadd (3278548907/1250000000) (59939167843/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (78584769/1000000000) (6326475579/2000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-417229091/2500000000) (-347195307/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (-22164120999/10000000000) (-19926427851/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (4281333231/2000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (27732707629/5000000000) := isub (4281333231/2000000000) (27732707629/5000000000) (isub (46257447/312500000) (33301294259/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (97652741/5000000000) (66816341/2000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-3317884259/1000000000) (-5942469/2000000) hT hi9 (by norm_num)
  have hY := iadd (-8245884277/2500000000) (-5875652659/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6001290617/5000000000) (-7624681667/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (761078841/10000000000) (461752521/5000000000) hM hi9 (by norm_num)
  have hYI := isub (-3231521569/2500000000) (-2096440127/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1817585601807/10000000000) (-1803091468811/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (33549804687/10000000000) (21051025391/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (51222349113/5000000000) (161925892187/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-1036838831/1000000000) (-5942469/8000000) hwi hi9 (by norm_num)
  have hZ := iadd (23019077479/2500000000) (154497805937/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-937701659/2500000000) (-119135651/625000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (399213022911/10000000000) (223806595581/5000000000) hw hi9 (by norm_num)
  have hZI := isub (-225681998899/5000000000) (-401119193327/10000000000) g3 g4 (by norm_num)
  have hPR2 : (33752120423/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (72748018993/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (21420250133/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (3638399487/625000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (33752120423/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (21420250133/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (5/8) (21/32) (3449/256) (132791/524288) (33752120423/10000000000) (21420250133/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (6871/512) ≤ t) (h4 : t ≤ (3449/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6871/512) ≤ t ∧ t ≤ (3449/256) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2r : (2381307138810492597/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1195332312877158233/128000000000000000) := imul_nn (2381307138810492597/256000000000000000) (1195332312877158233/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3165435/1048576) (3203845/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1555/512) (19205/1048576) (by norm_num) hx2
  have hc2r : (-622785469/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9924696109/10000000000) := cos_encl2 _ (1555/512) (isub (-622785469/625000000) (-9924696109/10000000000) (imul_py (-9945465861/10000000000) (-1242974719/1250000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19101643/10000000000) (19101643/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (430301761/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (38283973/312500000) := sin_encl2 _ (1555/512) (iadd (430301761/5000000000) (38283973/312500000) (imul_nn (208551573/2000000000) (1042932793/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-182154343/10000000000) (182154343/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-622785469/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9924696109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (430301761/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (38283973/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-316138687/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6162529291/10000000000) := imul_px (-316138687/500000000) (-6162529291/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (534373481/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (38867461/500000000) := imul_nn (534373481/10000000000) (38867461/500000000) hp2 hs2 (by norm_num)
  have hS2 : (183861313/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3837470709/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (534373481/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (38867461/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3r : (3774282517716090019/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3789113783619377551/256000000000000000) := imul_nn (3774282517716090019/256000000000000000) (3789113783619377551/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2282665/1048576) (2343767/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2259/1024) (30551/1048576) (by norm_num) hx3
  have hc3r : (-6168373583/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5696817693/10000000000) := cos_encl2 _ (2259/1024) (isub (-6168373583/10000000000) (-5696817693/10000000000) (imul_py (-1186770987/2000000000) (-5931336341/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-29314831/1250000000) (29314831/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7872880683/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8222071201/10000000000) := sin_encl2 _ (2259/1024) (iadd (7872880683/10000000000) (8222071201/10000000000) (imul_nn (321830709/400000000) (8049184159/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-86443521/5000000000) (86443521/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6168373583/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5696817693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7872880683/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8222071201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2999576709/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-535354343/2000000000) := imul_px (-2999576709/10000000000) (-535354343/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1849620741/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1999127723/5000000000) := imul_nn (1849620741/5000000000) (1999127723/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (677649551/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (580349497/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4233614963/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2387802333/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4r : (4762614277624180209/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239066462575278511/12800000000000000) := imul_nn (4762614277624180209/256000000000000000) (239066462575278511/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6330871/1048576) (6407689/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1555/256) (38409/1048576) (by norm_num) hx4
  have hc4r : (2424976899/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2464611539/2500000000) := cos_encl2 _ (1555/256) (isub (2424976899/2500000000) (2464611539/2500000000) (imul_nn (9775895513/10000000000) (9782458239/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-75987917/10000000000) (75987917/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2432818781/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-342954101/2000000000) := sin_encl2 _ (1555/256) (iadd (-2432818781/10000000000) (-342954101/2000000000) (imul_py (-2074490497/10000000000) (-2073098789/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-89582071/2500000000) (89582071/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2424976899/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2464611539/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2432818781/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-342954101/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3739824449/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (793846959/2000000000) := imul_nn (3739824449/10000000000) (793846959/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-979508211/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-661134201/10000000000) := imul_px (-979508211/10000000000) (-661134201/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2208737/5000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5129933789/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (25422709/78125000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (822894093/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5r : (11058447896328290457/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (555095135998828051/25600000000000000) := imul_nn (11058447896328290457/512000000000000000) (555095135998828051/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2882507/1048576) (2971701/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5717/2048) (44597/1048576) (by norm_num) hx5
  have hc5r : (-2384824037/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2309763397/2500000000) := cos_encl2 _ (5717/2048) (isub (-2384824037/2500000000) (-2309763397/2500000000) (imul_py (-9393422779/10000000000) (-9384926957/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-145873369/10000000000) (145873369/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1513598933/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829323521/10000000000) := sin_encl2 _ (5717/2048) (iadd (1513598933/5000000000) (3829323521/10000000000) (imul_nn (3426709657/10000000000) (342981173/1000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-399511791/10000000000) (399511791/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2384824037/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2309763397/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1513598933/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3829323521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3317549589/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3055522249/10000000000) := imul_px (-3317549589/10000000000) (-3055522249/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (500574563/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (665875683/5000000000) := imul_nn (500574563/5000000000) (665875683/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1099924411/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (103720577/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2127627939/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5446221831/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6r : (12311179313059548391/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1235955681874126261/51200000000000000) := imul_nn (12311179313059548391/512000000000000000) (1235955681874126261/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5448101/1048576) (5547611/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5369/1024) (49755/1048576) (by norm_num) hx6
  have hc6r : (464710429/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (683904479/1250000000) := cos_encl2 _ (5369/1024) (isub (464710429/1000000000) (683904479/1250000000) (imul_nn (1011264153/2000000000) (5062019357/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-16368659/400000000) (16368659/400000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8864342967/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8374247989/10000000000) := sin_encl2 _ (5369/1024) (iadd (-8864342967/10000000000) (-8374247989/10000000000) (imul_py (-1078018727/1250000000) (-430722057/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-240193151/10000000000) (240193151/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (464710429/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (683904479/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8864342967/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8374247989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1355823763/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1688200039/10000000000) := imul_nn (1355823763/10000000000) (1688200039/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2735174391/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-244324287/1000000000) := imul_px (-2735174391/10000000000) (-244324287/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1227874087/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3762611579/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1520081487/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3002978961/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7r : (13370348634152638109/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1677861026023711899/64000000000000000) := imul_nn (13370348634152638109/512000000000000000) (1677861026023711899/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1028881/1048576) (1136879/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2115/2048) (53999/1048576) (by norm_num) hx7
  have hc7r : (4675894269/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2783550253/5000000000) := cos_encl2 _ (2115/2048) (isub (4675894269/10000000000) (2783550253/5000000000) (imul_nn (1279524899/2500000000) (5124895179/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-442205327/10000000000) (442205327/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (16623259/20000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8850853891/10000000000) := sin_encl2 _ (2115/2048) (iadd (16623259/20000000) (8850853891/10000000000) (imul_nn (4287774291/5000000000) (8586934809/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-131959541/5000000000) (131959541/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (4675894269/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2783550253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (16623259/20000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8850853891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (613521157/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (155250753/1000000000) := imul_nn (613521157/5000000000) (155250753/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (1090563699/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (123412693/500000000) := imul_nn (1090563699/5000000000) (123412693/500000000) hp7 hs7 (by norm_num)
  have hS7 : (460348811/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5315119109/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (740241777/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5471232821/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp36 rp37 h1 h2
  have hx8r : (14287842832875728771/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7171993877256827423/256000000000000000) := imul_nn (14287842832875728771/512000000000000000) (7171993877256827423/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2907909/1048576) (3023099/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (181/64) (57595/1048576) (by norm_num) hx8
  have hc8r : (-9682072129/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-116612229/125000000) := cos_encl2 _ (181/64) (isub (-9682072129/10000000000) (-116612229/125000000) (imul_py (-9512700087/10000000000) (-4749175181/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-84686021/5000000000) (84686021/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (39944331/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (72121889/200000000) := sin_encl2 _ (181/64) (iadd (39944331/156250000) (72121889/200000000) (imul_nn (3078940047/10000000000) (3083591587/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-522502863/10000000000) (522502863/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9682072129/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-116612229/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (39944331/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (72121889/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-494704407/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1116681899/5000000000) := imul_px (-494704407/2000000000) (-1116681899/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (153003203/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (92126499/1000000000) := imul_nn (153003203/2500000000) (92126499/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (1209268453/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3081755311/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4313221697/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6392497811/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1059353389/10000000000) (-377896391/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (57883098203/10000000000) (86123925587/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-494704407/250000000) (-1116681899/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (18517784267/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (16969779703/2500000000) := iadd (18517784267/5000000000) (16969779703/2500000000) (iadd (28411872407/5000000000) (21436507299/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3245657633/2000000000) (648741093/156250000) hT hS8 (by norm_num)
  have f2 := imul_py (-2197421123/10000000000) (-67394089/500000000) hM hI8 (by norm_num)
  have f3 := icmul (153003203/312500000) (92126499/125000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (408242001/400000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (38820748579/10000000000) := isub (408242001/400000000) (38820748579/10000000000) (isub (3515233989/2000000000) (1748674043/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (348963093/5000000000) (2125683/25000000) hM hr8 (by norm_num)
  have u2 := imul_nn (8213164123/10000000000) (6205943263/5000000000) hT hi8 (by norm_num)
  have hY := iadd (8911090309/10000000000) (6631079863/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6664982421/2000000000) (-29971567687/10000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-316684841/10000000000) (-191254003/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-16566829051/5000000000) (-14827441423/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1817487945557/10000000000) (-1802993812561/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (41937255859/10000000000) (25261230469/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (402674110899/10000000000) (449559648169/10000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (641653447/2500000000) (581807181/1250000000) hwi hi8 (by norm_num)
  have hZ := iadd (405240724687/10000000000) (454214105617/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-312421051/250000000) (-4683057451/5000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-167438801399/10000000000) (-27586382831/2500000000) hw hi8 (by norm_num)
  have hZI := isub (24462172321/2500000000) (158072686497/10000000000) g3 g4 (by norm_num)
  have hPR2 : (34625746219/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (2129842831/312500000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6513187157/2500000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (11406833623/2000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (34625746219/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6513187157/2500000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (21/32) (11/16) (3449/256) (2143075/8388608) (34625746219/10000000000) (6513187157/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1711/128) ≤ t) (h4 : t ≤ (6871/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1711/128) ≤ t ∧ t ≤ (6871/512) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2r : (592987412968236477/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2381307138816745207/256000000000000000) := imul_nn (592987412968236477/64000000000000000) (2381307138816745207/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3127041/1048576) (3165439/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6145/2048) (19199/1048576) (by norm_num) hx2
  have hc2r : (-4963181419/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617075207/625000000) := cos_encl2 _ (6145/2048) (isub (-4963181419/5000000000) (-617075207/625000000) (imul_py (-9900612849/10000000000) (-9898953301/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-25749989/10000000000) (25749989/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (612427017/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1587642159/10000000000) := sin_encl2 _ (6145/2048) (iadd (612427017/5000000000) (1587642159/10000000000) (imul_nn (351532557/2500000000) (281273193/2000000000) pt38.2 hd2.1 (by norm_num)) (imul_nx (-90638097/5000000000) (90638097/5000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4963181419/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-617075207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (612427017/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1587642159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-616356717/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-91728757/156250000) := imul_px (-616356717/1000000000) (-91728757/156250000) hp2 hc2 (by norm_num)
  have hi2 : (182075599/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (492906579/5000000000) := imul_nn (182075599/2500000000) (492906579/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (383643283/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (64521243/156250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (182075599/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (492906579/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp42 rp43 h1 h2
  have hx3r : (939862812954770779/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7548565035444692129/512000000000000000) := imul_nn (939862812954770779/64000000000000000) (7548565035444692129/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1110953/524288) (1141335/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4399/2048) (15191/524288) (by norm_num) hx3
  have hc3r : (-1424803611/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5211299553/10000000000) := cos_encl2 _ (4399/2048) (isub (-1424803611/2500000000) (-5211299553/10000000000) (imul_py (-2728201097/5000000000) (-5454111803/10000000000) pt41.1 hd3.1 (by norm_num)) (imul_px (-971249/40000000) (971249/40000000) pt41.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (8218581017/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2134573029/2500000000) := sin_encl2 _ (4399/2048) (iadd (8218581017/10000000000) (2134573029/2500000000) (imul_nn (8376677723/10000000000) (838019541/1000000000) pt41.2 hd3.1 (by norm_num)) (imul_nx (-79048353/5000000000) (79048353/5000000000) pt41.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1424803611/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5211299553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (8218581017/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2134573029/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2677899579/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-142884453/625000000) := imul_px (-2677899579/10000000000) (-142884453/625000000) hp3 hc3 (by norm_num)
  have hi3 : (1802709579/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4011901831/10000000000) := imul_nn (1802709579/5000000000) (4011901831/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1158533251/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (115200519/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2166860777/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4997714989/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp45 rp46 h1 h2
  have hx4r : (1185974825937268569/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (476261427763043969/25600000000000000) := imul_nn (1185974825937268569/64000000000000000) (476261427763043969/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6254083/1048576) (6330877/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6145/1024) (38397/1048576) (by norm_num) hx4
  have hc4r : (4748007039/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9706400567/10000000000) := cos_encl2 _ (6145/1024) (isub (4748007039/5000000000) (9706400567/10000000000) (imul_nn (959798769/1000000000) (1920885391/2000000000) pt44.1 hd4.1 (by norm_num)) (imul_nx (-25493403/2500000000) (25493403/2500000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3136474131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2431212799/10000000000) := sin_encl2 _ (6145/1024) (iadd (-3136474131/10000000000) (-2431212799/10000000000) (imul_py (-2784776989/10000000000) (-2782909941/10000000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-175848571/5000000000) (175848571/5000000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4748007039/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9706400567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3136474131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2431212799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3357346501/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (935582681/2500000000) := imul_nn (3357346501/10000000000) (935582681/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-241855329/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-859563151/10000000000) := imul_px (-241855329/2000000000) (-859563151/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (564484969/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1396384757/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3124444909/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2069075919/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp48 rp49 h1 h2
  have hx5r : (2753748268173148737/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1105844789634081629/51200000000000000) := imul_nn (2753748268173148737/128000000000000000) (1105844789634081629/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2793511/1048576) (2882521/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5543/2048) (44505/1048576) (by norm_num) hx5
  have hc5r : (-9247370537/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4440721699/5000000000) := cos_encl2 _ (5543/2048) (isub (-9247370537/10000000000) (-4440721699/5000000000) (imul_py (-1813698207/2000000000) (-90603229/100000000) pt47.1 hd5.1 (by norm_num)) (imul_px (-89439751/5000000000) (89439751/5000000000) pt47.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1912931003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4599451049/10000000000) := sin_encl2 _ (5543/2048) (iadd (1912931003/5000000000) (4599451049/10000000000) (imul_nn (4210758469/10000000000) (2107277293/5000000000) pt47.2 hd5.1 (by norm_num)) (imul_nx (-384896463/10000000000) (384896463/10000000000) pt47.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9247370537/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4440721699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1912931003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4599451049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3058275571/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2656169577/10000000000) := imul_px (-3058275571/10000000000) (-2656169577/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (286049739/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (380280771/2500000000) := imul_nn (286049739/2500000000) (380280771/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1457604181/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2929369451/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (853728773/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2829637461/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp51 rp52 h1 h2
  have hx6r : (3065700451847604031/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2462235862614416219/102400000000000000) := imul_nn (3065700451847604031/128000000000000000) (2462235862614416219/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1337237/262144) (1362027/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (659/128) (12395/262144) (by norm_num) hx6
  have hc6r : (3790301277/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2326099087/5000000000) := cos_encl2 _ (659/128) (isub (3790301277/10000000000) (2326099087/5000000000) (imul_nn (843777809/2000000000) (2111805203/5000000000) pt50.1 hd6.1 (by norm_num)) (imul_nx (-53573471/1250000000) (53573471/1250000000) pt50.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9263982569/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8854438673/10000000000) := sin_encl2 _ (659/128) (iadd (-9263982569/10000000000) (-8854438673/10000000000) (imul_py (-9064276869/10000000000) (-9054144373/10000000000) pt50.2 hd6.1 (by norm_num)) (imul_px (-1997057/100000000) (1997057/100000000) pt50.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3790301277/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2326099087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9263982569/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8854438673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (494344871/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (54292453/400000000) := imul_nn (494344871/5000000000) (54292453/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-84463489/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2309656159/10000000000) := imul_px (-84463489/312500000) (-2309656159/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2446293923/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (535835097/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1565812217/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3349618763/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp54 rp55 h1 h2
  have hx7r : (3329452265032042469/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3342587158541294421/128000000000000000) := imul_nn (3329452265032042469/128000000000000000) (3342587158541294421/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (920805/1048576) (1028891/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (119/128) (54043/1048576) (by norm_num) hx7
  have hc7r : (694980891/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1598474641/2500000000) := cos_encl2 _ (119/128) (isub (694980891/1250000000) (1598474641/2500000000) (imul_nn (2986450549/5000000000) (2990422297/5000000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-41305397/1000000000) (41305397/1000000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1923859309/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1664516011/2000000000) := sin_encl2 _ (119/128) (iadd (1923859309/2500000000) (1664516011/2000000000) (imul_nn (1000460813/1250000000) (8014330787/10000000000) pt53.2 hd7.1 (by norm_num)) (imul_px (-77062317/2500000000) (77062317/2500000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (694980891/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1598474641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1923859309/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1664516011/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1291930183/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (335576151/2000000000) := imul_nn (1291930183/10000000000) (335576151/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (894086421/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (218400351/1000000000) := imul_nn (894086421/5000000000) (218400351/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1869112053/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5964561531/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3353985059/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5533622273/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8r : (3557924477812599611/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14287842832888275217/512000000000000000) := imul_nn (3557924477812599611/128000000000000000) (14287842832888275217/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2792689/1048576) (2907919/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5567/2048) (57615/1048576) (by norm_num) hx8
  have hc8r : (-233574357/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221944401/250000000) := cos_encl2 _ (5567/2048) (isub (-233574357/250000000) (-221944401/250000000) (imul_py (-455862827/500000000) (-455174689/500000000) pt56.1 hd8.1 (by norm_num)) (imul_px (-11285887/500000000) (11285887/500000000) pt56.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3600838829/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (576119067/1250000000) := sin_encl2 _ (5567/2048) (iadd (3600838829/10000000000) (576119067/1250000000) (imul_nn (4101795113/10000000000) (1026999063/2500000000) pt56.2 hd8.1 (by norm_num)) (imul_nx (-125239071/2500000000) (125239071/2500000000) pt56.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-233574357/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-221944401/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3600838829/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (576119067/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1118358613/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-466580337/2500000000) := imul_px (-1118358613/5000000000) (-466580337/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (189245661/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (137923471/1250000000) := imul_nn (189245661/2500000000) (137923471/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (4692209/31250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4098240183/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4110967703/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6637010041/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-640350029/5000000000) (-4692209/125000000) hM hS8 (by norm_num)
  have e2 := imul_nn (13738019023/2500000000) (44534078117/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1118358613/625000000) (-466580337/312500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (17888819113/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (7376220873/1000000000) := iadd (17888819113/5000000000) (7376220873/1000000000) (iadd (26835688017/5000000000) (44346389757/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20070923997/10000000000) (54998063081/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-1037032819/5000000000) (-41109677/400000000) hM hI8 (by norm_num)
  have f3 := icmul (189245661/312500000) (137923471/156250000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (6135781889/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (51016267567/10000000000) := isub (6135781889/5000000000) (51016267567/10000000000) (isub (10549332961/5000000000) (57072128719/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (466580337/10000000000) (349487067/5000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (1264841117/1250000000) (2961475529/2000000000) hT hi8 (by norm_num)
  have hY := iadd (10585309273/10000000000) (15506351779/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3001657043/1000000000) (-24947467393/10000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-172404339/5000000000) (-189245661/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-29827324769/10000000000) (-4920531743/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-14088177979/78125000) (-1788535766601/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5133/1024) (6871/1024) hT h2s (by norm_num)
  have g1 := imul_nx (166899124143/5000000000) (201672130359/5000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (3794523351/10000000000) (7403688823/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (337592771637/10000000000) (410747949541/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3001657043/2000000000) (-584706267/625000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-19897245767/1000000000) (-135389053349/10000000000) hw hi8 (by norm_num)
  have hZI := isub (60190384067/5000000000) (94808578699/5000000000) g3 g4 (by norm_num)
  have hPR2 : (31541053707/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (72748178569/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25826859469/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (2716204347/400000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (31541053707/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (25826859469/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (11/16) (3/4) (6871/512) (2008241/8388608) (31541053707/10000000000) (25826859469/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (6871/512) ≤ t) (h4 : t ≤ (3449/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6871/512) ≤ t ∧ t ≤ (3449/256) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2r : (2381307138810492597/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1195332312877158233/128000000000000000) := imul_nn (2381307138810492597/256000000000000000) (1195332312877158233/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3165435/1048576) (3203845/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1555/512) (19205/1048576) (by norm_num) hx2
  have hc2r : (-622785469/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9924696109/10000000000) := cos_encl2 _ (1555/512) (isub (-622785469/625000000) (-9924696109/10000000000) (imul_py (-9945465861/10000000000) (-1242974719/1250000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19101643/10000000000) (19101643/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (430301761/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (38283973/312500000) := sin_encl2 _ (1555/512) (iadd (430301761/5000000000) (38283973/312500000) (imul_nn (208551573/2000000000) (1042932793/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-182154343/10000000000) (182154343/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-622785469/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9924696109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (430301761/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (38283973/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3093644779/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5901258241/10000000000) := imul_px (-3093644779/5000000000) (-5901258241/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (127929449/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (760692207/10000000000) := imul_nn (127929449/2500000000) (760692207/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1906355221/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4098741759/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (127929449/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (760692207/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp42 rp43 h1 h2
  have hx3r : (3774282517716090019/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3789113783619377551/256000000000000000) := imul_nn (3774282517716090019/256000000000000000) (3789113783619377551/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2282665/1048576) (2343767/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2259/1024) (30551/1048576) (by norm_num) hx3
  have hc3r : (-6168373583/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5696817693/10000000000) := cos_encl2 _ (2259/1024) (isub (-6168373583/10000000000) (-5696817693/10000000000) (imul_py (-1186770987/2000000000) (-5931336341/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-29314831/1250000000) (29314831/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7872880683/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8222071201/10000000000) := sin_encl2 _ (2259/1024) (iadd (7872880683/10000000000) (8222071201/10000000000) (imul_nn (321830709/400000000) (8049184159/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-86443521/5000000000) (86443521/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6168373583/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5696817693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7872880683/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8222071201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2898344181/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2499143783/10000000000) := imul_px (-2898344181/10000000000) (-2499143783/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (690752693/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (965829643/2500000000) := imul_nn (690752693/2000000000) (965829643/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (914366261/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (199949747/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3965481261/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4624010779/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp45 rp46 h1 h2
  have hx4r : (4762614277624180209/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239066462575278511/12800000000000000) := imul_nn (4762614277624180209/256000000000000000) (239066462575278511/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6330871/1048576) (6407689/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1555/256) (38409/1048576) (by norm_num) hx4
  have hc4r : (2424976899/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2464611539/2500000000) := cos_encl2 _ (1555/256) (isub (2424976899/2500000000) (2464611539/2500000000) (imul_nn (9775895513/10000000000) (9782458239/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-75987917/10000000000) (75987917/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2432818781/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-342954101/2000000000) := sin_encl2 _ (1555/256) (iadd (-2432818781/10000000000) (-342954101/2000000000) (imul_py (-2074490497/10000000000) (-2073098789/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-89582071/2500000000) (89582071/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2424976899/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2464611539/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2432818781/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-342954101/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1714716857/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3800952339/10000000000) := imul_nn (1714716857/5000000000) (3800952339/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-117247537/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-30313133/500000000) := imul_px (-117247537/1250000000) (-30313133/500000000) hp4 hs4 (by norm_num)
  have hS4 : (173751999/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1080110063/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (605500193/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4017748119/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp48 rp49 h1 h2
  have hx5r : (11058447896328290457/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (555095135998828051/25600000000000000) := imul_nn (11058447896328290457/512000000000000000) (555095135998828051/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2882507/1048576) (2971701/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5717/2048) (44597/1048576) (by norm_num) hx5
  have hc5r : (-2384824037/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2309763397/2500000000) := cos_encl2 _ (5717/2048) (isub (-2384824037/2500000000) (-2309763397/2500000000) (imul_py (-9393422779/10000000000) (-9384926957/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-145873369/10000000000) (145873369/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1513598933/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829323521/10000000000) := sin_encl2 _ (5717/2048) (iadd (1513598933/5000000000) (3829323521/10000000000) (imul_nn (3426709657/10000000000) (342981173/1000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-399511791/10000000000) (399511791/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2384824037/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2309763397/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1513598933/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3829323521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1577410371/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2763119907/10000000000) := imul_px (-1577410371/5000000000) (-2763119907/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (226335701/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1266427741/10000000000) := imul_nn (226335701/2500000000) (1266427741/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1188979233/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (329678801/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3932843769/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (264208793/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp51 rp52 h1 h2
  have hx6r : (12311179313059548391/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1235955681874126261/51200000000000000) := imul_nn (12311179313059548391/512000000000000000) (1235955681874126261/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5448101/1048576) (5547611/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5369/1024) (49755/1048576) (by norm_num) hx6
  have hc6r : (464710429/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (683904479/1250000000) := cos_encl2 _ (5369/1024) (isub (464710429/1000000000) (683904479/1250000000) (imul_nn (1011264153/2000000000) (5062019357/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-16368659/400000000) (16368659/400000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8864342967/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8374247989/10000000000) := sin_encl2 _ (5369/1024) (iadd (-8864342967/10000000000) (-8374247989/10000000000) (imul_py (-1078018727/1250000000) (-430722057/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-240193151/10000000000) (240193151/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (464710429/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (683904479/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8864342967/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8374247989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1212184469/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (319254257/2000000000) := imul_nn (1212184469/10000000000) (319254257/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2586234001/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-218439973/1000000000) := imul_px (-2586234001/10000000000) (-218439973/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1200581851/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4233701693/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (168326221/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (309977613/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp54 rp55 h1 h2
  have hx7r : (13370348634152638109/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1677861026023711899/64000000000000000) := imul_nn (13370348634152638109/512000000000000000) (1677861026023711899/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1028881/1048576) (1136879/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2115/2048) (53999/1048576) (by norm_num) hx7
  have hc7r : (4675894269/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2783550253/5000000000) := cos_encl2 _ (2115/2048) (isub (4675894269/10000000000) (2783550253/5000000000) (imul_nn (1279524899/2500000000) (5124895179/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-442205327/10000000000) (442205327/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (16623259/20000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8850853891/10000000000) := sin_encl2 _ (2115/2048) (iadd (16623259/20000000) (8850853891/10000000000) (imul_nn (4287774291/5000000000) (8586934809/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-131959541/5000000000) (131959541/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (4675894269/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2783550253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (16623259/20000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8850853891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (217305577/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1460913199/10000000000) := imul_nn (217305577/2000000000) (1460913199/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (386271233/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1161316313/5000000000) := imul_nn (386271233/2000000000) (1161316313/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3487691587/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1423653723/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3277965933/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1355602189/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8r : (14287842832875728771/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7171993877256827423/256000000000000000) := imul_nn (14287842832875728771/512000000000000000) (7171993877256827423/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2907909/1048576) (3023099/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (181/64) (57595/1048576) (by norm_num) hx8
  have hc8r : (-9682072129/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-116612229/125000000) := cos_encl2 _ (181/64) (isub (-9682072129/10000000000) (-116612229/125000000) (imul_py (-9512700087/10000000000) (-4749175181/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-84686021/5000000000) (84686021/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (39944331/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (72121889/200000000) := sin_encl2 _ (181/64) (iadd (39944331/156250000) (72121889/200000000) (imul_nn (3078940047/10000000000) (3083591587/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-522502863/10000000000) (522502863/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9682072129/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-116612229/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (39944331/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (72121889/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-144868599/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-490293721/2500000000) := imul_px (-144868599/625000000) (-490293721/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (537424381/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (215825639/2500000000) := imul_nn (537424381/10000000000) (215825639/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (1169794003/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (466680001/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1907695157/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (392856957/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1166700003/10000000000) (-584897/20000000) hM hS8 (by norm_num)
  have e2 := imul_nn (800034999/156250000) (42342613897/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-144868599/78125000) (-490293721/312500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (31492359261/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (34351690111/5000000000) := iadd (31492359261/10000000000) (34351690111/5000000000) (iadd (50035539933/10000000000) (42196389647/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1569854413/1000000000) (25149676929/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-392856957/2000000000) (-476923789/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (537424381/1250000000) (215825639/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (487298563/500000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (9592848719/2000000000) := isub (487298563/500000000) (9592848719/2000000000) (isub (4163097927/2500000000) (52263638643/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (490293721/10000000000) (144868599/2000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (3606096603/5000000000) (11630978577/10000000000) hT hi8 (by norm_num)
  have hY := iadd (7702486927/10000000000) (3088830393/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7807059343/2500000000) (-13159406863/5000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-269782049/10000000000) (-26871219/2000000000) hM hi8 (by norm_num)
  have hYI := isub (-31093881277/10000000000) (-26049031677/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1817468414307/10000000000) (-1802661781311/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (50324707031/10000000000) (3449/512) hT h2s (by norm_num)
  have g1 := imul_nx (70706700197/2000000000) (105317641163/2500000000) hw hr8 (by norm_num)
  have g2 := imul_nn (676143113/2500000000) (5815489289/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (356238073437/10000000000) (427086053941/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7807059343/5000000000) (-9869555147/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-156902512753/10000000000) (-96879439197/10000000000) hw hi8 (by norm_num)
  have hZI := isub (81265320511/10000000000) (73516478803/5000000000) g3 g4 (by norm_num)
  have hPR2 : (29025511739/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (69300949821/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (23617000853/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (65042777543/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (29025511739/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (23617000853/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (11/16) (3/4) (3449/256) (2008241/8388608) (29025511739/10000000000) (23617000853/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (3449/256) ≤ t) (h4 : t ≤ (6925/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3449/256) ≤ t ∧ t ≤ (6925/512) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1195332312874019643/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (96000884507675509/10240000000000000) := imul_nn (1195332312874019643/128000000000000000) (96000884507675509/10240000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (800941/262144) (810579/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6295/2048) (4819/262144) (by norm_num) hx2
  have hc2r : (-4994724003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9962831113/10000000000) := cos_encl2 _ (6295/2048) (isub (-4994724003/5000000000) (-9962831113/10000000000) (imul_py (-1995396491/2000000000) (-1246912083/1250000000) pt59.1 hd2.1 (by norm_num)) (imul_px (-12465551/10000000000) (12465551/10000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (247289693/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (34460329/400000000) := sin_encl2 _ (6295/2048) (iadd (247289693/5000000000) (34460329/400000000) (imul_nn (169496629/2500000000) (135620219/2000000000) pt59.2 hd2.1 (by norm_num)) (imul_nx (-18340713/1000000000) (18340713/1000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4994724003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9962831113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (247289693/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (34460329/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1619339261/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1264333797/2000000000) := imul_px (-1619339261/2500000000) (-1264333797/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (156911581/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (139654773/2500000000) := imul_nn (156911581/5000000000) (139654773/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (880660739/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (735666203/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (156911581/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (139654773/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1894556891806548461/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (304315603961312723/20480000000000000) := imul_nn (1894556891806548461/128000000000000000) (304315603961312723/20480000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (292887/131072) (300521/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1159/512) (3817/131072) (by norm_num) hx3
  have hc3r : (-6611586691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6160750871/10000000000) := cos_encl2 _ (1159/512) (isub (-6611586691/10000000000) (-6160750871/10000000000) (imul_py (-3193761513/5000000000) (-798101817/1250000000) pt60.1 hd3.1 (by norm_num)) (imul_px (-44812733/2000000000) (44812733/2000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (234526507/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7880137963/10000000000) := sin_encl2 _ (1159/512) (iadd (234526507/312500000) (7880137963/10000000000) (imul_nn (7690861831/10000000000) (1923531089/2500000000) pt60.2 hd3.1 (by norm_num)) (imul_nx (-186013607/10000000000) (186013607/10000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6611586691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6160750871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (234526507/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7880137963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1663700017/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1497934037/5000000000) := imul_px (-1663700017/5000000000) (-1497934037/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3649479693/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (39658213/100000000) := imul_nn (3649479693/10000000000) (39658213/100000000) hp3 hs3 (by norm_num)
  have hS3 : (97621461/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (682462941/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (792660571/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (565555049/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2390664625749643071/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (19200176901522803/1024000000000000) := imul_nn (2390664625749643071/128000000000000000) (19200176901522803/1024000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (800941/131072) (810579/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (6295/1024) (4819/131072) (by norm_num) hx4
  have hc4r : (615724487/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9957783213/10000000000) := cos_encl2 _ (6295/1024) (isub (615724487/625000000) (9957783213/10000000000) (imul_nn (9901339223/10000000000) (4954017891/5000000000) pt61.1 hd4.1 (by norm_num)) (imul_nx (-49747431/10000000000) (49747431/10000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-429339977/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493943337/5000000000) := sin_encl2 _ (6295/1024) (iadd (-429339977/2500000000) (-493943337/5000000000) (imul_py (-676540273/5000000000) (-338041509/2500000000) pt61.2 hd4.1 (by norm_num)) (imul_px (-182139681/5000000000) (182139681/5000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (615724487/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9957783213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-429339977/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-493943337/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (793294427/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (83734673/200000000) := imul_nn (793294427/2000000000) (83734673/200000000) hp4 hc4 (by norm_num)
  have hi4 : (-361030581/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-99436341/2500000000) := imul_px (-361030581/5000000000) (-99436341/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (4161715057/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4869196591/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3241241693/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1031673757/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5550951359981992983/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (44581430174449223/2048000000000000) := imul_nn (5550951359981992983/256000000000000000) (44581430174449223/2048000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1485751/524288) (1530441/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5891/2048) (22345/524288) (by norm_num) hx5
  have hc5r : (-9762267713/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47650739/50000000) := cos_encl2 _ (5891/2048) (isub (-9762267713/10000000000) (-47650739/50000000) (imul_py (-1930118037/2000000000) (-602614083/625000000) pt62.1 hd5.1 (by norm_num)) (imul_px (-13959691/1250000000) (13959691/1250000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1103320501/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3031631453/10000000000) := sin_encl2 _ (5891/2048) (iadd (1103320501/5000000000) (3031631453/10000000000) (imul_nn (2617946311/10000000000) (10235649/39062500) pt62.2 hd5.1 (by norm_num)) (imul_nx (-411305309/10000000000) (411305309/10000000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9762267713/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-47650739/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1103320501/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3031631453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3570217309/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3314365161/10000000000) := imul_px (-3570217309/10000000000) (-3314365161/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (95927343/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (110871607/1000000000) := imul_nn (95927343/1250000000) (110871607/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (147874437/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (155483143/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4008660437/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2617705549/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6179778409364340329/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (99263474595283553/4096000000000000) := imul_nn (6179778409364340329/256000000000000000) (99263474595283553/4096000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2773541/524288) (2823131/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10931/2048) (24795/524288) (by norm_num) hx6
  have hc6r : (54610151/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246920767/2000000000) := cos_encl2 _ (10931/2048) (isub (54610151/100000000) (1246920767/2000000000) (imul_nn (2922268917/5000000000) (5851081101/10000000000) pt63.1 hd6.1 (by norm_num)) (imul_nx (-191761367/5000000000) (191761367/5000000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2096566621/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1955942653/2500000000) := sin_encl2 _ (10931/2048) (iadd (-2096566621/2500000000) (-1955942653/2500000000) (imul_py (-4054776503/5000000000) (-810048409/1000000000) pt63.2 hd6.1 (by norm_num)) (imul_px (-138356739/5000000000) (138356739/5000000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (54610151/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1246920767/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2096566621/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1955942653/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1685044709/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2034531991/10000000000) := imul_nn (1685044709/10000000000) (2034531991/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-342085237/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2414093907/10000000000) := imul_px (-342085237/1250000000) (-2414093907/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2276542457/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3589363421/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1271978541/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2821317191/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6711444104088553171/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (134754277822142127/5120000000000000) := imul_nn (6711444104088553171/256000000000000000) (134754277822142127/5120000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (568241/524288) (622159/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2325/2048) (26959/524288) (by norm_num) hx7
  have hc7r : (1873623961/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2342609667/5000000000) := cos_encl2 _ (2325/2048) (isub (1873623961/5000000000) (2342609667/5000000000) (imul_nn (4213444813/10000000000) (4219022443/10000000000) pt64.1 hd7.1 (by norm_num)) (imul_px (-466196891/10000000000) (466196891/10000000000) pt64.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (552342767/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9283356301/10000000000) := sin_encl2 _ (2325/2048) (iadd (552342767/625000000) (9283356301/10000000000) (imul_nn (90544273/100000000) (9066413273/10000000000) pt64.2 hd7.1 (by norm_num)) (imul_px (-54235757/2500000000) (54235757/2500000000) pt64.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1873623961/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2342609667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (552342767/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9283356301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (65312549/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (55539741/400000000) := imul_nn (65312549/625000000) (55539741/400000000) hp7 hc7 (by norm_num)
  have hi7 : (492904563/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (550235931/2000000000) := imul_nn (492904563/2000000000) (550235931/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (3321543241/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2488928473/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (934125339/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2786248423/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7171993877250529549/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (576005307045561379/20480000000000000) := imul_nn (7171993877250529549/256000000000000000) (576005307045561379/20480000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (94453/32768) (98059/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (47/16) (1803/32768) (by norm_num) hx8
  have hc8r : (-154749581/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1933221797/2000000000) := cos_encl2 _ (47/16) (isub (-154749581/156250000) (-1933221797/2000000000) (imul_py (-78339623/80000000) (-4888814647/5000000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-111520309/10000000000) (111520309/10000000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (371226789/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2565599317/10000000000) := sin_encl2 _ (47/16) (iadd (371226789/2500000000) (2565599317/10000000000) (imul_nn (404743837/2000000000) (253348411/1250000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-538812029/10000000000) (538812029/10000000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-154749581/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1933221797/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (371226789/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2565599317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2700091049/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1234720489/5000000000) := imul_px (-2700091049/10000000000) (-1234720489/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (379355393/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (174862947/2500000000) := imul_nn (379355393/10000000000) (174862947/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (19420381/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (78387999/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4115856749/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3135974317/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1894556891807348629/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (608631207922379747/20480000000000000) := imul_nn (1894556891807348629/64000000000000000) (608631207922379747/20480000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4686827/1048576) (4808725/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9273/2048) (60949/1048576) (by norm_num) hx9
  have hc9r : (-1203247067/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1260626333/10000000000) := cos_encl2 _ (9273/2048) (isub (-1203247067/5000000000) (-1260626333/10000000000) (imul_py (-229388781/1250000000) (-1832010219/10000000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-285691943/5000000000) (285691943/5000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9936843213/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853451919/5000000000) := sin_encl2 _ (9273/2048) (iadd (-9936843213/10000000000) (-4853451919/5000000000) (imul_py (-9830176519/10000000000) (-2453392633/2500000000) pt66.2 hd9.1 (by norm_num)) (imul_nx (-53333347/5000000000) (53333347/5000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1203247067/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1260626333/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9936843213/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4853451919/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-76189223/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-74525429/2500000000) := imul_px (-76189223/1250000000) (-74525429/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2516791053/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-573850597/2500000000) := imul_px (-2516791053/10000000000) (-573850597/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1492301/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (552578563/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (49970803/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1988273123/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-165773569/2000000000) (-4103827/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (21543662443/10000000000) (13446085329/2500000000) hT hI9 (by norm_num)
  have e3 := icmul (-685703007/1250000000) (-670728861/2500000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (7614585271/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (10219464409/2000000000) := iadd (7614585271/5000000000) (10219464409/2000000000) (iadd (10357397299/5000000000) (53780237489/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (160842067/10000000000) (29895363663/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1491204843/10000000000) (-549678833/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-22651119477/10000000000) (-5164655373/2500000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (2671142799/1250000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (54037687983/10000000000) := isub (2671142799/1250000000) (54037687983/10000000000) (isub (7105209/100000000) (15693284253/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (6404529/625000000) (228567669/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-17020291057/5000000000) (-966411479/312500000) hT hi9 (by norm_num)
  have hY := iadd (-678762193/200000000) (-30696599659/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-412195601/500000000) (-4016221947/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (78904457/1000000000) (188759329/2000000000) hM hi9 (by norm_num)
  have hYI := isub (-1837541733/2000000000) (-4805266517/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1831822853089/10000000000) (-908636550903/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3449/1024) (5283355713/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (1692913219/312500000) (111652127881/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-10637681911/10000000000) (-966411479/1250000000) hwi hi9 (by norm_num)
  have hZ := iadd (43535541097/10000000000) (103920836049/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2576222507/10000000000) (-502027743/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (417137301753/10000000000) (230515768367/5000000000) hw hi9 (by norm_num)
  have hZI := isub (-463607759241/10000000000) (-418141357239/10000000000) g3 g4 (by norm_num)
  have hPR2 : (30980577233/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (34514303417/5000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4869777803/2500000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (54759863083/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30980577233/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4869777803/2500000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (5/8) (21/32) (6925/512) (132791/524288) (30980577233/10000000000) (4869777803/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (3449/256) ≤ t) (h4 : t ≤ (6925/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3449/256) ≤ t ∧ t ≤ (6925/512) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2r : (1195332312874019643/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (96000884507675509/10240000000000000) := imul_nn (1195332312874019643/128000000000000000) (96000884507675509/10240000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (800941/262144) (810579/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6295/2048) (4819/262144) (by norm_num) hx2
  have hc2r : (-4994724003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9962831113/10000000000) := cos_encl2 _ (6295/2048) (isub (-4994724003/5000000000) (-9962831113/10000000000) (imul_py (-1995396491/2000000000) (-1246912083/1250000000) pt59.1 hd2.1 (by norm_num)) (imul_px (-12465551/10000000000) (12465551/10000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (247289693/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (34460329/400000000) := sin_encl2 _ (6295/2048) (iadd (247289693/5000000000) (34460329/400000000) (imul_nn (169496629/2500000000) (135620219/2000000000) pt59.2 hd2.1 (by norm_num)) (imul_nx (-18340713/1000000000) (18340713/1000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4994724003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9962831113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (247289693/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (34460329/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6338561057/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1546552103/2500000000) := imul_px (-6338561057/10000000000) (-1546552103/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (307098567/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (546649073/10000000000) := imul_nn (307098567/10000000000) (546649073/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3661438943/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (953447897/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (307098567/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (546649073/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3r : (1894556891806548461/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (304315603961312723/20480000000000000) := imul_nn (1894556891806548461/128000000000000000) (304315603961312723/20480000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (292887/131072) (300521/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1159/512) (3817/131072) (by norm_num) hx3
  have hc3r : (-6611586691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6160750871/10000000000) := cos_encl2 _ (1159/512) (isub (-6611586691/10000000000) (-6160750871/10000000000) (imul_py (-3193761513/5000000000) (-798101817/1250000000) pt60.1 hd3.1 (by norm_num)) (imul_px (-44812733/2000000000) (44812733/2000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (234526507/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7880137963/10000000000) := sin_encl2 _ (1159/512) (iadd (234526507/312500000) (7880137963/10000000000) (imul_nn (7690861831/10000000000) (1923531089/2500000000) pt60.2 hd3.1 (by norm_num)) (imul_nx (-186013607/10000000000) (186013607/10000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6611586691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6160750871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (234526507/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7880137963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-401887977/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2894760647/10000000000) := imul_px (-401887977/1250000000) (-2894760647/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (705262711/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1915989521/5000000000) := imul_nn (705262711/2000000000) (1915989521/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (446335127/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (919030941/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1916706061/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (875725623/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4r : (2390664625749643071/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (19200176901522803/1024000000000000) := imul_nn (2390664625749643071/128000000000000000) (19200176901522803/1024000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (800941/131072) (810579/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (6295/1024) (4819/131072) (by norm_num) hx4
  have hc4r : (615724487/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9957783213/10000000000) := cos_encl2 _ (6295/1024) (isub (615724487/625000000) (9957783213/10000000000) (imul_nn (9901339223/10000000000) (4954017891/5000000000) pt61.1 hd4.1 (by norm_num)) (imul_nx (-49747431/10000000000) (49747431/10000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-429339977/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493943337/5000000000) := sin_encl2 _ (6295/1024) (iadd (-429339977/2500000000) (-493943337/5000000000) (imul_py (-676540273/5000000000) (-338041509/2500000000) pt61.2 hd4.1 (by norm_num)) (imul_px (-182139681/5000000000) (182139681/5000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (615724487/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9957783213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-429339977/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-493943337/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3798306683/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (801846031/2000000000) := imul_nn (3798306683/10000000000) (801846031/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-138289637/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-19044113/500000000) := imul_px (-138289637/2000000000) (-19044113/500000000) hp4 hs4 (by norm_num)
  have hS4 : (424464181/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (616032637/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3141963937/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (799549171/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5r : (5550951359981992983/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (44581430174449223/2048000000000000) := imul_nn (5550951359981992983/256000000000000000) (44581430174449223/2048000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1485751/524288) (1530441/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5891/2048) (22345/524288) (by norm_num) hx5
  have hc5r : (-9762267713/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47650739/50000000) := cos_encl2 _ (5891/2048) (isub (-9762267713/10000000000) (-47650739/50000000) (imul_py (-1930118037/2000000000) (-602614083/625000000) pt62.1 hd5.1 (by norm_num)) (imul_px (-13959691/1250000000) (13959691/1250000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1103320501/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3031631453/10000000000) := sin_encl2 _ (5891/2048) (iadd (1103320501/5000000000) (3031631453/10000000000) (imul_nn (2617946311/10000000000) (10235649/39062500) pt62.2 hd5.1 (by norm_num)) (imul_nx (-411305309/10000000000) (411305309/10000000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9762267713/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-47650739/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1103320501/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3031631453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3395094013/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3151792373/10000000000) := imul_px (-3395094013/10000000000) (-3151792373/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (729776119/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (527166131/5000000000) := imul_nn (729776119/10000000000) (527166131/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (849547797/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1776468723/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (483967507/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5052078117/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6r : (6179778409364340329/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (99263474595283553/4096000000000000) := imul_nn (6179778409364340329/256000000000000000) (99263474595283553/4096000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2773541/524288) (2823131/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10931/2048) (24795/524288) (by norm_num) hx6
  have hc6r : (54610151/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246920767/2000000000) := cos_encl2 _ (10931/2048) (isub (54610151/100000000) (1246920767/2000000000) (imul_nn (2922268917/5000000000) (5851081101/10000000000) pt63.1 hd6.1 (by norm_num)) (imul_nx (-191761367/5000000000) (191761367/5000000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2096566621/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1955942653/2500000000) := sin_encl2 _ (10931/2048) (iadd (-2096566621/2500000000) (-1955942653/2500000000) (imul_py (-4054776503/5000000000) (-810048409/1000000000) pt63.2 hd6.1 (by norm_num)) (imul_px (-138356739/5000000000) (138356739/5000000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (54610151/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1246920767/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2096566621/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1955942653/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1593287687/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1923744243/10000000000) := imul_nn (1593287687/10000000000) (1923744243/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-161728719/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2282637413/10000000000) := imul_px (-161728719/625000000) (-2282637413/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (610708871/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1850106483/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (160510069/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (43272511/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7r : (6711444104088553171/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (134754277822142127/5120000000000000) := imul_nn (6711444104088553171/256000000000000000) (134754277822142127/5120000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (568241/524288) (622159/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2325/2048) (26959/524288) (by norm_num) hx7
  have hc7r : (1873623961/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2342609667/5000000000) := cos_encl2 _ (2325/2048) (isub (1873623961/5000000000) (2342609667/5000000000) (imul_nn (4213444813/10000000000) (4219022443/10000000000) pt64.1 hd7.1 (by norm_num)) (imul_px (-466196891/10000000000) (466196891/10000000000) pt64.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (552342767/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9283356301/10000000000) := sin_encl2 _ (2325/2048) (iadd (552342767/625000000) (9283356301/10000000000) (imul_nn (90544273/100000000) (9066413273/10000000000) pt64.2 hd7.1 (by norm_num)) (imul_px (-54235757/2500000000) (54235757/2500000000) pt64.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1873623961/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2342609667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (552342767/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9283356301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (122918513/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (130657571/1000000000) := imul_nn (122918513/1250000000) (130657571/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (579780387/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (12944333/50000000) := imul_nn (579780387/2500000000) (12944333/50000000) hp7 hs7 (by norm_num)
  have hS7 : (856545897/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1251697169/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (36032021/100000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (669788413/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp36 rp37 h1 h2
  have hx8r : (7171993877250529549/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (576005307045561379/20480000000000000) := imul_nn (7171993877250529549/256000000000000000) (576005307045561379/20480000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (94453/32768) (98059/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (47/16) (1803/32768) (by norm_num) hx8
  have hc8r : (-154749581/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1933221797/2000000000) := cos_encl2 _ (47/16) (isub (-154749581/156250000) (-1933221797/2000000000) (imul_py (-78339623/80000000) (-4888814647/5000000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-111520309/10000000000) (111520309/10000000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (371226789/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2565599317/10000000000) := sin_encl2 _ (47/16) (iadd (371226789/2500000000) (2565599317/10000000000) (imul_nn (404743837/2000000000) (253348411/1250000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-538812029/10000000000) (538812029/10000000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-154749581/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1933221797/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (371226789/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2565599317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-506042417/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-231407311/1000000000) := imul_px (-506042417/2000000000) (-231407311/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (35548779/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (65544507/1000000000) := imul_nn (35548779/1000000000) (65544507/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (895971503/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1346357783/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (395868989/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3006876187/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp67 rp68 h1 h2
  have hx9r : (1894556891807348629/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (608631207922379747/20480000000000000) := imul_nn (1894556891807348629/64000000000000000) (608631207922379747/20480000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4686827/1048576) (4808725/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9273/2048) (60949/1048576) (by norm_num) hx9
  have hc9r : (-1203247067/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1260626333/10000000000) := cos_encl2 _ (9273/2048) (isub (-1203247067/5000000000) (-1260626333/10000000000) (imul_py (-229388781/1250000000) (-1832010219/10000000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-285691943/5000000000) (285691943/5000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9936843213/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853451919/5000000000) := sin_encl2 _ (9273/2048) (iadd (-9936843213/10000000000) (-4853451919/5000000000) (imul_py (-9830176519/10000000000) (-2453392633/2500000000) pt66.2 hd9.1 (by norm_num)) (imul_nx (-53333347/5000000000) (53333347/5000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1203247067/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1260626333/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9936843213/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4853451919/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-569067073/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-278319973/10000000000) := imul_px (-569067073/10000000000) (-278319973/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2349779371/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-66971303/312500000) := imul_px (-2349779371/10000000000) (-66971303/312500000) hp9 hs9 (by norm_num)
  have hS9 : (32690443/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2414395593/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1608910519/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1935335339/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-414974243/5000000000) (-51078817/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (21676298359/10000000000) (52352332901/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-5121603657/10000000000) (-2504879757/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1965593277/1250000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (4974529551/1000000000) := iadd (1965593277/1250000000) (4974529551/1000000000) (iadd (20846349873/10000000000) (52250175267/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4404271011/10000000000) (32655643519/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-665271523/5000000000) (-502784537/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-21148014339/10000000000) (-602741727/312500000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (6048697703/2500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (6891775113/1250000000) := isub (6048697703/2500000000) (6891775113/1250000000) (isub (1226763887/2500000000) (6797237313/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (86974991/10000000000) (195616807/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-7945420969/2500000000) (-5774600601/2000000000) hT hi9 (by norm_num)
  have hY := iadd (-6338941777/2000000000) (-14338693099/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1539370891/2000000000) (-3749709323/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (66971303/1000000000) (807736659/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-4252295557/5000000000) (-4419422353/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1831725196839/10000000000) (-454293861389/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (42102050781/10000000000) (12680053711/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (25287811047/5000000000) (104237449631/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-5959065727/5000000000) (-9022813439/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (483218633/125000000) (2975457381/312500000) g1 g2 (by norm_num)
  have g3 := imul_px (-2886320421/10000000000) (-1171784163/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (389435543579/10000000000) (53801876011/1250000000) hw hi9 (by norm_num)
  have hZI := isub (-433301328509/10000000000) (-195303663871/5000000000) g3 g4 (by norm_num)
  have hPR2 : (30421379043/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (13294853391/2000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (22392452649/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (11153952389/2000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30421379043/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (22392452649/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (21/32) (11/16) (6925/512) (991833/4194304) (30421379043/10000000000) (22392452649/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (6925/512) ≤ t) (h4 : t ≤ (869/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6925/512) ≤ t ∧ t ≤ (869/64) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (96000884507423439/10240000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (301172449953682373/32000000000000000) := imul_nn (96000884507423439/10240000000000000) (301172449953682373/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (810523/262144) (820197/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3185/1024) (4837/262144) (by norm_num) hx2
  have hc2r : (-10000883941/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4993827651/5000000000) := cos_encl2 _ (3185/1024) (isub (-10000883941/10000000000) (-4993827651/5000000000) (imul_py (-9995120369/10000000000) (-4996709437/5000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-1440893/2500000000) (1440893/2500000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2557601/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (99357393/2000000000) := sin_encl2 _ (3185/1024) (iadd (2557601/200000000) (99357393/2000000000) (imul_nn (7807673/250000000) (62472019/2000000000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-18442687/1000000000) (18442687/1000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000883941/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4993827651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2557601/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (99357393/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1621193083/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3168710281/5000000000) := imul_px (-1621193083/2500000000) (-3168710281/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (40571567/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (322126563/10000000000) := imul_nn (40571567/5000000000) (322126563/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (878806917/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1831289719/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (40571567/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (322126563/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (152157801980404153/10240000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (954694078853360131/64000000000000000) := imul_nn (152157801980404153/10240000000000000) (954694078853360131/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1202081/524288) (1232479/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4755/2048) (15199/524288) (by norm_num) hx3
  have hc3r : (-1407096687/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6608773897/10000000000) := cos_encl2 _ (4755/2048) (isub (-1407096687/2000000000) (-6608773897/10000000000) (imul_py (-6823562311/10000000000) (-6820695021/10000000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-52980281/2500000000) (52980281/2500000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (28437251/40000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (750801183/1000000000) := sin_encl2 _ (4755/2048) (iadd (28437251/40000000) (750801183/1000000000) (imul_nn (3653563201/5000000000) (3655099089/5000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-49453413/2500000000) (49453413/2500000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1407096687/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6608773897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (28437251/40000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (750801183/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1770366851/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3213734031/10000000000) := imul_px (-1770366851/5000000000) (-3213734031/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1728568769/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (944635531/2500000000) := imul_nn (1728568769/5000000000) (944635531/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-12753017/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (448845407/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (110571271/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4100668687/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (192001769014975683/10240000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (60234489990697891/3200000000000000) := imul_nn (192001769014975683/10240000000000000) (60234489990697891/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3241945/524288) (3280423/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12739/2048) (19239/524288) (by norm_num) hx4
  have hc4r : (497518433/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003272201/10000000000) := cos_encl2 _ (12739/2048) (isub (497518433/500000000) (10003272201/10000000000) (imul_nn (4986730353/5000000000) (1996036031/2000000000) pt71.1 hd4.1 (by norm_num)) (imul_nx (-11546023/5000000000) (11546023/5000000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-995516063/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-52527473/2000000000) := sin_encl2 _ (12739/2048) (iadd (-995516063/10000000000) (-52527473/2000000000) (imul_py (-314644279/5000000000) (-62886487/1000000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-73245501/2000000000) (73245501/2000000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (497518433/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10003272201/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-995516063/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-52527473/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (6259753/15625000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (210292971/500000000) := imul_nn (6259753/15625000) (210292971/500000000) hp4 hc4 (by norm_num)
  have hi4 : (-418563099/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-52871851/5000000000) := imul_px (-418563099/10000000000) (-52871851/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1990367943/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4654704827/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3119717573/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (798984997/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (445814301743987259/20480000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (139860154590600631/6400000000000000) := imul_nn (445814301743987259/20480000000000000) (139860154590600631/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (765009/262144) (787375/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (379/128) (11183/262144) (by norm_num) hx5
  have hc5r : (-9913910439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-121895777/125000000) := cos_encl2 _ (379/128) (isub (-9913910439/10000000000) (-121895777/125000000) (imul_py (-4918630949/5000000000) (-9828310701/10000000000) pt72.1 hd5.1 (by norm_num)) (imul_px (-76648541/10000000000) (76648541/10000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (171931363/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (277049533/1250000000) := sin_encl2 _ (379/128) (iadd (171931363/1250000000) (277049533/1250000000) (imul_nn (1795106131/10000000000) (1796741037/10000000000) pt72.2 hd5.1 (by norm_num)) (imul_nx (-419655227/10000000000) (419655227/10000000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9913910439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-121895777/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (171931363/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (277049533/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1812837739/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-211962671/625000000) := imul_px (-1812837739/5000000000) (-211962671/625000000) hp5 hc5 (by norm_num)
  have hi5 : (478350037/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (810571533/10000000000) := imul_nn (478350037/10000000000) (810571533/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (44382551/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1263302091/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (359806761/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2402748259/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (496317372975912517/20480000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (311407795751990641/12800000000000000) := imul_nn (496317372975912517/20480000000000000) (311407795751990641/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5646255/1048576) (5745745/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11125/2048) (49745/1048576) (by norm_num) hx6
  have hc6r : (3113865709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6948633203/10000000000) := cos_encl2 _ (11125/2048) (isub (3113865709/5000000000) (6948633203/10000000000) (imul_nn (205764793/312500000) (1318378249/2000000000) pt73.1 hd6.1 (by norm_num)) (imul_nx (-178370979/5000000000) (178370979/5000000000) pt73.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3916247367/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1439717421/2000000000) := sin_encl2 _ (11125/2048) (iadd (-3916247367/5000000000) (-1439717421/2000000000) (imul_py (-7519771927/10000000000) (-938913739/1250000000) pt73.2 hd6.1 (by norm_num)) (imul_px (-312722807/10000000000) (312722807/10000000000) pt73.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3113865709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6948633203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3916247367/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1439717421/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1921621839/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (90701619/400000000) := imul_nn (1921621839/10000000000) (90701619/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-1277985059/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2221187983/10000000000) := imul_px (-1277985059/5000000000) (-2221187983/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2276682247/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1765421283/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (260524373/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (516861707/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (539017111288062983/20480000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (422748979882460319/16000000000000000) := imul_nn (539017111288062983/20480000000000000) (422748979882460319/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1244083/1048576) (1351757/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2535/2048) (53837/1048576) (by norm_num) hx7
  have hc7r : (2779295871/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (187702649/500000000) := cos_encl2 _ (2535/2048) (isub (2779295871/10000000000) (187702649/500000000) (imul_nn (652904037/2000000000) (1634414333/5000000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-242612157/5000000000) (242612157/5000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2317590207/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923695993/2000000000) := sin_encl2 _ (2535/2048) (iadd (2317590207/2500000000) (1923695993/2000000000) (imul_nn (4719096091/5000000000) (9450648611/10000000000) pt74.2 hd7.1 (by norm_num)) (imul_px (-83915677/5000000000) (83915677/5000000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2779295871/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (187702649/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2317590207/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1923695993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (775066509/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1112536657/10000000000) := imul_nn (775066509/10000000000) (1112536657/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (517047953/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2850495611/10000000000) := imul_nn (517047953/2000000000) (2850495611/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (762937189/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4643379223/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3627337257/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2717402073/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (576005307045055577/20480000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1807034699720551763/64000000000000000) := imul_nn (576005307045055577/20480000000000000) (1807034699720551763/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3137879/1048576) (3252905/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6241/2048) (57513/1048576) (by norm_num) hx8
  have hc8r : (-2501811019/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977810941/2000000000) := cos_encl2 _ (6241/2048) (isub (-2501811019/2500000000) (-1977810941/2000000000) (imul_py (-1244454621/1250000000) (-9940661813/10000000000) pt75.1 hd8.1 (by norm_num)) (imul_px (-12901777/2500000000) (12901777/2500000000) pt75.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (393431129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (297390667/2000000000) := sin_encl2 _ (6241/2048) (iadd (393431129/10000000000) (297390667/2000000000) (imul_nn (469742293/5000000000) (470449939/5000000000) pt75.2 hd8.1 (by norm_num)) (imul_nx (-546053457/10000000000) (546053457/10000000000) pt75.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2501811019/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1977810941/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (393431129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (297390667/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-170515343/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1263198923/5000000000) := imul_px (-170515343/625000000) (-1263198923/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (100511483/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (40538371/1000000000) := imul_nn (100511483/10000000000) (40538371/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (80875817/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2116981377/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (186392437/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (365011741/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (152157801980468417/5120000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1909388157705949459/64000000000000000) := imul_nn (152157801980468417/5120000000000000) (1909388157705949459/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4808325/1048576) (4929915/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4755/1024) (60795/1048576) (by norm_num) hx9
  have hc9r : (-1266212761/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-108230167/10000000000) := cos_encl2 _ (4755/1024) (isub (-1266212761/10000000000) (-108230167/10000000000) (imul_py (-343899739/5000000000) (-13732869/200000000) pt76.1 hd9.1 (by norm_num)) (imul_nx (-578413283/10000000000) (578413283/10000000000) pt76.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5008098113/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479918269/2500000000) := sin_encl2 _ (4755/1024) (iadd (-5008098113/5000000000) (-2479918269/2500000000) (imul_py (-4988159277/5000000000) (-2489887687/2500000000) pt76.2 hd9.1 (by norm_num)) (imul_nx (-4984709/1250000000) (4984709/1250000000) pt76.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1266212761/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-108230167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5008098113/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2479918269/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-320704763/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-6398327/2500000000) := imul_px (-320704763/10000000000) (-6398327/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2536889483/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-293214521/1250000000) := imul_px (-2536889483/10000000000) (-293214521/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (559701/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2091388069/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1190959257/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (436808961/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp78 rp79 h1 h2
  have hx10r : (63781607075909147/2048000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1000473222906300561/32000000000000000) := imul_nn (63781607075909147/2048000000000000) (1000473222906300561/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6302493/1048576) (6429923/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (6217/1024) (63715/1048576) (by norm_num) hx10
  have hc10r : (2407624177/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (396165303/400000000) := cos_encl2 _ (6217/1024) (isub (2407624177/2500000000) (396165303/400000000) (imul_nn (4879145313/5000000000) (9776338657/10000000000) pt77.1 hd10.1 (by norm_num)) (imul_nx (-63896959/5000000000) (63896959/5000000000) pt77.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-674296069/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1505215327/10000000000) := sin_encl2 _ (6217/1024) (iadd (-674296069/2500000000) (-1505215327/10000000000) (imul_py (-2103141099/10000000000) (-262407313/1250000000) pt77.2 hd10.1 (by norm_num)) (imul_px (-594043177/10000000000) (594043177/10000000000) pt77.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2407624177/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (396165303/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-674296069/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1505215327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2125193133/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (587160301/2500000000) := imul_nn (2125193133/10000000000) (587160301/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-639603527/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-332160777/10000000000) := imul_px (-639603527/10000000000) (-332160777/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1063995819/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4440029273/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (55135573/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3162310911/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11r : (332108495282444609/10240000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2083770992062559547/64000000000000000) := imul_nn (332108495282444609/10240000000000000) (2083770992062559547/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1065539/1048576) (1198525/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2211/2048) (66493/1048576) (by norm_num) hx11
  have hc11r : (4148266603/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5276050977/10000000000) := cos_encl2 _ (2211/2048) (isub (4148266603/10000000000) (5276050977/10000000000) (imul_nn (4707416929/10000000000) (4716900651/10000000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-279575163/5000000000) (279575163/5000000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8500804289/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9116755393/10000000000) := sin_encl2 _ (2211/2048) (iadd (8500804289/10000000000) (9116755393/10000000000) (imul_nn (8799915537/10000000000) (1763528829/2000000000) pt80.2 hd11.1 (by norm_num)) (imul_px (-18694453/625000000) (18694453/625000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (4148266603/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (5276050977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8500804289/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9116755393/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (429954373/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (589398253/5000000000) := imul_nn (429954373/5000000000) (589398253/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (881080781/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (509225529/2500000000) := imul_nn (881080781/5000000000) (509225529/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (93371887/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5618825779/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (578379323/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5199213027/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-526764917/2500000000) (-1027090757/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (31291225091/10000000000) (70595564383/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (4729498103/5000000000) (6483380783/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (38643161629/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (10316904399/1250000000) := iadd (38643161629/10000000000) (10316904399/1250000000) (iadd (29184165423/10000000000) (34784236813/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20206259921/5000000000) (76293118781/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-974852443/5000000000) (-795271569/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (9691888591/5000000000) (5601480819/2500000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3760373627/2000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (11771809297/2000000000) := isub (3760373627/2000000000) (11771809297/2000000000) (isub (41207791411/10000000000) (78242823667/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-44204869/1000000000) (-295593631/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (2383392347/1000000000) (3457163943/1250000000) hT hi11 (by norm_num)
  have hY := iadd (1169593739/500000000) (27361717913/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11630601691/10000000000) (16005846309/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-381919147/5000000000) (-151435759/2500000000) hM hi11 (by norm_num)
  have hYI := isub (12236344727/10000000000) (16769684603/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1846115722657/10000000000) (-28617349267/156250000) hm hsq (by norm_num)
  have hwi := imul_nn (16906738281/5000000000) (4345/1024) hT h2s (by norm_num)
  have g1 := imul_py (-108809738177/5000000000) (-1574931771/100000000) hw hr11 (by norm_num)
  have g2 := imul_nn (5958480867/10000000000) (4321454929/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-211660995487/10000000000) (-74425133621/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1453825211/5000000000) (1250456743/2500000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-376035702187/10000000000) (-322741714461/10000000000) hw hi11 (by norm_num)
  have hZI := isub (325649364883/10000000000) (381037529159/10000000000) g3 g4 (by norm_num)
  have hPR2 : (23358810281/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (69711644263/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3221016619/2500000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (55627522071/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23358810281/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3221016619/2500000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (5/8) (21/32) (869/64) (3748433/16777216) (23358810281/10000000000) (3221016619/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (6925/512) ≤ t) (h4 : t ≤ (869/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6925/512) ≤ t ∧ t ≤ (869/64) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2r : (96000884507423439/10240000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (301172449953682373/32000000000000000) := imul_nn (96000884507423439/10240000000000000) (301172449953682373/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (810523/262144) (820197/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3185/1024) (4837/262144) (by norm_num) hx2
  have hc2r : (-10000883941/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4993827651/5000000000) := cos_encl2 _ (3185/1024) (isub (-10000883941/10000000000) (-4993827651/5000000000) (imul_py (-9995120369/10000000000) (-4996709437/5000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-1440893/2500000000) (1440893/2500000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2557601/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (99357393/2000000000) := sin_encl2 _ (3185/1024) (iadd (2557601/200000000) (99357393/2000000000) (imul_nn (7807673/250000000) (62472019/2000000000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-18442687/1000000000) (18442687/1000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000883941/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4993827651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2557601/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (99357393/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6345817451/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1240324493/2000000000) := imul_px (-6345817451/10000000000) (-1240324493/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (79404401/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (78806019/2500000000) := imul_nn (79404401/10000000000) (78806019/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3654182549/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (759675507/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (79404401/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (78806019/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3r : (152157801980404153/10240000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (954694078853360131/64000000000000000) := imul_nn (152157801980404153/10240000000000000) (954694078853360131/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1202081/524288) (1232479/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4755/2048) (15199/524288) (by norm_num) hx3
  have hc3r : (-1407096687/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6608773897/10000000000) := cos_encl2 _ (4755/2048) (isub (-1407096687/2000000000) (-6608773897/10000000000) (imul_py (-6823562311/10000000000) (-6820695021/10000000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-52980281/2500000000) (52980281/2500000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (28437251/40000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (750801183/1000000000) := sin_encl2 _ (4755/2048) (iadd (28437251/40000000) (750801183/1000000000) (imul_nn (3653563201/5000000000) (3655099089/5000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-49453413/2500000000) (49453413/2500000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1407096687/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6608773897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (28437251/40000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (750801183/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3421237699/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-621054771/2000000000) := imul_px (-3421237699/10000000000) (-621054771/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (3340462747/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3651020339/10000000000) := imul_nn (3340462747/10000000000) (3651020339/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4658897/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2165949/31250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (854966787/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (793248883/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4r : (192001769014975683/10240000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (60234489990697891/3200000000000000) := imul_nn (192001769014975683/10240000000000000) (60234489990697891/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3241945/524288) (3280423/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12739/2048) (19239/524288) (by norm_num) hx4
  have hc4r : (497518433/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003272201/10000000000) := cos_encl2 _ (12739/2048) (isub (497518433/500000000) (10003272201/10000000000) (imul_nn (4986730353/5000000000) (1996036031/2000000000) pt71.1 hd4.1 (by norm_num)) (imul_nx (-11546023/5000000000) (11546023/5000000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-995516063/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-52527473/2000000000) := sin_encl2 _ (12739/2048) (iadd (-995516063/10000000000) (-52527473/2000000000) (imul_py (-314644279/5000000000) (-62886487/1000000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-73245501/2000000000) (73245501/2000000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (497518433/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10003272201/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-995516063/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-52527473/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3836390359/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4027545057/10000000000) := imul_nn (3836390359/10000000000) (4027545057/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-16032697/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-20252103/2000000000) := imul_px (-16032697/400000000) (-20252103/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (4069335209/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4720648737/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3019049723/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (38649839/100000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5r : (445814301743987259/20480000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (139860154590600631/6400000000000000) := imul_nn (445814301743987259/20480000000000000) (139860154590600631/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (765009/262144) (787375/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (379/128) (11183/262144) (by norm_num) hx5
  have hc5r : (-9913910439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-121895777/125000000) := cos_encl2 _ (379/128) (isub (-9913910439/10000000000) (-121895777/125000000) (imul_py (-4918630949/5000000000) (-9828310701/10000000000) pt72.1 hd5.1 (by norm_num)) (imul_px (-76648541/10000000000) (76648541/10000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (171931363/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (277049533/1250000000) := sin_encl2 _ (379/128) (iadd (171931363/1250000000) (277049533/1250000000) (imul_nn (1795106131/10000000000) (1796741037/10000000000) pt72.2 hd5.1 (by norm_num)) (imul_nx (-419655227/10000000000) (419655227/10000000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9913910439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-121895777/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (171931363/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (277049533/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3447831893/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1612525591/5000000000) := imul_px (-3447831893/10000000000) (-1612525591/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (454886509/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (38540603/500000000) := imul_nn (454886509/10000000000) (38540603/500000000) hp5 hs5 (by norm_num)
  have hS5 : (155375829/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (299119511/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (434242029/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (115894899/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6r : (496317372975912517/20480000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (311407795751990641/12800000000000000) := imul_nn (496317372975912517/20480000000000000) (311407795751990641/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5646255/1048576) (5745745/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11125/2048) (49745/1048576) (by norm_num) hx6
  have hc6r : (3113865709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6948633203/10000000000) := cos_encl2 _ (11125/2048) (isub (3113865709/5000000000) (6948633203/10000000000) (imul_nn (205764793/312500000) (1318378249/2000000000) pt73.1 hd6.1 (by norm_num)) (imul_nx (-178370979/5000000000) (178370979/5000000000) pt73.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3916247367/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1439717421/2000000000) := sin_encl2 _ (11125/2048) (iadd (-3916247367/5000000000) (-1439717421/2000000000) (imul_py (-7519771927/10000000000) (-938913739/1250000000) pt73.2 hd6.1 (by norm_num)) (imul_px (-312722807/10000000000) (312722807/10000000000) pt73.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3113865709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6948633203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3916247367/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1439717421/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1816982301/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2144064559/10000000000) := imul_nn (1816982301/10000000000) (2144064559/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-604197037/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2100235943/10000000000) := imul_px (-604197037/2500000000) (-2100235943/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2438485617/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1819831057/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (264287021/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2535560017/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7r : (539017111288062983/20480000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (422748979882460319/16000000000000000) := imul_nn (539017111288062983/20480000000000000) (422748979882460319/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1244083/1048576) (1351757/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2535/2048) (53837/1048576) (by norm_num) hx7
  have hc7r : (2779295871/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (187702649/500000000) := cos_encl2 _ (2535/2048) (isub (2779295871/10000000000) (187702649/500000000) (imul_nn (652904037/2000000000) (1634414333/5000000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-242612157/5000000000) (242612157/5000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2317590207/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923695993/2000000000) := sin_encl2 _ (2535/2048) (iadd (2317590207/2500000000) (1923695993/2000000000) (imul_nn (4719096091/5000000000) (9450648611/10000000000) pt74.2 hd7.1 (by norm_num)) (imul_px (-83915677/5000000000) (83915677/5000000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2779295871/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (187702649/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2317590207/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1923695993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (729339339/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1046899641/10000000000) := imul_nn (729339339/10000000000) (1046899641/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (304089559/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2682323151/10000000000) := imul_nn (304089559/1250000000) (2682323151/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (791956239/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (937312351/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (872466139/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (163058849/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp36 rp37 h1 h2
  have hx8r : (576005307045055577/20480000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1807034699720551763/64000000000000000) := imul_nn (576005307045055577/20480000000000000) (1807034699720551763/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3137879/1048576) (3252905/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6241/2048) (57513/1048576) (by norm_num) hx8
  have hc8r : (-2501811019/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977810941/2000000000) := cos_encl2 _ (6241/2048) (isub (-2501811019/2500000000) (-1977810941/2000000000) (imul_py (-1244454621/1250000000) (-9940661813/10000000000) pt75.1 hd8.1 (by norm_num)) (imul_px (-12901777/2500000000) (12901777/2500000000) pt75.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (393431129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (297390667/2000000000) := sin_encl2 _ (6241/2048) (iadd (393431129/10000000000) (297390667/2000000000) (imul_nn (469742293/5000000000) (470449939/5000000000) pt75.2 hd8.1 (by norm_num)) (imul_nx (-546053457/10000000000) (546053457/10000000000) pt75.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2501811019/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1977810941/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (393431129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (297390667/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2556595159/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-591861617/2500000000) := imul_px (-2556595159/10000000000) (-591861617/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (94187681/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (379878583/10000000000) := imul_nn (94187681/10000000000) (379878583/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (611229797/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2319115287/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3584052237/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5597761751/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp67 rp68 h1 h2
  have hx9r : (152157801980468417/5120000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1909388157705949459/64000000000000000) := imul_nn (152157801980468417/5120000000000000) (1909388157705949459/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4808325/1048576) (4929915/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4755/1024) (60795/1048576) (by norm_num) hx9
  have hc9r : (-1266212761/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-108230167/10000000000) := cos_encl2 _ (4755/1024) (isub (-1266212761/10000000000) (-108230167/10000000000) (imul_py (-343899739/5000000000) (-13732869/200000000) pt76.1 hd9.1 (by norm_num)) (imul_nx (-578413283/10000000000) (578413283/10000000000) pt76.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5008098113/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479918269/2500000000) := sin_encl2 _ (4755/1024) (iadd (-5008098113/5000000000) (-2479918269/2500000000) (imul_py (-4988159277/5000000000) (-2489887687/2500000000) pt76.2 hd9.1 (by norm_num)) (imul_nx (-4984709/1250000000) (4984709/1250000000) pt76.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1266212761/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-108230167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5008098113/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2479918269/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-299423123/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-23894961/10000000000) := imul_px (-299423123/10000000000) (-23894961/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2368544091/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2190056701/10000000000) := imul_px (-2368544091/10000000000) (-2190056701/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (155903337/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1147610163/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (607754073/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (68154101/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-197245497/2500000000) (-19487917/2000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (8220111241/5000000000) (46270245133/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-2694808107/10000000000) (-215054649/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (12956432387/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (45957750899/10000000000) := iadd (12956432387/10000000000) (45957750899/10000000000) (iadd (7825620247/5000000000) (11543201387/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (843461413/2000000000) (31164788489/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1171398611/10000000000) (-75969259/2000000000) hM hI9 (by norm_num)
  have f3 := icmul (-21316896819/10000000000) (-19710510309/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (24307663669/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (53653083919/10000000000) := isub (24307663669/10000000000) (53653083919/10000000000) (isub (57464417/125000000) (323361871/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (298687/400000000) (102926699/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-4020048467/1250000000) (-29621372371/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-32152920561/10000000000) (-3689805709/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-254100287/625000000) (-323188681/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (684392719/10000000000) (101773379/1250000000) hM hi9 (by norm_num)
  have hYI := isub (-609973953/1250000000) (-5037907/50000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1846018066407/10000000000) (-915706348419/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (42266845703/10000000000) (2607/512) hT h2s (by norm_num)
  have g1 := imul_nx (547019187/1250000000) (3454628091/625000000) hw hr9 (by norm_num)
  have g2 := imul_px (-12060145401/10000000000) (-4628339433/5000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-1536798381/2000000000) (4601737059/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-762300861/5000000000) (-50498231/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (4010897649/100000000) (437237518307/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-438762120029/10000000000) (-200595380681/5000000000) g3 g4 (by norm_num)
  have hPR2 : (27644507149/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (12492059589/2000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10374421073/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (2618912523/500000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (27644507149/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10374421073/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (21/32) (11/16) (869/64) (991833/4194304) (27644507149/10000000000) (10374421073/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3449/256) ≤ t) (h4 : t ≤ (6925/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3449/256) ≤ t ∧ t ≤ (6925/512) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2r : (1195332312874019643/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (96000884507675509/10240000000000000) := imul_nn (1195332312874019643/128000000000000000) (96000884507675509/10240000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (800941/262144) (810579/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6295/2048) (4819/262144) (by norm_num) hx2
  have hc2r : (-4994724003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9962831113/10000000000) := cos_encl2 _ (6295/2048) (isub (-4994724003/5000000000) (-9962831113/10000000000) (imul_py (-1995396491/2000000000) (-1246912083/1250000000) pt59.1 hd2.1 (by norm_num)) (imul_px (-12465551/10000000000) (12465551/10000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (247289693/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (34460329/400000000) := sin_encl2 _ (6295/2048) (iadd (247289693/5000000000) (34460329/400000000) (imul_nn (169496629/2500000000) (135620219/2000000000) pt59.2 hd2.1 (by norm_num)) (imul_nx (-18340713/1000000000) (18340713/1000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4994724003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9962831113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (247289693/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (34460329/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-775342323/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1184786689/2000000000) := imul_px (-775342323/1250000000) (-1184786689/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (147039297/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (106987099/2000000000) := imul_nn (147039297/5000000000) (106987099/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (474657677/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (815213311/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (147039297/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (106987099/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp42 rp43 h1 h2
  have hx3r : (1894556891806548461/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (304315603961312723/20480000000000000) := imul_nn (1894556891806548461/128000000000000000) (304315603961312723/20480000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (292887/131072) (300521/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1159/512) (3817/131072) (by norm_num) hx3
  have hc3r : (-6611586691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6160750871/10000000000) := cos_encl2 _ (1159/512) (isub (-6611586691/10000000000) (-6160750871/10000000000) (imul_py (-3193761513/5000000000) (-798101817/1250000000) pt60.1 hd3.1 (by norm_num)) (imul_px (-44812733/2000000000) (44812733/2000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (234526507/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7880137963/10000000000) := sin_encl2 _ (1159/512) (iadd (234526507/312500000) (7880137963/10000000000) (imul_nn (7690861831/10000000000) (1923531089/2500000000) pt60.2 hd3.1 (by norm_num)) (imul_nx (-186013607/10000000000) (186013607/10000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6611586691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6160750871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (234526507/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7880137963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3106597477/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-540533437/2000000000) := imul_px (-3106597477/10000000000) (-540533437/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (205769429/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (185132691/500000000) := imul_nn (205769429/625000000) (185132691/500000000) hp3 hs3 (by norm_num)
  have hS3 : (690663939/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (137339937/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1793194729/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (847517863/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp45 rp46 h1 h2
  have hx4r : (2390664625749643071/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (19200176901522803/1024000000000000) := imul_nn (2390664625749643071/128000000000000000) (19200176901522803/1024000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (800941/131072) (810579/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (6295/1024) (4819/131072) (by norm_num) hx4
  have hc4r : (615724487/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9957783213/10000000000) := cos_encl2 _ (6295/1024) (isub (615724487/625000000) (9957783213/10000000000) (imul_nn (9901339223/10000000000) (4954017891/5000000000) pt61.1 hd4.1 (by norm_num)) (imul_nx (-49747431/10000000000) (49747431/10000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-429339977/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493943337/5000000000) := sin_encl2 _ (6295/1024) (iadd (-429339977/2500000000) (-493943337/5000000000) (imul_py (-676540273/5000000000) (-338041509/2500000000) pt61.2 hd4.1 (by norm_num)) (imul_px (-182139681/5000000000) (182139681/5000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (615724487/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9957783213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-429339977/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-493943337/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3483062153/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (959813007/2500000000) := imul_nn (3483062153/10000000000) (959813007/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-82766633/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-349270529/10000000000) := imul_px (-82766633/1250000000) (-349270529/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1043431523/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2606325699/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1462128197/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1944159393/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp48 rp49 h1 h2
  have hx5r : (5550951359981992983/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (44581430174449223/2048000000000000) := imul_nn (5550951359981992983/256000000000000000) (44581430174449223/2048000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1485751/524288) (1530441/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5891/2048) (22345/524288) (by norm_num) hx5
  have hc5r : (-9762267713/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47650739/50000000) := cos_encl2 _ (5891/2048) (isub (-9762267713/10000000000) (-47650739/50000000) (imul_py (-1930118037/2000000000) (-602614083/625000000) pt62.1 hd5.1 (by norm_num)) (imul_px (-13959691/1250000000) (13959691/1250000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1103320501/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3031631453/10000000000) := sin_encl2 _ (5891/2048) (iadd (1103320501/5000000000) (3031631453/10000000000) (imul_nn (2617946311/10000000000) (10235649/39062500) pt62.2 hd5.1 (by norm_num)) (imul_nx (-411305309/10000000000) (411305309/10000000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9762267713/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-47650739/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1103320501/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3031631453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-161428077/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-712544333/2500000000) := imul_px (-161428077/500000000) (-712544333/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (131987841/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (501308149/5000000000) := imul_nn (131987841/2000000000) (501308149/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (118145569/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1181237033/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3584195599/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1222733771/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp51 rp52 h1 h2
  have hx6r : (6179778409364340329/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (99263474595283553/4096000000000000) := imul_nn (6179778409364340329/256000000000000000) (99263474595283553/4096000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2773541/524288) (2823131/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10931/2048) (24795/524288) (by norm_num) hx6
  have hc6r : (54610151/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246920767/2000000000) := cos_encl2 _ (10931/2048) (isub (54610151/100000000) (1246920767/2000000000) (imul_nn (2922268917/5000000000) (5851081101/10000000000) pt63.1 hd6.1 (by norm_num)) (imul_nx (-191761367/5000000000) (191761367/5000000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2096566621/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1955942653/2500000000) := sin_encl2 _ (10931/2048) (iadd (-2096566621/2500000000) (-1955942653/2500000000) (imul_py (-4054776503/5000000000) (-810048409/1000000000) pt63.2 hd6.1 (by norm_num)) (imul_px (-138356739/5000000000) (138356739/5000000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (54610151/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1246920767/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2096566621/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1955942653/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (712245441/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (909494617/5000000000) := imul_nn (712245441/5000000000) (909494617/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2446751847/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2040809209/10000000000) := imul_px (-2446751847/10000000000) (-2040809209/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1184827717/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (41814633/100000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (142180469/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22801007/80000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp54 rp55 h1 h2
  have hx7r : (6711444104088553171/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (134754277822142127/5120000000000000) := imul_nn (6711444104088553171/256000000000000000) (134754277822142127/5120000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (568241/524288) (622159/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2325/2048) (26959/524288) (by norm_num) hx7
  have hc7r : (1873623961/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2342609667/5000000000) := cos_encl2 _ (2325/2048) (isub (1873623961/5000000000) (2342609667/5000000000) (imul_nn (4213444813/10000000000) (4219022443/10000000000) pt64.1 hd7.1 (by norm_num)) (imul_px (-466196891/10000000000) (466196891/10000000000) pt64.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (552342767/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9283356301/10000000000) := sin_encl2 _ (2325/2048) (iadd (552342767/625000000) (9283356301/10000000000) (imul_nn (90544273/100000000) (9066413273/10000000000) pt64.2 hd7.1 (by norm_num)) (imul_px (-54235757/2500000000) (54235757/2500000000) pt64.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1873623961/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2342609667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (552342767/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9283356301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (870740253/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (38421587/312500000) := imul_nn (870740253/10000000000) (38421587/312500000) hp7 hc7 (by norm_num)
  have hi7 : (2053547951/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (487225899/2000000000) := imul_nn (2053547951/10000000000) (487225899/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (3240395687/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1352738521/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3190991703/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (528625537/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8r : (7171993877250529549/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (576005307045561379/20480000000000000) := imul_nn (7171993877250529549/256000000000000000) (576005307045561379/20480000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (94453/32768) (98059/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (47/16) (1803/32768) (by norm_num) hx8
  have hc8r : (-154749581/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1933221797/2000000000) := cos_encl2 _ (47/16) (isub (-154749581/156250000) (-1933221797/2000000000) (imul_py (-78339623/80000000) (-4888814647/5000000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-111520309/10000000000) (111520309/10000000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (371226789/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2565599317/10000000000) := sin_encl2 _ (47/16) (iadd (371226789/2500000000) (2565599317/10000000000) (imul_nn (404743837/2000000000) (253348411/1250000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-538812029/10000000000) (538812029/10000000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-154749581/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1933221797/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (371226789/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2565599317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-474204183/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-254005979/1250000000) := imul_px (-474204183/2000000000) (-254005979/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (312163081/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (614206999/10000000000) := imul_nn (312163081/10000000000) (614206999/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (217343693/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (844726563/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (109473587/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5900462369/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp83 rp84 h1 h2
  have hx9r : (1894556891807348629/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (608631207922379747/20480000000000000) := imul_nn (1894556891807348629/64000000000000000) (608631207922379747/20480000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4686827/1048576) (4808725/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9273/2048) (60949/1048576) (by norm_num) hx9
  have hc9r : (-1203247067/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1260626333/10000000000) := cos_encl2 _ (9273/2048) (isub (-1203247067/5000000000) (-1260626333/10000000000) (imul_py (-229388781/1250000000) (-1832010219/10000000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-285691943/5000000000) (285691943/5000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9936843213/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853451919/5000000000) := sin_encl2 _ (9273/2048) (iadd (-9936843213/10000000000) (-4853451919/5000000000) (imul_py (-9830176519/10000000000) (-2453392633/2500000000) pt66.2 hd9.1 (by norm_num)) (imul_nx (-53333347/5000000000) (53333347/5000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1203247067/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1260626333/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9936843213/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4853451919/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-531304377/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-121303723/5000000000) := imul_px (-531304377/10000000000) (-121303723/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2193850471/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-934046469/5000000000) := imul_px (-2193850471/10000000000) (-934046469/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (67614079/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1568149403/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1309304313/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (4032369431/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-980093377/10000000000) (-42258799/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (3527961387/2000000000) (54539371699/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-4781739393/10000000000) (-1091733507/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (2375594833/2000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (52271387087/10000000000) := iadd (2375594833/2000000000) (52271387087/10000000000) (iadd (8329856779/5000000000) (54454854101/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (227735311/500000000) (10604916617/2500000000) hT hS9 (by norm_num)
  have f2 := imul_py (-157514431/1250000000) (-163663039/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (-19744654239/10000000000) (-8406418221/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (1084743437/500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (12684887231/2000000000) := isub (1084743437/500000000) (12684887231/2000000000) (isub (2441016149/5000000000) (10919945479/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (60651861/10000000000) (83016309/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-14836342297/5000000000) (-6292043499/2500000000) hT hi9 (by norm_num)
  have hY := iadd (-29612032733/10000000000) (-12501070689/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-179652481/250000000) (-3268566723/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (233511617/5000000000) (685578273/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-7871677513/10000000000) (-3735589957/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1831705665589/10000000000) (-908421707153/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (50522460937/10000000000) (6925/1024) hT h2s (by norm_num)
  have g1 := imul_nx (11019493513/2500000000) (97319323751/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-14836342297/10000000000) (-294939539/312500000) hwi hi9 (by norm_num)
  have hZ := iadd (5848326351/2000000000) (87881258503/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-179652481/500000000) (-1225712521/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (339403235171/10000000000) (401848833719/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-405441883339/10000000000) (-85157236923/2500000000) g3 g4 (by norm_num)
  have hPR2 : (24649800703/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (67891118811/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3961714441/2000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (2568252127/400000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (24649800703/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3961714441/2000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (11/16) (3/4) (6925/512) (14469/65536) (24649800703/10000000000) (3961714441/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (6925/512) ≤ t) (h4 : t ≤ (869/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6925/512) ≤ t ∧ t ≤ (869/64) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp85 rp86 h1 h2
  have hx2r : (96000884507423439/10240000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (301172449953682373/32000000000000000) := imul_nn (96000884507423439/10240000000000000) (301172449953682373/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (810523/262144) (820197/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3185/1024) (4837/262144) (by norm_num) hx2
  have hc2r : (-10000883941/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4993827651/5000000000) := cos_encl2 _ (3185/1024) (isub (-10000883941/10000000000) (-4993827651/5000000000) (imul_py (-9995120369/10000000000) (-4996709437/5000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-1440893/2500000000) (1440893/2500000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2557601/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (99357393/2000000000) := sin_encl2 _ (3185/1024) (iadd (2557601/200000000) (99357393/2000000000) (imul_nn (7807673/250000000) (62472019/2000000000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-18442687/1000000000) (18442687/1000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000883941/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4993827651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2557601/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (99357393/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6209839489/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3034367123/5000000000) := imul_px (-6209839489/10000000000) (-3034367123/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3108117/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (61693893/2000000000) := imul_nn (3108117/400000000) (61693893/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3790160511/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1965632877/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3108117/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (61693893/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp87 rp88 h1 h2
  have hx3r : (152157801980404153/10240000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (954694078853360131/64000000000000000) := imul_nn (152157801980404153/10240000000000000) (954694078853360131/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1202081/524288) (1232479/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4755/2048) (15199/524288) (by norm_num) hx3
  have hc3r : (-1407096687/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6608773897/10000000000) := cos_encl2 _ (4755/2048) (isub (-1407096687/2000000000) (-6608773897/10000000000) (imul_py (-6823562311/10000000000) (-6820695021/10000000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-52980281/2500000000) (52980281/2500000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (28437251/40000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (750801183/1000000000) := sin_encl2 _ (4755/2048) (iadd (28437251/40000000) (750801183/1000000000) (imul_nn (3653563201/5000000000) (3655099089/5000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-49453413/2500000000) (49453413/2500000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1407096687/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6608773897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (28437251/40000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (750801183/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3305774561/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-750118481/2500000000) := imul_px (-3305774561/10000000000) (-750118481/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (3227725423/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3527802281/10000000000) := imul_nn (3227725423/10000000000) (3527802281/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9687719/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (93079183/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (826357087/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1918135873/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp89 rp90 h1 h2
  have hx4r : (192001769014975683/10240000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (60234489990697891/3200000000000000) := imul_nn (192001769014975683/10240000000000000) (60234489990697891/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3241945/524288) (3280423/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12739/2048) (19239/524288) (by norm_num) hx4
  have hc4r : (497518433/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003272201/10000000000) := cos_encl2 _ (12739/2048) (isub (497518433/500000000) (10003272201/10000000000) (imul_nn (4986730353/5000000000) (1996036031/2000000000) pt71.1 hd4.1 (by norm_num)) (imul_nx (-11546023/5000000000) (11546023/5000000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-995516063/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-52527473/2000000000) := sin_encl2 _ (12739/2048) (iadd (-995516063/10000000000) (-52527473/2000000000) (imul_py (-314644279/5000000000) (-62886487/1000000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-73245501/2000000000) (73245501/2000000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (497518433/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10003272201/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-995516063/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-52527473/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1836869741/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3856790439/10000000000) := imul_nn (1836869741/5000000000) (3856790439/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-383824089/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-96967387/10000000000) := imul_px (-383824089/10000000000) (-96967387/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (519765679/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4787582269/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2921604259/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3739304359/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp91 rp92 h1 h2
  have hx5r : (445814301743987259/20480000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (139860154590600631/6400000000000000) := imul_nn (445814301743987259/20480000000000000) (139860154590600631/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (765009/262144) (787375/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (379/128) (11183/262144) (by norm_num) hx5
  have hc5r : (-9913910439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-121895777/125000000) := cos_encl2 _ (379/128) (isub (-9913910439/10000000000) (-121895777/125000000) (imul_py (-4918630949/5000000000) (-9828310701/10000000000) pt72.1 hd5.1 (by norm_num)) (imul_px (-76648541/10000000000) (76648541/10000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (171931363/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (277049533/1250000000) := sin_encl2 _ (379/128) (iadd (171931363/1250000000) (277049533/1250000000) (imul_nn (1795106131/10000000000) (1796741037/10000000000) pt72.2 hd5.1 (by norm_num)) (imul_nx (-419655227/10000000000) (419655227/10000000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9913910439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-121895777/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (171931363/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (277049533/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-163935629/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1533429277/5000000000) := imul_px (-163935629/500000000) (-1533429277/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (432573781/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (366501511/5000000000) := imul_nn (432573781/10000000000) (366501511/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (219853213/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (344144743/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (83854451/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4472307381/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp93 rp94 h1 h2
  have hx6r : (496317372975912517/20480000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (311407795751990641/12800000000000000) := imul_nn (496317372975912517/20480000000000000) (311407795751990641/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5646255/1048576) (5745745/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11125/2048) (49745/1048576) (by norm_num) hx6
  have hc6r : (3113865709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6948633203/10000000000) := cos_encl2 _ (11125/2048) (isub (3113865709/5000000000) (6948633203/10000000000) (imul_nn (205764793/312500000) (1318378249/2000000000) pt73.1 hd6.1 (by norm_num)) (imul_nx (-178370979/5000000000) (178370979/5000000000) pt73.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3916247367/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1439717421/2000000000) := sin_encl2 _ (11125/2048) (iadd (-3916247367/5000000000) (-1439717421/2000000000) (imul_py (-7519771927/10000000000) (-938913739/1250000000) pt73.2 hd6.1 (by norm_num)) (imul_px (-312722807/10000000000) (312722807/10000000000) pt73.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3113865709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6948633203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3916247367/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1439717421/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (171804071/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (506828073/2500000000) := imul_nn (171804071/1000000000) (506828073/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-2285185069/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-397174023/2000000000) := imul_px (-2285185069/10000000000) (-397174023/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1298726781/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3748036007/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1068992971/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1243218633/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp95 rp96 h1 h2
  have hx7r : (539017111288062983/20480000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (422748979882460319/16000000000000000) := imul_nn (539017111288062983/20480000000000000) (422748979882460319/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1244083/1048576) (1351757/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2535/2048) (53837/1048576) (by norm_num) hx7
  have hc7r : (2779295871/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (187702649/500000000) := cos_encl2 _ (2535/2048) (isub (2779295871/10000000000) (187702649/500000000) (imul_nn (652904037/2000000000) (1634414333/5000000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-242612157/5000000000) (242612157/5000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2317590207/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923695993/2000000000) := sin_encl2 _ (2535/2048) (iadd (2317590207/2500000000) (1923695993/2000000000) (imul_nn (4719096091/5000000000) (9450648611/10000000000) pt74.2 hd7.1 (by norm_num)) (imul_px (-83915677/5000000000) (83915677/5000000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2779295871/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (187702649/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2317590207/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1923695993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (343154963/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (492567499/5000000000) := imul_nn (343154963/5000000000) (492567499/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1144595781/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2524072327/10000000000) := imul_nn (1144595781/5000000000) (2524072327/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (102617609/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (946634201/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3358184533/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5010509593/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp97 rp98 h1 h2
  have hx8r : (576005307045055577/20480000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1807034699720551763/64000000000000000) := imul_nn (576005307045055577/20480000000000000) (1807034699720551763/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3137879/1048576) (3252905/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6241/2048) (57513/1048576) (by norm_num) hx8
  have hc8r : (-2501811019/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977810941/2000000000) := cos_encl2 _ (6241/2048) (isub (-2501811019/2500000000) (-1977810941/2000000000) (imul_py (-1244454621/1250000000) (-9940661813/10000000000) pt75.1 hd8.1 (by norm_num)) (imul_px (-12901777/2500000000) (12901777/2500000000) pt75.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (393431129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (297390667/2000000000) := sin_encl2 _ (6241/2048) (iadd (393431129/10000000000) (297390667/2000000000) (imul_nn (469742293/5000000000) (470449939/5000000000) pt75.2 hd8.1 (by norm_num)) (imul_nx (-546053457/10000000000) (546053457/10000000000) pt75.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2501811019/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1977810941/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (393431129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (297390667/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-598936017/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-110924771/500000000) := imul_px (-598936017/2500000000) (-110924771/500000000) hp8 hc8 (by norm_num)
  have hi8 : (44130869/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (35597809/1000000000) := imul_nn (44130869/5000000000) (35597809/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (44400971/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (502935117/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3446446271/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5366487683/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-785836121/10000000000) (-249755461/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (46614532083/10000000000) (72866840571/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-598936017/312500000) (-110924771/62500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (13331371709/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (219476487/40000000) := iadd (13331371709/5000000000) (219476487/40000000) (iadd (22914347981/5000000000) (7261708511/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6005404769/5000000000) (8536144857/2500000000) hT hS8 (by norm_num)
  have f2 := imul_py (-1677027401/10000000000) (-969313013/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (44130869/625000000) (35597809/125000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (10132297831/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (1404620517/400000000) := isub (10132297831/10000000000) (1404620517/400000000) (isub (12980122551/10000000000) (35821606829/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (155987959/2500000000) (374335011/5000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (1193774483/10000000000) (1208378751/2500000000) hT hi8 (by norm_num)
  have hY := iadd (1817726319/10000000000) (2791092513/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4066214053/1250000000) (-6001203431/2000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-55621577/5000000000) (-24823613/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-32504888811/10000000000) (-29894774001/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1845900878907/10000000000) (-915647754669/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (50720214843/10000000000) (6083/1024) hT h2s (by norm_num)
  have g1 := imul_nx (406272070013/10000000000) (110557652019/2500000000) hw hr8 (by norm_num)
  have g2 := imul_nn (447665431/10000000000) (1057331407/5000000000) hwi hi8 (by norm_num)
  have hZ := iadd (101679933861/2500000000) (44434527089/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7115874593/5000000000) (-11252256433/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-65710026921/10000000000) (-4040833111/2500000000) hw hi8 (by norm_num)
  have hZI := isub (965791629/5000000000) (6807221311/1250000000) g3 g4 (by norm_num)
  have hPR2 : (5621662963/2000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (58588855163/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25099805489/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (25967612887/5000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5621662963/2000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (25099805489/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (11/16) (23/32) (869/64) (2008241/8388608) (5621662963/2000000000) (25099805489/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

end RB2_H_c10
end EM

#print axioms EM.RB2_H_c10.tile0
#print axioms EM.RB2_H_c10.tile1
#print axioms EM.RB2_H_c10.tile2
#print axioms EM.RB2_H_c10.tile3
#print axioms EM.RB2_H_c10.tile4
#print axioms EM.RB2_H_c10.tile5
#print axioms EM.RB2_H_c10.tile6
#print axioms EM.RB2_H_c10.tile7
#print axioms EM.RB2_H_c10.tile8
#print axioms EM.RB2_H_c10.tile9
