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
namespace RB2_H_c100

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

theorem logb19 : (2944438979165499/1000000000000000) ≤ Real.log (((19:ℕ)):ℝ) ∧ Real.log (((19:ℕ)):ℝ) ≤ (368054872395917/125000000000000) :=
  log_next 18 (by norm_num) 40 (361296469736903/125000000000000) (144518587894853/50000000000000) (2944438979165499/1000000000000000) (368054872395917/125000000000000) logb18.1 logb18.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb20 : (2995732273553049/1000000000000000) ≤ Real.log (((20:ℕ)):ℝ) ∧ Real.log (((20:ℕ)):ℝ) ≤ (2995732273554887/1000000000000000) :=
  log_next 19 (by norm_num) 40 (2944438979165499/1000000000000000) (368054872395917/125000000000000) (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) logb19.1 logb19.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb21 : (3044522437722481/1000000000000000) ≤ Real.log (((21:ℕ)):ℝ) ∧ Real.log (((21:ℕ)):ℝ) ≤ (19028265235777/6250000000000) :=
  log_next 20 (by norm_num) 40 (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) (3044522437722481/1000000000000000) (19028265235777/6250000000000) logb20.1 logb20.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb22 : (3091042453357373/1000000000000000) ≤ Real.log (((22:ℕ)):ℝ) ∧ Real.log (((22:ℕ)):ℝ) ≤ (3091042453359213/1000000000000000) :=
  log_next 21 (by norm_num) 40 (3044522437722481/1000000000000000) (19028265235777/6250000000000) (3091042453357373/1000000000000000) (3091042453359213/1000000000000000) logb21.1 logb21.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb23 : (1567747107964103/500000000000000) ≤ Real.log (((23:ℕ)):ℝ) ∧ Real.log (((23:ℕ)):ℝ) ≤ (3135494215930047/1000000000000000) :=
  log_next 22 (by norm_num) 40 (3091042453357373/1000000000000000) (3091042453359213/1000000000000000) (1567747107964103/500000000000000) (3135494215930047/1000000000000000) logb22.1 logb22.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb24 : (3178053830347001/1000000000000000) ≤ Real.log (((24:ℕ)):ℝ) ∧ Real.log (((24:ℕ)):ℝ) ≤ (3178053830348843/1000000000000000) :=
  log_next 23 (by norm_num) 40 (1567747107964103/500000000000000) (3135494215930047/1000000000000000) (3178053830347001/1000000000000000) (3178053830348843/1000000000000000) logb23.1 logb23.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb25 : (402359478108407/125000000000000) ≤ Real.log (((25:ℕ)):ℝ) ∧ Real.log (((25:ℕ)):ℝ) ≤ (3218875824869099/1000000000000000) :=
  log_next 24 (by norm_num) 40 (3178053830347001/1000000000000000) (3178053830348843/1000000000000000) (402359478108407/125000000000000) (3218875824869099/1000000000000000) logb24.1 logb24.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-9666982981/10000000000) ≤ Real.cos (1741/512) ∧ Real.cos (1741/512) ≤ (-483349149/500000000)) ∧ ((-2559187381/10000000000) ≤ Real.sin (1741/512) ∧ Real.sin (1741/512) ≤ (-127959369/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (83/128) 83 128 (10703373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1345187/2097152) :=
  rpow_hi 2 (by norm_num) (41/64) 82 128 (1345187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9359481147/10000000000) ≤ Real.cos (5697/2048) ∧ Real.cos (5697/2048) ≤ (-4679740573/5000000000)) ∧ ((352137937/1000000000) ≤ Real.sin (5697/2048) ∧ Real.sin (5697/2048) ≤ (3521379371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (83/128) 83 128 (8228799/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (8299735/16777216) :=
  rpow_hi 3 (by norm_num) (41/64) 82 128 (8299735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8690200149/10000000000) ≤ Real.cos (265/512) ∧ Real.cos (265/512) ≤ (173804003/200000000)) ∧ ((4947769331/10000000000) ≤ Real.sin (265/512) ∧ Real.sin (265/512) ≤ (1236942333/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (83/128) 83 128 (6828439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (6902801/16777216) :=
  rpow_hi 4 (by norm_num) (41/64) 82 128 (6902801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8808351371/10000000000) ≤ Real.cos (1861/512) ∧ Real.cos (1861/512) ≤ (-880835137/1000000000)) ∧ ((-2367115657/5000000000) ≤ Real.sin (1861/512) ∧ Real.sin (1861/512) ≤ (-4734231313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (83/128) 83 128 (1477139/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5983323/16777216) :=
  rpow_hi 5 (by norm_num) (41/64) 82 128 (5983323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9948981459/10000000000) ≤ Real.cos (12661/2048) ∧ Real.cos (12661/2048) ≤ (497449073/500000000)) ∧ ((-1008844841/10000000000) ≤ Real.sin (12661/2048) ∧ Real.sin (12661/2048) ≤ (-25221121/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (83/128) 83 128 (5249733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5323741/16777216) :=
  rpow_hi 6 (by norm_num) (41/64) 82 128 (5323741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2315323129/5000000000) ≤ Real.cos (4203/2048) ∧ Real.cos (4203/2048) ≤ (-4630646257/10000000000)) ∧ ((4431622593/5000000000) ≤ Real.sin (4203/2048) ∧ Real.sin (4203/2048) ≤ (8863245187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (83/128) 83 128 (4750359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1205783/4194304) :=
  rpow_hi 7 (by norm_num) (41/64) 82 128 (1205783/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1783643703/2500000000) ≤ Real.cos (1003/256) ∧ Real.cos (1003/256) ≤ (-7134574811/10000000000)) ∧ ((-218968289/312500000) ≤ Real.sin (1003/256) ∧ Real.sin (1003/256) ≤ (-7006985247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (83/128) 83 128 (4356345/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (4427699/16777216) :=
  rpow_hi 8 (by norm_num) (41/64) 82 128 (4427699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3758378993/5000000000) ≤ Real.cos (11393/2048) ∧ Real.cos (11393/2048) ≤ (7516757987/10000000000)) ∧ ((-1648831961/2500000000) ≤ Real.sin (11393/2048) ∧ Real.sin (11393/2048) ≤ (-6595327843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (83/128) 83 128 (4036017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2052951/8388608) :=
  rpow_hi 9 (by norm_num) (41/64) 82 128 (2052951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1825890371/2500000000) ≤ Real.cos (385/512) ∧ Real.cos (385/512) ≤ (1460712297/2000000000)) ∧ ((1707666347/2500000000) ≤ Real.sin (385/512) ∧ Real.sin (385/512) ≤ (6830665389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (83/128) 83 128 (1884743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3837913/16777216) :=
  rpow_hi 10 (by norm_num) (41/64) 82 128 (3837913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2452658359/5000000000) ≤ Real.cos (4267/2048) ∧ Real.cos (4267/2048) ≤ (-4905316717/10000000000)) ∧ ((4357116819/5000000000) ≤ Real.sin (4267/2048) ∧ Real.sin (4267/2048) ≤ (8714233639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (83/128) 83 128 (1771787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3610589/16777216) :=
  rpow_hi 11 (by norm_num) (41/64) 82 128 (3610589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9876639501/10000000000) ≤ Real.cos (1689/512) ∧ Real.cos (1689/512) ≤ (-19753279/20000000)) ∧ ((-1565883833/10000000000) ≤ Real.sin (1689/512) ∧ Real.sin (1689/512) ≤ (-195735479/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (83/128) 83 128 (418647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3414835/16777216) :=
  rpow_hi 12 (by norm_num) (41/64) 82 128 (3414835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2906523127/10000000000) ≤ Real.cos (9047/2048) ∧ Real.cos (9047/2048) ≤ (-1453261563/5000000000)) ∧ ((-9568287377/10000000000) ≤ Real.sin (9047/2048) ∧ Real.sin (9047/2048) ≤ (-598017961/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (83/128) 83 128 (3179779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3244145/16777216) :=
  rpow_hi 13 (by norm_num) (41/64) 82 128 (3244145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((6744708379/10000000000) ≤ Real.cos (11167/2048) ∧ Real.cos (11167/2048) ≤ (337235419/500000000)) ∧ ((-7383014891/10000000000) ≤ Real.sin (11167/2048) ∧ Real.sin (11167/2048) ≤ (-738301489/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (83/128) 83 128 (1515295/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3093727/16777216) :=
  rpow_hi 14 (by norm_num) (41/64) 82 128 (3093727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9911285989/10000000000) ≤ Real.cos (273/2048) ∧ Real.cos (273/2048) ≤ (991128599/1000000000)) ∧ ((1329063593/10000000000) ≤ Real.sin (273/2048) ∧ Real.sin (273/2048) ≤ (664531797/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (83/128) 83 128 (724499/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2959967/16777216) :=
  rpow_hi 15 (by norm_num) (41/64) 82 128 (2959967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((638514257/1250000000) ≤ Real.cos (2119/2048) ∧ Real.cos (2119/2048) ≤ (5108114057/10000000000)) ∧ ((1719385597/2000000000) ≤ Real.sin (2119/2048) ∧ Real.sin (2119/2048) ≤ (4298463993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (83/128) 83 128 (694805/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1420041/8388608) :=
  rpow_hi 16 (by norm_num) (41/64) 82 128 (1420041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-765121319/2500000000) ≤ Real.cos (1927/1024) ∧ Real.cos (1927/1024) ≤ (-122419411/400000000)) ∧ ((952015913/1000000000) ≤ Real.sin (1927/1024) ∧ Real.sin (1927/1024) ≤ (9520159131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2672085/16777216) ≤ (((17:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (83/128) 83 128 (2672085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2731895/16777216) :=
  rpow_hi 17 (by norm_num) (41/64) 82 128 (2731895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9673202181/10000000000) ≤ Real.cos (6959/2048) ∧ Real.cos (6959/2048) ≤ (-483660109/500000000)) ∧ ((-507115749/2000000000) ≤ Real.sin (6959/2048) ∧ Real.sin (6959/2048) ≤ (-316947343/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 84 128 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (5351689/8388608) :=
  rpow_hi 2 (by norm_num) (83/128) 83 128 (5351689/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4672827193/5000000000) ≤ Real.cos (5689/2048) ∧ Real.cos (5689/2048) ≤ (-1869130877/2000000000)) ∧ ((711582577/2000000000) ≤ Real.sin (5689/2048) ∧ Real.sin (5689/2048) ≤ (1778956443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 84 128 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((3:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2057201/4194304) :=
  rpow_hi 3 (by norm_num) (83/128) 83 128 (2057201/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((68080121/78125000) ≤ Real.cos (525/1024) ∧ Real.cos (525/1024) ≤ (8714255489/10000000000)) ∧ ((4905277899/10000000000) ≤ Real.sin (525/1024) ∧ Real.sin (525/1024) ≤ (49052779/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 84 128 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1707111/4194304) :=
  rpow_hi 4 (by norm_num) (83/128) 83 128 (1707111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1766730439/2000000000) ≤ Real.cos (7433/2048) ∧ Real.cos (7433/2048) ≤ (-4416826097/5000000000)) ∧ ((-1171713193/2500000000) ≤ Real.sin (7433/2048) ∧ Real.sin (7433/2048) ≤ (-4686852771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 84 128 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((5:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (5908561/16777216) :=
  rpow_hi 5 (by norm_num) (83/128) 83 128 (5908561/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((9942377267/10000000000) ≤ Real.cos (1581/256) ∧ Real.cos (1581/256) ≤ (2485594317/2500000000)) ∧ ((-1071976807/10000000000) ≤ Real.sin (1581/256) ∧ Real.sin (1581/256) ≤ (-535988403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 84 128 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((6:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2624869/8388608) :=
  rpow_hi 6 (by norm_num) (83/128) 83 128 (2624869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-142946641/312500000) ≤ Real.cos (2095/1024) ∧ Real.cos (2095/1024) ≤ (-4574292511/10000000000)) ∧ ((4446230089/5000000000) ≤ Real.sin (2095/1024) ∧ Real.sin (2095/1024) ≤ (8892460179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 84 128 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1187591/4194304) :=
  rpow_hi 7 (by norm_num) (83/128) 83 128 (1187591/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-7182307053/10000000000) ≤ Real.cos (4005/1024) ∧ Real.cos (4005/1024) ≤ (-1795576763/2500000000)) ∧ ((-6958050403/10000000000) ≤ Real.sin (4005/1024) ∧ Real.sin (4005/1024) ≤ (-3479025201/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 84 128 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2178175/8388608) :=
  rpow_hi 8 (by norm_num) (83/128) 83 128 (2178175/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((373574873/500000000) ≤ Real.cos (11379/2048) ∧ Real.cos (11379/2048) ≤ (7471497461/10000000000)) ∧ ((-6646557433/10000000000) ≤ Real.sin (11379/2048) ∧ Real.sin (11379/2048) ≤ (-830819679/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 84 128 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((9:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2018011/8388608) :=
  rpow_hi 9 (by norm_num) (83/128) 83 128 (2018011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((1839175657/2500000000) ≤ Real.cos (381/512) ∧ Real.cos (381/512) ≤ (7356702629/10000000000)) ∧ ((169334961/250000000) ≤ Real.sin (381/512) ∧ Real.sin (381/512) ≤ (6773398441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 84 128 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((10:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3769491/16777216) :=
  rpow_hi 10 (by norm_num) (83/128) 83 128 (3769491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-2418543881/5000000000) ≤ Real.cos (4251/2048) ∧ Real.cos (4251/2048) ≤ (-4837087761/10000000000)) ∧ ((8752290099/10000000000) ≤ Real.sin (4251/2048) ∧ Real.sin (4251/2048) ≤ (87522901/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 84 128 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((11:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3543579/16777216) :=
  rpow_hi 11 (by norm_num) (83/128) 83 128 (3543579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-4944285717/5000000000) ≤ Real.cos (1685/512) ∧ Real.cos (1685/512) ≤ (-9888571433/10000000000)) ∧ ((-297735117/2000000000) ≤ Real.sin (1685/512) ∧ Real.sin (1685/512) ≤ (-5815139/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (21/32) 84 128 (205299/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((12:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3349181/16777216) :=
  rpow_hi 12 (by norm_num) (83/128) 83 128 (3349181/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-149525303/500000000) ≤ Real.cos (9029/2048) ∧ Real.cos (9029/2048) ≤ (-2990506059/10000000000)) ∧ ((-9542372531/10000000000) ≤ Real.sin (9029/2048) ∧ Real.sin (9029/2048) ≤ (-954237253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (21/32) 84 128 (1558347/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (397473/2097152) :=
  rpow_hi 13 (by norm_num) (83/128) 83 128 (397473/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((667955893/1000000000) ≤ Real.cos (11149/2048) ∧ Real.cos (11149/2048) ≤ (6679558931/10000000000)) ∧ ((-7442008633/10000000000) ≤ Real.sin (11149/2048) ∧ Real.sin (11149/2048) ≤ (-930251079/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (21/32) 84 128 (1484373/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((14:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3030595/16777216) :=
  rpow_hi 14 (by norm_num) (83/128) 83 128 (3030595/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((2480646063/2500000000) ≤ Real.cos (255/2048) ∧ Real.cos (255/2048) ≤ (9922584253/10000000000)) ∧ ((124190247/1000000000) ≤ Real.sin (255/2048) ∧ Real.sin (255/2048) ≤ (1241902471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (21/32) 84 128 (2837329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((15:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2898001/16777216) :=
  rpow_hi 15 (by norm_num) (83/128) 83 128 (2898001/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((5183474727/10000000000) ≤ Real.cos (2101/2048) ∧ Real.cos (2101/2048) ≤ (647934341/1250000000)) ∧ ((1710340197/2000000000) ≤ Real.sin (2101/2048) ∧ Real.sin (2101/2048) ≤ (4275850493/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (21/32) 84 128 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((16:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2779225/16777216) :=
  rpow_hi 16 (by norm_num) (83/128) 83 128 (2779225/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-2972033049/10000000000) ≤ Real.cos (3835/2048) ∧ Real.cos (3835/2048) ≤ (-371504131/1250000000)) ∧ ((2387035551/2500000000) ≤ Real.sin (3835/2048) ∧ Real.sin (3835/2048) ≤ (1909628441/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (21/32) 84 128 (2613589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((17:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1336045/8388608) :=
  rpow_hi 17 (by norm_num) (83/128) 83 128 (1336045/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-356501469/400000000) ≤ Real.cos (2735/1024) ∧ Real.cos (2735/1024) ≤ (-2228134181/2500000000)) ∧ ((1133762793/2500000000) ≤ Real.sin (2735/1024) ∧ Real.sin (2735/1024) ≤ (4535051173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (2517369/16777216) ≤ (((18:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (21/32) 84 128 (2517369/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((18:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1287433/8388608) :=
  rpow_hi 18 (by norm_num) (83/128) 83 128 (1287433/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-9598894689/10000000000) ≤ Real.cos (877/256) ∧ Real.cos (877/256) ≤ (-299965459/312500000)) ∧ ((-140189343/500000000) ≤ Real.sin (877/256) ∧ Real.sin (877/256) ≤ (-2803786859/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (2429615/16777216) ≤ (((19:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (21/32) 84 128 (2429615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((19:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2486157/16777216) :=
  rpow_hi 19 (by norm_num) (83/128) 83 128 (2486157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-5394727981/10000000000) ≤ Real.cos (2121/512) ∧ Real.cos (2121/512) ≤ (-269736399/500000000)) ∧ ((-4210015143/5000000000) ≤ Real.sin (2121/512) ∧ Real.sin (2121/512) ≤ (-1684006057/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (293649/2097152) ≤ (((20:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (21/32) 84 128 (293649/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((20:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1202413/8388608) :=
  rpow_hi 20 (by norm_num) (83/128) 83 128 (1202413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((555557911/5000000000) ≤ Real.cos (9879/2048) ∧ Real.cos (9879/2048) ≤ (1111115823/10000000000)) ∧ ((-4969039687/5000000000) ≤ Real.sin (9879/2048) ∧ Real.sin (9879/2048) ≤ (-9938079373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (1137583/8388608) ≤ (((21:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (21/32) 84 128 (1137583/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((21:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2329935/16777216) :=
  rpow_hi 21 (by norm_num) (83/128) 83 128 (2329935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-1931128649/2000000000) ≤ Real.cos (6973/2048) ∧ Real.cos (6973/2048) ≤ (-2413910811/2500000000)) ∧ ((-325205549/1250000000) ≤ Real.sin (6973/2048) ∧ Real.sin (6973/2048) ≤ (-2601644391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (81/128) 81 128 (10819925/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 80 128 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-9385021229/10000000000) ≤ Real.cos (357/128) ∧ Real.cos (357/128) ≤ (-2346255307/2500000000)) ∧ ((1726367323/5000000000) ≤ Real.sin (357/128) ∧ Real.sin (357/128) ≤ (3452734647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (81/128) 81 128 (1046409/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 80 128 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((8646378809/10000000000) ≤ Real.cos (539/1024) ∧ Real.cos (539/1024) ≤ (864637881/1000000000)) ∧ ((5023955959/10000000000) ≤ Real.sin (539/1024) ∧ Real.sin (539/1024) ≤ (125598899/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (81/128) 81 128 (6977963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 80 128 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-1094623517/1250000000) ≤ Real.cos (3733/1024) ∧ Real.cos (3733/1024) ≤ (-1751397627/2000000000)) ∧ ((-2414288653/5000000000) ≤ Real.sin (3733/1024) ∧ Real.sin (3733/1024) ≤ (-965715461/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (81/128) 81 128 (6059025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 80 128 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((1992024091/2000000000) ≤ Real.cos (12685/2048) ∧ Real.cos (12685/2048) ≤ (1245015057/1250000000)) ∧ ((-223047153/2500000000) ≤ Real.sin (12685/2048) ∧ Real.sin (12685/2048) ≤ (-892188611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (81/128) 81 128 (5398783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 80 128 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-948558349/2000000000) ≤ Real.cos (4229/2048) ∧ Real.cos (4229/2048) ≤ (-74106121/156250000)) ∧ ((352149801/400000000) ≤ Real.sin (4229/2048) ∧ Real.sin (4229/2048) ≤ (4401872513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (81/128) 81 128 (4897011/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 80 128 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-3519056191/5000000000) ≤ Real.cos (2013/512) ∧ Real.cos (2013/512) ≤ (-7038112381/10000000000)) ∧ ((-7103870361/10000000000) ≤ Real.sin (2013/512) ∧ Real.sin (2013/512) ≤ (-177596759/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (81/128) 81 128 (4500213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 80 128 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((7612559333/10000000000) ≤ Real.cos (11423/2048) ∧ Real.cos (11423/2048) ≤ (3806279667/5000000000)) ∧ ((-6484515433/10000000000) ≤ Real.sin (11423/2048) ∧ Real.sin (11423/2048) ≤ (-810564429/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (81/128) 81 128 (2088493/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 80 128 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((719933489/1000000000) ≤ Real.cos (1571/2048) ∧ Real.cos (1571/2048) ≤ (7199334891/10000000000)) ∧ ((1388086123/2000000000) ≤ Real.sin (1571/2048) ∧ Real.sin (1571/2048) ≤ (867553827/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (81/128) 81 128 (3907573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 80 128 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-630109037/1250000000) ≤ Real.cos (4299/2048) ∧ Real.cos (4299/2048) ≤ (-1008174459/2000000000)) ∧ ((1727305491/2000000000) ≤ Real.sin (4299/2048) ∧ Real.sin (4299/2048) ≤ (269891483/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (81/128) 81 128 (919715/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 80 128 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-9849283549/10000000000) ≤ Real.cos (3395/1024) ∧ Real.cos (3395/1024) ≤ (-2462320887/2500000000)) ∧ ((-864814083/5000000000) ≤ Real.sin (3395/1024) ∧ Real.sin (3395/1024) ≤ (-345925633/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (81/128) 81 128 (3481771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 80 128 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-85852543/312500000) ≤ Real.cos (9081/2048) ∧ Real.cos (9081/2048) ≤ (-21978251/80000000)) ∧ ((-9615219449/10000000000) ≤ Real.sin (9081/2048) ∧ Real.sin (9081/2048) ≤ (-1201902431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (81/128) 81 128 (827451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 80 128 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((859179907/1250000000) ≤ Real.cos (11203/2048) ∧ Real.cos (11203/2048) ≤ (6873439257/10000000000)) ∧ ((-7263321059/10000000000) ≤ Real.sin (11203/2048) ∧ Real.sin (11203/2048) ≤ (-3631660529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (81/128) 81 128 (3158169/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 80 128 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((9886393539/10000000000) ≤ Real.cos (309/2048) ∧ Real.cos (309/2048) ≤ (494319677/500000000)) ∧ ((1503071117/10000000000) ≤ Real.sin (309/2048) ∧ Real.sin (309/2048) ≤ (751535559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (81/128) 81 128 (755813/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 80 128 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((247386531/500000000) ≤ Real.cos (2157/2048) ∧ Real.cos (2157/2048) ≤ (4947730621/10000000000)) ∧ ((8690222189/10000000000) ≤ Real.sin (2157/2048) ∧ Real.sin (2157/2048) ≤ (869022219/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (81/128) 81 128 (2902267/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((16:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 16 (by norm_num) (5/8) 80 128 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-3236591907/10000000000) ≤ Real.cos (973/512) ∧ Real.cos (973/512) ≤ (-1618295953/5000000000)) ∧ ((1892347461/2000000000) ≤ Real.sin (973/512) ∧ Real.sin (973/512) ≤ (4730868653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (81/128) 81 128 (2793033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((17:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1427775/8388608) :=
  rpow_hi 17 (by norm_num) (5/8) 80 128 (1427775/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((-9037379757/10000000000) ≤ Real.cos (691/256) ∧ Real.cos (691/256) ≤ (-2259344939/2500000000)) ∧ ((53510757/125000000) ≤ Real.sin (691/256) ∧ Real.sin (691/256) ≤ (4280860561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (81/128) 81 128 (673453/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((18:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2755339/16777216) :=
  rpow_hi 18 (by norm_num) (5/8) 80 128 (2755339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((-4756322571/5000000000) ≤ Real.cos (1769/512) ∧ Real.cos (1769/512) ≤ (-9512645141/10000000000)) ∧ ((-1541880541/5000000000) ≤ Real.sin (1769/512) ∧ Real.sin (1769/512) ≤ (-3083761081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (650801/4194304) ≤ (((19:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (81/128) 81 128 (650801/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((19:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1331893/8388608) :=
  rpow_hi 19 (by norm_num) (5/8) 80 128 (1331893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((-1286441923/2500000000) ≤ Real.cos (267/64) ∧ Real.cos (267/64) ≤ (-5145767691/10000000000)) ∧ ((-8574443123/10000000000) ≤ Real.sin (267/64) ∧ Real.sin (267/64) ≤ (-4287221561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (2520063/16777216) ≤ (((20:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (81/128) 81 128 (2520063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((20:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (80617/524288) :=
  rpow_hi 20 (by norm_num) (5/8) 80 128 (80617/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-9642824849/10000000000) ≤ Real.cos (6983/2048) ∧ Real.cos (6983/2048) ≤ (-602676553/625000000)) ∧ ((-1324379943/5000000000) ≤ Real.sin (6983/2048) ∧ Real.sin (6983/2048) ≤ (-529751977/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-9408404443/10000000000) ≤ Real.cos (2863/1024) ∧ Real.cos (2863/1024) ≤ (-4704202221/5000000000)) ∧ ((1694249527/5000000000) ≤ Real.sin (2863/1024) ∧ Real.sin (2863/1024) ≤ (677699811/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((8599398421/10000000000) ≤ Real.cos (1097/2048) ∧ Real.cos (1097/2048) ≤ (4299699211/5000000000)) ∧ ((1020790807/2000000000) ≤ Real.sin (1097/2048) ∧ Real.sin (1097/2048) ≤ (1275988509/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((-8704614401/10000000000) ≤ Real.cos (117/32) ∧ Real.cos (117/32) ≤ (-340024/390625)) ∧ ((-4922366113/10000000000) ≤ Real.sin (117/32) ∧ Real.sin (117/32) ≤ (-153823941/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((9969891651/10000000000) ≤ Real.cos (12709/2048) ∧ Real.cos (12709/2048) ≤ (2492472913/2500000000)) ∧ ((-775409861/10000000000) ≤ Real.sin (12709/2048) ∧ Real.sin (12709/2048) ≤ (-38770493/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((-4858441221/10000000000) ≤ Real.cos (133/64) ∧ Real.cos (133/64) ≤ (-242922061/500000000)) ∧ ((8740454731/10000000000) ≤ Real.sin (133/64) ∧ Real.sin (133/64) ≤ (2185113683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((-867541801/1250000000) ≤ Real.cos (505/128) ∧ Real.cos (505/128) ≤ (-6940334407/10000000000)) ∧ ((-3599713819/5000000000) ≤ Real.sin (505/128) ∧ Real.sin (505/128) ≤ (-7199427637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((770672723/1000000000) ≤ Real.cos (11453/2048) ∧ Real.cos (11453/2048) ≤ (7706727231/10000000000)) ∧ ((-6372311621/10000000000) ≤ Real.sin (11453/2048) ∧ Real.sin (11453/2048) ≤ (-318615581/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((1418691763/2000000000) ≤ Real.cos (801/1024) ∧ Real.cos (801/1024) ≤ (55417647/78125000)) ∧ ((88107571/125000000) ≤ Real.sin (801/1024) ∧ Real.sin (801/1024) ≤ (7048605681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((-1294843671/2500000000) ≤ Real.cos (1083/512) ∧ Real.cos (1083/512) ≤ (-5179374683/10000000000)) ∧ ((8554184817/10000000000) ≤ Real.sin (1083/512) ∧ Real.sin (1083/512) ≤ (4277092409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((-9819213079/10000000000) ≤ Real.cos (853/256) ∧ Real.cos (853/256) ≤ (-4909606539/5000000000)) ∧ ((-473223951/2500000000) ≤ Real.sin (853/256) ∧ Real.sin (853/256) ≤ (-1892895803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((-2582565597/10000000000) ≤ Real.cos (2279/512) ∧ Real.cos (2279/512) ≤ (-645641399/2500000000)) ∧ ((-2415190921/2500000000) ≤ Real.sin (2279/512) ∧ Real.sin (2279/512) ≤ (-9660763683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((3498279261/5000000000) ≤ Real.cos (5619/1024) ∧ Real.cos (5619/1024) ≤ (6996558523/10000000000)) ∧ ((-7144800127/10000000000) ≤ Real.sin (5619/1024) ∧ Real.sin (5619/1024) ≤ (-3572400063/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((2464406633/2500000000) ≤ Real.cos (173/1024) ∧ Real.cos (173/1024) ≤ (9857626533/10000000000)) ∧ ((6568077/39062500) ≤ Real.sin (173/1024) ∧ Real.sin (173/1024) ≤ (1681427713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((4789930641/10000000000) ≤ Real.cos (1097/1024) ∧ Real.cos (1097/1024) ≤ (2394965321/5000000000)) ∧ ((4389093427/5000000000) ≤ Real.sin (1097/1024) ∧ Real.sin (1097/1024) ≤ (1755637371/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt180 : ((-106612009/312500000) ≤ Real.cos (1965/1024) ∧ Real.cos (1965/1024) ≤ (-3411584287/10000000000)) ∧ ((9400058119/10000000000) ≤ Real.sin (1965/1024) ∧ Real.sin (1965/1024) ≤ (235001453/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt181 : ((-455862827/500000000) ≤ Real.cos (5567/2048) ∧ Real.cos (5567/2048) ≤ (-9117256539/10000000000)) ∧ ((4107996251/10000000000) ≤ Real.sin (5567/2048) ∧ Real.sin (5567/2048) ≤ (1026999063/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((-9450604927/10000000000) ≤ Real.cos (1779/512) ∧ Real.cos (1779/512) ≤ (-4725302463/5000000000)) ∧ ((-1634477479/5000000000) ≤ Real.sin (1779/512) ∧ Real.sin (1779/512) ≤ (-3268954957/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((-310818231/625000000) ≤ Real.cos (8585/2048) ∧ Real.cos (8585/2048) ≤ (-994618339/2000000000)) ∧ ((-8675733917/10000000000) ≤ Real.sin (8585/2048) ∧ Real.sin (8585/2048) ≤ (-2168933479/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((1609315737/10000000000) ≤ Real.cos (4991/1024) ∧ Real.cos (4991/1024) ≤ (804657869/5000000000)) ∧ ((-9869655661/10000000000) ≤ Real.sin (4991/1024) ∧ Real.sin (4991/1024) ≤ (-493482783/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp185 : (2443445/16777216) ≤ (((21:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (81/128) 81 128 (2443445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((21:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2502265/16777216) :=
  rpow_hi 21 (by norm_num) (5/8) 80 128 (2502265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (41/64) 82 128 (10761491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((2:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (5409965/8388608) :=
  rpow_hi 2 (by norm_num) (81/128) 81 128 (5409965/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (41/64) 82 128 (4149865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((3:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (8371277/16777216) :=
  rpow_hi 3 (by norm_num) (81/128) 81 128 (8371277/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (41/64) 82 128 (1725699/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((4:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (436123/1048576) :=
  rpow_hi 4 (by norm_num) (81/128) 81 128 (436123/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (41/64) 82 128 (2991659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((5:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3029515/8388608) :=
  rpow_hi 5 (by norm_num) (81/128) 81 128 (3029515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (41/64) 82 128 (665467/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((6:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1349697/4194304) :=
  rpow_hi 6 (by norm_num) (81/128) 81 128 (1349697/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (41/64) 82 128 (4823127/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((7:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (612127/2097152) :=
  rpow_hi 7 (by norm_num) (81/128) 81 128 (612127/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (41/64) 82 128 (2213847/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((8:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (2250109/8388608) :=
  rpow_hi 8 (by norm_num) (81/128) 81 128 (2250109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (41/64) 82 128 (4105897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((9:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (4176991/16777216) :=
  rpow_hi 9 (by norm_num) (81/128) 81 128 (4176991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (41/64) 82 128 (959477/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((10:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1953789/8388608) :=
  rpow_hi 10 (by norm_num) (81/128) 81 128 (1953789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (41/64) 82 128 (451323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((11:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3678865/16777216) :=
  rpow_hi 11 (by norm_num) (81/128) 81 128 (3678865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (41/64) 82 128 (1707415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((12:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (217611/1048576) :=
  rpow_hi 12 (by norm_num) (81/128) 81 128 (217611/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (41/64) 82 128 (811035/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((13:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3309809/16777216) :=
  rpow_hi 13 (by norm_num) (81/128) 81 128 (3309809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (41/64) 82 128 (1546861/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((14:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1579087/8388608) :=
  rpow_hi 14 (by norm_num) (81/128) 81 128 (1579087/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (41/64) 82 128 (1479981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((15:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3023257/16777216) :=
  rpow_hi 15 (by norm_num) (81/128) 81 128 (3023257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (41/64) 82 128 (2840077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((16:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (11337/65536) :=
  rpow_hi 16 (by norm_num) (81/128) 81 128 (11337/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (41/64) 82 128 (1365945/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((17:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1396519/8388608) :=
  rpow_hi 17 (by norm_num) (81/128) 81 128 (1396519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (2633665/16777216) ≤ (((18:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (41/64) 82 128 (2633665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((18:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (2693817/16777216) :=
  rpow_hi 18 (by norm_num) (81/128) 81 128 (2693817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (2544005/16777216) ≤ (((19:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (41/64) 82 128 (2544005/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((19:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (2603209/16777216) :=
  rpow_hi 19 (by norm_num) (81/128) 81 128 (2603209/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt223 : ((-4815545859/5000000000) ≤ Real.cos (437/128) ∧ Real.cos (437/128) ≤ (-9631091717/10000000000)) ∧ ((-2691109869/10000000000) ≤ Real.sin (437/128) ∧ Real.sin (437/128) ≤ (-672777467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-4716484989/5000000000) ≤ Real.cos (5741/2048) ∧ Real.cos (5741/2048) ≤ (-9432969977/10000000000)) ∧ ((3319499571/10000000000) ≤ Real.sin (5741/2048) ∧ Real.sin (5741/2048) ≤ (829874893/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((1710335579/2000000000) ≤ Real.cos (279/512) ∧ Real.cos (279/512) ≤ (1068959737/1250000000)) ∧ ((5183512821/10000000000) ≤ Real.sin (279/512) ∧ Real.sin (279/512) ≤ (2591756411/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-2163421049/2500000000) ≤ Real.cos (7509/2048) ∧ Real.cos (7509/2048) ≤ (-1730736839/2000000000)) ∧ ((-1252840519/2500000000) ≤ Real.sin (7509/2048) ∧ Real.sin (7509/2048) ≤ (-200454483/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((9978293707/10000000000) ≤ Real.cos (12733/2048) ∧ Real.cos (12733/2048) ≤ (2494573427/2500000000)) ∧ ((-5268197/80000000) ≤ Real.sin (12733/2048) ∧ Real.sin (12733/2048) ≤ (-41157789/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((-496900953/1000000000) ≤ Real.cos (2141/1024) ∧ Real.cos (2141/1024) ≤ (-4969009529/10000000000)) ∧ ((4339036307/5000000000) ≤ Real.sin (2141/1024) ∧ Real.sin (2141/1024) ≤ (1735614523/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-3420629583/5000000000) ≤ Real.cos (2027/512) ∧ Real.cos (2027/512) ≤ (-1368251833/2000000000)) ∧ ((-3646819609/5000000000) ≤ Real.sin (2027/512) ∧ Real.sin (2027/512) ≤ (-7293639217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((3898092259/5000000000) ≤ Real.cos (5741/1024) ∧ Real.cos (5741/1024) ≤ (7796184519/10000000000)) ∧ ((-6262547961/10000000000) ≤ Real.sin (5741/1024) ∧ Real.sin (5741/1024) ≤ (-156563699/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((1397191503/2000000000) ≤ Real.cos (1633/2048) ∧ Real.cos (1633/2048) ≤ (1746489379/2500000000)) ∧ ((7155165797/10000000000) ≤ Real.sin (1633/2048) ∧ Real.sin (1633/2048) ≤ (3577582899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-1328099037/2500000000) ≤ Real.cos (1091/512) ∧ Real.cos (1091/512) ≤ (-5312396147/10000000000)) ∧ ((8472216189/10000000000) ≤ Real.sin (1091/512) ∧ Real.sin (1091/512) ≤ (847221619/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((-305857467/312500000) ≤ Real.cos (6857/2048) ∧ Real.cos (6857/2048) ≤ (-9787438943/10000000000)) ∧ ((-2050862971/10000000000) ≤ Real.sin (6857/2048) ∧ Real.sin (6857/2048) ≤ (-205086297/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-2421833307/10000000000) ≤ Real.cos (4575/1024) ∧ Real.cos (4575/1024) ≤ (-1210916653/5000000000)) ∧ ((-4851152529/5000000000) ≤ Real.sin (4575/1024) ∧ Real.sin (4575/1024) ≤ (-9702305057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((7121063337/10000000000) ≤ Real.cos (5637/1024) ∧ Real.cos (5637/1024) ≤ (3560531669/5000000000)) ∧ ((-7020716271/10000000000) ≤ Real.sin (5637/1024) ∧ Real.sin (5637/1024) ≤ (-702071627/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((2456410533/2500000000) ≤ Real.cos (383/2048) ∧ Real.cos (383/2048) ≤ (9825642133/10000000000)) ∧ ((232404439/1250000000) ≤ Real.sin (383/2048) ∧ Real.sin (383/2048) ≤ (1859235513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((2313119483/5000000000) ≤ Real.cos (279/256) ∧ Real.cos (279/256) ≤ (4626238967/10000000000)) ∧ ((4432773201/5000000000) ≤ Real.sin (279/256) ∧ Real.sin (279/256) ≤ (8865546403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-3589959921/10000000000) ≤ Real.cos (3969/2048) ∧ Real.cos (3969/2048) ≤ (-44874499/125000000)) ∧ ((9333391011/10000000000) ≤ Real.sin (3969/2048) ∧ Real.sin (3969/2048) ≤ (2333347753/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-9193827189/10000000000) ≤ Real.cos (2803/1024) ∧ Real.cos (2803/1024) ≤ (-2298456797/2500000000)) ∧ ((983410571/2500000000) ≤ Real.sin (2803/1024) ∧ Real.sin (2803/1024) ≤ (786728457/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-2346239927/2500000000) ≤ Real.cos (1789/512) ∧ Real.cos (1789/512) ≤ (-9384959707/10000000000)) ∧ ((-3452901867/10000000000) ≤ Real.sin (1789/512) ∧ Real.sin (1789/512) ≤ (-1726450933/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-4802706029/10000000000) ≤ Real.cos (8625/2048) ∧ Real.cos (8625/2048) ≤ (-1200676507/2500000000)) ∧ ((-8771203727/10000000000) ≤ Real.sin (8625/2048) ∧ Real.sin (8625/2048) ≤ (-4385601863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((903282969/5000000000) ≤ Real.cos (10023/2048) ∧ Real.cos (10023/2048) ≤ (1806565939/10000000000)) ∧ ((-1229432793/1250000000) ≤ Real.sin (10023/2048) ∧ Real.sin (10023/2048) ≤ (-9835462343/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((7396383913/10000000000) ≤ Real.cos (2839/512) ∧ Real.cos (2839/512) ≤ (3698191957/5000000000)) ∧ ((-6730044949/10000000000) ≤ Real.sin (2839/512) ∧ Real.sin (2839/512) ≤ (-1682511237/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp244 : (1186281/8388608) ≤ (((22:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (81/128) 81 128 (1186281/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((22:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2430559/16777216) :=
  rpow_hi 22 (by norm_num) (5/8) 80 128 (2430559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt246 : ((9932571707/10000000000) ≤ Real.cos (6315/1024) ∧ Real.cos (6315/1024) ≤ (2483142927/2500000000)) ∧ ((-579659227/5000000000) ≤ Real.sin (6315/1024) ∧ Real.sin (6315/1024) ≤ (-1159318453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp247 : (2306753/16777216) ≤ (((23:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (81/128) 81 128 (2306753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((23:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1181981/8388608) :=
  rpow_hi 23 (by norm_num) (5/8) 80 128 (1181981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt249 : ((-9619172593/10000000000) ≤ Real.cos (7001/2048) ∧ Real.cos (7001/2048) ≤ (-601198287/625000000)) ∧ ((-2733407881/10000000000) ≤ Real.sin (7001/2048) ∧ Real.sin (7001/2048) ≤ (-68335197/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-9457029491/10000000000) ≤ Real.cos (1439/512) ∧ Real.cos (1439/512) ≤ (-945702949/1000000000)) ∧ ((1625161009/5000000000) ≤ Real.sin (1439/512) ∧ Real.sin (1439/512) ≤ (3250322019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((425161067/500000000) ≤ Real.cos (1135/2048) ∧ Real.cos (1135/2048) ≤ (8503221341/10000000000)) ∧ ((5262625469/10000000000) ≤ Real.sin (1135/2048) ∧ Real.sin (1135/2048) ≤ (526262547/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-8599352951/10000000000) ≤ Real.cos (7531/2048) ∧ Real.cos (7531/2048) ≤ (-171987059/200000000)) ∧ ((-5104030647/10000000000) ≤ Real.sin (7531/2048) ∧ Real.sin (7531/2048) ≤ (-2552015323/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((9985325469/10000000000) ≤ Real.cos (12757/2048) ∧ Real.cos (12757/2048) ≤ (998532547/1000000000)) ∧ ((-108309791/2000000000) ≤ Real.sin (12757/2048) ∧ Real.sin (12757/2048) ≤ (-270774477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-507877699/1000000000) ≤ Real.cos (1077/512) ∧ Real.cos (1077/512) ≤ (-5078776989/10000000000)) ∧ ((4307145931/5000000000) ≤ Real.sin (1077/512) ∧ Real.sin (1077/512) ≤ (8614291863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-3370452587/5000000000) ≤ Real.cos (1017/256) ∧ Real.cos (1017/256) ≤ (-6740905173/10000000000)) ∧ ((-7386487491/10000000000) ≤ Real.sin (1017/256) ∧ Real.sin (1017/256) ≤ (-738648749/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((1577416271/2000000000) ≤ Real.cos (1439/256) ∧ Real.cos (1439/256) ≤ (1971770339/2500000000)) ∧ ((-6147678237/10000000000) ≤ Real.sin (1439/256) ∧ Real.sin (1439/256) ≤ (-1536919559/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((3438427811/5000000000) ≤ Real.cos (13/16) ∧ Real.cos (13/16) ≤ (6876855623/10000000000)) ∧ ((907510819/1250000000) ≤ Real.sin (13/16) ∧ Real.sin (13/16) ≤ (7260086553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-5444120667/10000000000) ≤ Real.cos (1099/512) ∧ Real.cos (1099/512) ≤ (-2722060333/5000000000)) ∧ ((1048522399/1250000000) ≤ Real.sin (1099/512) ∧ Real.sin (1099/512) ≤ (8388179193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-4876022121/5000000000) ≤ Real.cos (6891/2048) ∧ Real.cos (6891/2048) ≤ (-9752044241/10000000000)) ∧ ((-276632459/1250000000) ≤ Real.sin (6891/2048) ∧ Real.sin (6891/2048) ≤ (-2213059671/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-1127838423/5000000000) ≤ Real.cos (9185/2048) ∧ Real.cos (9185/2048) ≤ (-451135369/2000000000)) ∧ ((-974227499/1000000000) ≤ Real.sin (9185/2048) ∧ Real.sin (9185/2048) ≤ (-9742274989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((7240000567/10000000000) ≤ Real.cos (11309/2048) ∧ Real.cos (11309/2048) ≤ (905000071/1250000000)) ∧ ((-1379599823/2000000000) ≤ Real.sin (11309/2048) ∧ Real.sin (11309/2048) ≤ (-3448999557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((1958288793/2000000000) ≤ Real.cos (419/2048) ∧ Real.cos (419/2048) ≤ (4895721983/5000000000)) ∧ ((507913937/2500000000) ≤ Real.sin (419/2048) ∧ Real.sin (419/2048) ≤ (2031655749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((2232662073/5000000000) ≤ Real.cos (2269/2048) ∧ Real.cos (2269/2048) ≤ (4465324147/10000000000)) ∧ ((8947674573/10000000000) ≤ Real.sin (2269/2048) ∧ Real.sin (2269/2048) ≤ (4473837287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((-1881255093/5000000000) ≤ Real.cos (4007/2048) ∧ Real.cos (4007/2048) ≤ (-752502037/2000000000)) ∧ ((9265177661/10000000000) ≤ Real.sin (4007/2048) ∧ Real.sin (4007/2048) ≤ (4632588831/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((-9267063939/10000000000) ≤ Real.cos (5645/2048) ∧ Real.cos (5645/2048) ≤ (-4633531969/5000000000)) ∧ ((1878930943/5000000000) ≤ Real.sin (5645/2048) ∧ Real.sin (5645/2048) ≤ (3757861887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-372700343/400000000) ≤ Real.cos (7195/2048) ∧ Real.cos (7195/2048) ≤ (-4658754287/5000000000)) ∧ ((-907745627/2500000000) ≤ Real.sin (7195/2048) ∧ Real.sin (7195/2048) ≤ (-3630982507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-925231997/2000000000) ≤ Real.cos (4333/1024) ∧ Real.cos (4333/1024) ≤ (-289134999/625000000)) ∧ ((-4432793809/5000000000) ≤ Real.sin (4333/1024) ∧ Real.sin (4333/1024) ≤ (-8865587617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((500773031/2500000000) ≤ Real.cos (629/128) ∧ Real.cos (629/128) ≤ (16024737/80000000)) ∧ ((-4898663643/5000000000) ≤ Real.sin (629/128) ∧ Real.sin (629/128) ≤ (-1959465457/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((7532837443/10000000000) ≤ Real.cos (5699/1024) ∧ Real.cos (5699/1024) ≤ (1883209361/2500000000)) ∧ ((-6576956747/10000000000) ≤ Real.sin (5699/1024) ∧ Real.sin (5699/1024) ≤ (-3288478373/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((4977128263/5000000000) ≤ Real.cos (99/16) ∧ Real.cos (99/16) ≤ (9954256527/10000000000)) ∧ ((-477696817/5000000000) ≤ Real.sin (99/16) ∧ Real.sin (99/16) ≤ (-955393633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((4387912809/5000000000) ≤ Real.cos (1/2) ∧ Real.cos (1/2) ≤ (8775825619/10000000000)) ∧ ((2397127693/5000000000) ≤ Real.sin (1/2) ∧ Real.sin (1/2) ≤ (4794255387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp272 : (140341/1048576) ≤ (((24:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (81/128) 81 128 (140341/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (((24:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1150955/8388608) :=
  rpow_hi 24 (by norm_num) (5/8) 80 128 (1150955/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (68381/524288) ≤ (((25:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (81/128) 81 128 (68381/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (((25:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2243923/16777216) :=
  rpow_hi 25 (by norm_num) (5/8) 80 128 (2243923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (307721/2097152) ≤ (((20:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (41/64) 82 128 (307721/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((20:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (630017/4194304) :=
  rpow_hi 20 (by norm_num) (81/128) 81 128 (630017/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (596503/4194304) ≤ (((21:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (41/64) 82 128 (596503/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (((21:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1221725/8388608) :=
  rpow_hi 21 (by norm_num) (81/128) 81 128 (1221725/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (83/128)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-45/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (19827128526300315963/2048000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3568045/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1741/512) (2477/1048576) (by norm_num) hx2
  have hc2r : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2415227641/2500000000) := cos_encl2 _ (1741/512) (isub (-386921137/400000000) (-2415227641/2500000000) (imul_py (-9666982981/10000000000) (-1208369501/1250000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1511361/2500000000) (1511361/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-634086099/2500000000) := sin_encl2 _ (1741/512) (iadd (-322752903/1250000000) (-634086099/2500000000) (imul_py (-2559187381/10000000000) (-2559180239/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22835843/10000000000) (22835843/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2415227641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-634086099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1551155101/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1232675663/2000000000) := imul_px (-1551155101/2500000000) (-1232675663/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-331240089/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-64724541/400000000) := imul_px (-331240089/2000000000) (-64724541/400000000) hp2 hs2 (by norm_num)
  have hS2 : (948844899/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (767324337/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-331240089/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-64724541/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (31425255211180293101/2048000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1456467/524288) (1460397/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5697/2048) (1965/524288) (by norm_num) hx3
  have hc3r : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-934621749/1000000000) := cos_encl2 _ (5697/2048) (isub (-4686339533/5000000000) (-934621749/1000000000) (imul_py (-9359481147/10000000000) (-9359415409/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13197919/10000000000) (13197919/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1778229073/5000000000) := sin_encl2 _ (5697/2048) (iadd (1743137931/5000000000) (1778229073/5000000000) (imul_nn (3521354637/10000000000) (3521379371/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-1403151/400000000) (1403151/400000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-934621749/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1778229073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4636690169/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4584082671/10000000000) := imul_px (-4636690169/10000000000) (-4584082671/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (854964951/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (109961853/625000000) := imul_nn (854964951/5000000000) (109961853/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-841310573/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-373730493/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (53729457/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (141276123/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (39654257052627234111/2048000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537785/1048576) (547655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (265/512) (4935/1048576) (by norm_num) hx4
  have hc4r : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8713486247/10000000000) := cos_encl2 _ (265/512) (isub (8666817807/10000000000) (8713486247/10000000000) (imul_nn (271565747/312500000) (173804003/200000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-23286097/10000000000) (23286097/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988668741/10000000000) := sin_encl2 _ (265/512) (iadd (39254521/80000000) (4988668741/10000000000) (imul_nn (2473857267/5000000000) (1236942333/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-40899409/10000000000) (40899409/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8713486247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988668741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (14109811/40000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1792534041/5000000000) := imul_nn (14109811/40000000) (1792534041/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (998553269/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1026266443/5000000000) := imul_nn (998553269/5000000000) (1026266443/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2686142177/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (354700887/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (410167199/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2193809009/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (92074333532389050903/4096000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1902845/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1861/512) (2819/524288) (by norm_num) hx5
  have hc5r : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4391384477/5000000000) := cos_encl2 _ (1861/512) (isub (-8833806461/10000000000) (-4391384477/5000000000) (imul_py (-8808351371/10000000000) (-2202056011/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2545509/1000000000) (2545509/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1171700499/2500000000) := sin_encl2 _ (1861/512) (iadd (-4781592197/10000000000) (-1171700499/2500000000) (imul_py (-2367115657/5000000000) (-4734162879/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-47360883/10000000000) (47360883/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4391384477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1171700499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1575217169/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-773273143/2500000000) := imul_px (-1575217169/5000000000) (-773273143/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1705277597/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-825292827/5000000000) := imul_px (-1705277597/10000000000) (-825292827/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-464292161/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-63871369/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (172779199/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (108644671/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (102504767475014365289/4096000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3244419/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12661/2048) (3203/524288) (by norm_num) hx6
  have hc6r : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955144733/10000000000) := cos_encl2 _ (12661/2048) (isub (2485658131/2500000000) (9955144733/10000000000) (imul_nn (9948795797/10000000000) (497449073/500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-6163273/10000000000) (6163273/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23701133/250000000) := sin_encl2 _ (12661/2048) (iadd (-534812767/5000000000) (-23701133/250000000) (imul_py (-1008844841/10000000000) (-1008826013/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-60780693/10000000000) (60780693/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955144733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-23701133/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3111133937/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3158963453/10000000000) := imul_nn (3111133937/10000000000) (3158963453/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-67882649/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-296651411/10000000000) := imul_px (-67882649/2000000000) (-296651411/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (165427611/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2903477977/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6145153/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (30821493/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (111323573717251968211/4096000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072585/524288) (1079351/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4203/2048) (3383/524288) (by norm_num) hx7
  have hc7r : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4573359231/10000000000) := cos_encl2 _ (4203/2048) (isub (-1171959221/2500000000) (-4573359231/10000000000) (imul_py (-2315323129/5000000000) (-4630549857/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-28595313/5000000000) (28595313/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1111640589/1250000000) := sin_encl2 _ (4203/2048) (iadd (2208295287/2500000000) (1111640589/1250000000) (imul_nn (8863060673/10000000000) (8863245187/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1195181/400000000) (1195181/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4573359231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1111640589/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-673832181/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1294916759/10000000000) := imul_px (-673832181/5000000000) (-1294916759/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2501057479/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (639151251/2500000000) := imul_nn (2501057479/10000000000) (639151251/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (649588707/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (804280609/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (313400329/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (700794237/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (118962771157908247309/4096000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4115699/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1003/256) (7411/1048576) (by norm_num) hx8
  have hc8r : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771218371/2500000000) := cos_encl2 _ (1003/256) (isub (-1436819589/2000000000) (-1771218371/2500000000) (imul_py (-1783643703/2500000000) (-7134396617/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-49523133/10000000000) (49523133/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1391277069/2000000000) := sin_encl2 _ (1003/256) (iadd (-7057410143/10000000000) (-1391277069/2000000000) (imul_py (-218968289/312500000) (-10948141/15625000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-10084979/2000000000) (10084979/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771218371/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1391277069/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-947982767/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-919823443/5000000000) := imul_px (-947982767/5000000000) (-919823443/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-232816397/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-903141931/5000000000) := imul_px (-232816397/1250000000) (-903141931/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-14919703/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-57771417/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (20145983/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (498446543/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (31425255211193565589/1024000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5825367/1048576) (5841065/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11393/2048) (7849/1048576) (by norm_num) hx9
  have hc9r : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566126587/10000000000) := cos_encl2 _ (11393/2048) (isub (18667947/25000000) (7566126587/10000000000) (imul_nn (37582737/50000000) (7516757987/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-246843/50000000) (246843/50000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-817359651/1250000000) := sin_encl2 _ (11393/2048) (iadd (-6651593707/10000000000) (-817359651/1250000000) (imul_py (-1648831961/2500000000) (-6595143071/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-56265863/10000000000) (56265863/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566126587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-817359651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1796344553/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1851664441/10000000000) := imul_nn (1796344553/10000000000) (1851664441/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1627850051/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-786513673/5000000000) := imul_px (-1627850051/10000000000) (-786513673/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1199556433/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1620578773/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-196635719/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-28806713/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (13172859058504282999/409600000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (780505/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (385/512) (7975/1048576) (by norm_num) hx10
  have hc10r : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7355512471/10000000000) := cos_encl2 _ (385/512) (isub (3625699631/5000000000) (7355512471/10000000000) (imul_nn (912918781/1250000000) (1460712297/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-25975493/5000000000) (25975493/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6886213011/10000000000) := sin_encl2 _ (385/512) (iadd (423432513/625000000) (6886213011/10000000000) (imul_nn (683046783/1000000000) (6830665389/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-27773811/5000000000) (27773811/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7355512471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6886213011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1629236221/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1682628211/10000000000) := imul_nn (1629236221/10000000000) (1682628211/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1522181443/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1575272467/10000000000) := imul_nn (1522181443/10000000000) (1575272467/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1414396327/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (412900873/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16843839/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (999138207/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (68590595330734200853/2048000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1096507/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4267/2048) (4155/524288) (by norm_num) hx11
  have hc11r : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836102079/10000000000) := cos_encl2 _ (4267/2048) (isub (-4974377313/10000000000) (-4836102079/10000000000) (imul_py (-2452658359/5000000000) (-2452581337/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-13812119/2000000000) (13812119/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753108439/10000000000) := sin_encl2 _ (4267/2048) (iadd (67774103/78125000) (8753108439/10000000000) (imul_nn (544622499/625000000) (8714233639/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-97187/25000000) (97187/25000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4836102079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8753108439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-107052517/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-510724949/5000000000) := imul_px (-107052517/1000000000) (-510724949/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1832294839/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (376747573/2000000000) := imul_nn (1832294839/10000000000) (376747573/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (439566871/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1140878543/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2371297687/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (360359509/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (142159024527668087167/4096000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450237/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1689/512) (8835/1048576) (by norm_num) hx12
  have hc12r : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9863095227/10000000000) := cos_encl2 _ (1689/512) (isub (-9889833189/10000000000) (-9863095227/10000000000) (imul_py (-9876639501/10000000000) (-1975257783/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1649211/1250000000) (1649211/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741305261/5000000000) := sin_encl2 _ (1689/512) (iadd (-1649101559/10000000000) (-741305261/5000000000) (imul_py (-1565883833/10000000000) (-195728531/1250000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41608863/5000000000) (41608863/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9863095227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-741305261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-503244229/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-492233661/2500000000) := imul_px (-503244229/2500000000) (-492233661/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-335658177/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-73992067/2500000000) := imul_px (-335658177/10000000000) (-73992067/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-31838679/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (156411221/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (203563951/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (646726951/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (146738187790963408191/4096000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4641143/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9047/2048) (9079/1048576) (by norm_num) hx13
  have hc13r : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282356803/1000000000) := cos_encl2 _ (9047/2048) (isub (-1494684637/5000000000) (-282356803/1000000000) (imul_py (-2906523127/10000000000) (-2906414177/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-82846147/10000000000) (82846147/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542762851/10000000000) := sin_encl2 _ (9047/2048) (iadd (-2398363311/2500000000) (-9542762851/10000000000) (imul_py (-9568287377/10000000000) (-4783964359/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-25165867/10000000000) (25165867/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-282356803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542762851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-578042709/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-33446857/625000000) := imul_px (-578042709/10000000000) (-33446857/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-1855048739/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-452159001/2500000000) := imul_px (-1855048739/10000000000) (-452159001/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-832752141/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-22232727/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (180590771/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3891359/50000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (1887222884623820411/51200000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854167/524288) (2863337/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11167/2048) (4585/524288) (by norm_num) hx14
  have hc14r : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3404637137/5000000000) := cos_encl2 _ (11167/2048) (isub (1669971143/2500000000) (3404637137/5000000000) (imul_nn (3372225233/5000000000) (337235419/500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-32282947/5000000000) (32282947/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323748789/10000000000) := sin_encl2 _ (11167/2048) (iadd (-7441998671/10000000000) (-7323748789/10000000000) (imul_py (-7383014891/10000000000) (-7382732569/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-2949189/500000000) (2949189/500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3404637137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323748789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (241327183/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (627816787/5000000000) := imul_nn (241327183/2000000000) (627816787/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-343077067/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-132294177/1000000000) := imul_px (-343077067/2500000000) (-132294177/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (186941887/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (16145411/156250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1191717497/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-54466997/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (154924843954802612639/4096000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (149181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (273/2048) (9405/1048576) (by norm_num) hx15
  have hc15r : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (992320677/1000000000) := cos_encl2 _ (273/2048) (isub (1979793307/2000000000) (992320677/1000000000) (imul_nn (1982177463/2000000000) (991128599/1000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-596039/500000000) (596039/500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1417960961/10000000000) := sin_encl2 _ (273/2048) (iadd (248022553/2000000000) (1417960961/10000000000) (imul_nn (332252533/2500000000) (664531797/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-88897367/10000000000) (88897367/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (992320677/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1417960961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (106868019/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1750729357/10000000000) := imul_nn (106868019/625000000) (1750729357/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (42841933/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (250167707/10000000000) := imul_nn (42841933/2000000000) (250167707/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1041886039/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2784035661/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-122188479/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-294502263/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1420041/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (79308514105280955989/2048000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (268777/262144) (273687/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (2119/2048) (2455/262144) (by norm_num) hx16
  have hc16r : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5188624991/10000000000) := cos_encl2 _ (2119/2048) (isub (5027379119/10000000000) (5188624991/10000000000) (imul_nn (5107890053/10000000000) (5108114057/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-40255467/5000000000) (40255467/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161191473/2500000000) := sin_encl2 _ (2119/2048) (iadd (8548713083/10000000000) (2161191473/2500000000) (imul_nn (8596550989/10000000000) (4298463993/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-23918953/5000000000) (23918953/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5188624991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2161191473/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (104100947/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (35133649/400000000) := imul_nn (104100947/1250000000) (35133649/400000000) hp16 hc16 (by norm_num)
  have hi16 : (708066057/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1463403941/10000000000) := imul_nn (708066057/5000000000) (1463403941/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1458289827/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1831188443/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (219312141/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (584450839/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2672085/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2731895/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (40521325550014571171/1024000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1963449/1048576) (1983047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1927/1024) (9799/1048576) (by norm_num) hx17
  have hc17r : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297138523/1000000000) := cos_encl2 _ (1927/1024) (isub (-787362921/2500000000) (-297138523/1000000000) (imul_py (-765121319/2500000000) (-1530175819/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-11120801/1250000000) (11120801/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774379767/5000000000) := sin_encl2 _ (1927/1024) (iadd (9491143029/10000000000) (4774379767/5000000000) (imul_nn (1189967929/1250000000) (9520159131/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-28600403/10000000000) (28600403/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-297138523/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774379767/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-256418327/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-94649719/2000000000) := imul_px (-256418327/5000000000) (-94649719/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (302328359/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1554859187/10000000000) := imul_nn (302328359/2000000000) (1554859187/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2403743/10000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3189128291/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1950266077/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (544752173/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-57304649/500000000) (-422532949/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (1702465393/625000000) (38060834197/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-4359111559/5000000000) (-1609045223/2000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1737513019/1000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (3646317773/1250000000) := iadd (1737513019/1000000000) (3646317773/1250000000) (iadd (6523338327/2500000000) (37215768299/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2098323567/625000000) (44563707731/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-978851561/10000000000) (-685640417/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (5139582103/2000000000) (26432606179/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (782621131/1000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (19844648777/10000000000) := isub (782621131/1000000000) (19844648777/10000000000) (isub (34258817489/10000000000) (11385639823/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (83/128) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (166376459/10000000000) (184300673/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (21113162951/10000000000) (4345406271/2000000000) hT hi17 (by norm_num)
  have hY := iadd (2127953941/1000000000) (5477833007/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-895773887/1250000000) (-826235317/1250000000) hT hr17 (by norm_num)
  have v2 := imul_py (-558777521/10000000000) (-66429571/1250000000) hM hi17 (by norm_num)
  have hYI := isub (-207336079/312500000) (-1210221003/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1165161133/5000000000) (-450439453/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-488738615513/2500000000) (-976517272293/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4910287857/1250000000) (41484222413/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (92427085421/10000000000) (20051446101/2000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (148451927/250000000) (3225106217/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (98365162501/10000000000) (106707442939/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1063731491/5000000000) (-1859029463/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-303967890549/10000000000) (-295228864467/10000000000) hw hi17 (by norm_num)
  have hZI := isub (58620280297/2000000000) (151054430543/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1380329269/2000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (952692409/500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (384016731/312500000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (24642951831/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1380329269/2000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (384016731/312500000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (41/64) (83/128) (14309/1024) (2731895/16777216) (1380329269/2000000000) (384016731/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (83/128) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-45/128) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5351689/8388608) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558131/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6959/2048) (4877/1048576) (by norm_num) hx2
  have hc2r : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4830652199/5000000000) := cos_encl2 _ (6959/2048) (isub (-1936999067/2000000000) (-4830652199/5000000000) (imul_py (-9673202181/10000000000) (-604568597/625000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-5896577/5000000000) (5896577/5000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490560581/10000000000) := sin_encl2 _ (6959/2048) (iadd (-1290284741/5000000000) (-2490560581/10000000000) (imul_py (-507115749/2000000000) (-1267775659/5000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-44990737/10000000000) (44990737/10000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4830652199/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490560581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3089373291/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3065171319/5000000000) := imul_px (-3089373291/5000000000) (-3065171319/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-823164303/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-316064769/2000000000) := imul_px (-823164303/5000000000) (-316064769/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1910626709/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1934828681/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-823164303/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-316064769/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2057201/4194304) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2905003/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5689/2048) (7765/1048576) (by norm_num) hx3
  have hc3r : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931905079/1000000000) := cos_encl2 _ (5689/2048) (isub (-9372001731/10000000000) (-931905079/1000000000) (imul_py (-4672827193/5000000000) (-1869079627/2000000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-5269469/2000000000) (5269469/2000000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (906780021/2500000000) := sin_encl2 _ (5689/2048) (iadd (872152033/2500000000) (906780021/2500000000) (imul_nn (355781533/1000000000) (1778956443/5000000000) pt51.2 hd3.1 (by norm_num)) (imul_nx (-34603599/5000000000) (34603599/5000000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-931905079/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (906780021/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4596731981/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4531695459/10000000000) := imul_px (-4596731981/10000000000) (-4531695459/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (339290127/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (111188219/625000000) := imul_nn (339290127/2000000000) (111188219/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-775478563/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-662038097/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (50122029/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (198687659/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1707111/4194304) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (19817771039376064089/1024000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (263913/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (525/1024) (4887/524288) (by norm_num) hx4
  have hc4r : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2189994657/2500000000) := cos_encl2 _ (525/1024) (isub (8668153779/10000000000) (2189994657/2500000000) (imul_nn (4356938459/5000000000) (8714255489/10000000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-45723139/10000000000) (45723139/10000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (498650533/1000000000) := sin_encl2 _ (525/1024) (iadd (4823837371/10000000000) (498650533/1000000000) (imul_nn (4905064801/10000000000) (49052779/100000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-8122743/1000000000) (8122743/1000000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2189994657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (498650533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3489993409/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1782686219/5000000000) := imul_nn (3489993409/10000000000) (1782686219/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (77687411/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2029542471/10000000000) := imul_nn (77687411/400000000) (2029542471/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1357257423/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2903334341/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (249038413/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (222823013/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5908561/16777216) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (46015439354376677697/2048000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897213/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7433/2048) (5635/524288) (by norm_num) hx5
  have hc5r : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8782768103/10000000000) := cos_encl2 _ (7433/2048) (isub (-1776805213/2000000000) (-8782768103/10000000000) (imul_py (-1766730439/2000000000) (-8833141973/10000000000) pt57.1 hd5.1 (by norm_num)) (imul_nx (-5037387/1000000000) (5037387/1000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591638769/10000000000) := sin_encl2 _ (7433/2048) (iadd (-4781796067/10000000000) (-4591638769/10000000000) (imul_py (-1171713193/2500000000) (-292911379/625000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-18988659/2000000000) (18988659/2000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8782768103/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4591638769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-625751137/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1527221887/5000000000) := imul_px (-625751137/2000000000) (-1527221887/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1684041843/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-31937317/200000000) := imul_px (-1684041843/10000000000) (-31937317/200000000) hp5 hs5 (by norm_num)
  have hS5 : (-414240839/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-151109433/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (308265461/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (15784107/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2624869/8388608) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (51228194984672616511/2048000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3231567/524288) (3244209/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1581/256) (6321/524288) (by norm_num) hx6
  have hc6r : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955301397/10000000000) := cos_encl2 _ (1581/256) (isub (9928730547/10000000000) (9955301397/10000000000) (imul_nn (2485413669/2500000000) (2485594317/2500000000) pt60.1 hd6.1 (by norm_num)) (imul_nx (-12924129/10000000000) (12924129/10000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-952030109/10000000000) := sin_encl2 _ (1581/256) (iadd (-238369119/2000000000) (-952030109/10000000000) (imul_py (-1071976807/10000000000) (-1071898897/10000000000) pt60.2 hd6.1 (by norm_num)) (imul_px (-29967197/2500000000) (29967197/2500000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955301397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-952030109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (306359799/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1557550551/5000000000) := imul_nn (306359799/1000000000) (1557550551/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-186469469/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-58751469/2000000000) := imul_px (-186469469/5000000000) (-58751469/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2649357151/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2963991669/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-64673477/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (67521387/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1187591/4194304) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134923/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2095/1024) (843/65536) (by norm_num) hx7
  have hc7r : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229764473/5000000000) := cos_encl2 _ (2095/1024) (isub (-4688677643/10000000000) (-2229764473/5000000000) (imul_py (-142946641/312500000) (-4573914077/10000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-114385131/10000000000) (114385131/10000000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (139864063/156250000) := sin_encl2 _ (2095/1024) (iadd (8832884647/10000000000) (139864063/156250000) (imul_nn (17783449/20000000) (8892460179/10000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-58839853/10000000000) (58839853/10000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2229764473/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (139864063/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-331892453/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-155454461/1250000000) := imul_px (-331892453/2500000000) (-155454461/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2463240111/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2534504737/10000000000) := imul_nn (2463240111/10000000000) (2534504737/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1321787339/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1720355981/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1199283317/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (359013959/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2178175/8388608) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (510813/131072) (514467/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (4005/1024) (1827/131072) (by norm_num) hx8
  have hc8r : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7084621719/10000000000) := cos_encl2 _ (4005/1024) (isub (-7279294649/10000000000) (-7084621719/10000000000) (imul_py (-7182307053/10000000000) (-1436321863/2000000000) pt66.1 hd8.1 (by norm_num)) (imul_nx (-24246899/2500000000) (24246899/2500000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857260963/10000000000) := sin_encl2 _ (4005/1024) (iadd (-7058163891/10000000000) (-6857260963/10000000000) (imul_py (-6958050403/10000000000) (-6957374451/10000000000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-6257093/625000000) (6257093/625000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7084621719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6857260963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-118133259/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1809937713/10000000000) := imul_px (-118133259/625000000) (-1809937713/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-91635681/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1751852917/10000000000) := imul_px (-91635681/500000000) (-1751852917/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-113668961/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-22395433/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (282926507/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (224051751/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2018011/8388608) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (15705211972648276211/512000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5841415/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11379/2048) (15367/1048576) (by norm_num) hx9
  have hc9r : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7568903513/10000000000) := cos_encl2 _ (11379/2048) (isub (460830567/625000000) (7568903513/10000000000) (imul_nn (1867673781/2500000000) (7471497461/10000000000) pt69.1 hd9.1 (by norm_num)) (imul_nx (-24351513/2500000000) (24351513/2500000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6536348041/10000000000) := sin_encl2 _ (11379/2048) (iadd (-270242123/400000000) (-6536348041/10000000000) (imul_py (-6646557433/10000000000) (-6645843683/10000000000) pt69.2 hd9.1 (by norm_num)) (imul_px (-54747821/5000000000) (54747821/5000000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7568903513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6536348041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1743569899/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (455204563/2500000000) := imul_nn (1743569899/10000000000) (455204563/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1625274351/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1545657519/10000000000) := imul_px (-1625274351/10000000000) (-1545657519/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (587612547/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (43280913/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1059421337/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-106349691/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3769491/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (6583321039376600801/204800000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764121/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (381/512) (16167/1048576) (by norm_num) hx10
  have hc10r : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7461135243/10000000000) := cos_encl2 _ (381/512) (isub (7251395609/10000000000) (7461135243/10000000000) (imul_nn (7355828223/10000000000) (7356702629/10000000000) pt72.1 hd10.1 (by norm_num)) (imul_px (-52216307/5000000000) (52216307/5000000000) pt72.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (688682447/1000000000) := sin_encl2 _ (381/512) (iadd (6659167337/10000000000) (688682447/1000000000) (imul_nn (3386296683/5000000000) (6773398441/10000000000) pt72.2 hd10.1 (by norm_num)) (imul_px (-113426029/10000000000) (113426029/10000000000) pt72.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7461135243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (688682447/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (160018913/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1676361689/10000000000) := imul_nn (160018913/1000000000) (1676361689/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (293900037/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (77366301/500000000) := imul_nn (293900037/2000000000) (77366301/500000000) hp10 hs10 (by norm_num)
  have hS10 : (173463389/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3407598209/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3203741/78125000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (140240907/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3543579/16777216) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (548301/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4251/2048) (4173/262144) (by norm_num) hx11
  have hc11r : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4697149529/10000000000) := cos_encl2 _ (4251/2048) (isub (-15551291/31250000) (-4697149529/10000000000) (imul_py (-2418543881/5000000000) (-4836474887/10000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-69662679/5000000000) (69662679/5000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8829290403/10000000000) := sin_encl2 _ (4251/2048) (iadd (4337090427/5000000000) (8829290403/10000000000) (imul_nn (8751181157/10000000000) (87522901/100000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-77000303/10000000000) (77000303/10000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4697149529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8829290403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-262771741/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-486844307/5000000000) := imul_px (-262771741/2500000000) (-486844307/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1798101399/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1864867691/10000000000) := imul_nn (1798101399/10000000000) (1864867691/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (86216363/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (486781919/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2208180247/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2986794947/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3349181/16777216) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (433527/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (1685/512) (2167/131072) (by norm_num) hx12
  have hc12r : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616412991/625000000) := cos_encl2 _ (1685/512) (isub (-2478295889/2500000000) (-616412991/625000000) (imul_py (-4944285717/5000000000) (-4943609989/5000000000) pt78.1 hd12.1 (by norm_num)) (imul_nx (-12306061/5000000000) (12306061/5000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-662492693/5000000000) := sin_encl2 _ (1685/512) (iadd (-206520291/1250000000) (-662492693/5000000000) (imul_py (-297735117/2000000000) (-1488472129/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_nx (-163486743/10000000000) (163486743/10000000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-616412991/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-662492693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-989468277/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1930984049/10000000000) := imul_px (-989468277/5000000000) (-1930984049/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-164907893/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-129708373/5000000000) := imul_px (-164907893/5000000000) (-129708373/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-127304647/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (251462773/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1878364461/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2727378201/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (397473/2097152) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (73334467079155986009/2048000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2302485/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9029/2048) (8939/524288) (by norm_num) hx13
  have hc13r : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-176710997/625000000) := cos_encl2 _ (9029/2048) (isub (-3153201503/10000000000) (-176710997/625000000) (imul_py (-149525303/500000000) (-598014279/2000000000) pt81.1 hd13.1 (by norm_num)) (imul_nx (-162695443/10000000000) (162695443/10000000000) pt81.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489998069/10000000000) := sin_encl2 _ (9029/2048) (iadd (-959336003/1000000000) (-9489998069/10000000000) (imul_py (-9542372531/10000000000) (-298155799/312500000) pt81.2 hd13.1 (by norm_num)) (imul_nx (-50987499/10000000000) (50987499/10000000000) pt81.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-176710997/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489998069/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-597625953/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-525240043/10000000000) := imul_px (-597625953/10000000000) (-525240043/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1818228527/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-881475807/5000000000) := imul_px (-1818228527/10000000000) (-881475807/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-852235247/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-22314497/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (30067967/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (964426587/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3030595/16777216) := rpow_mid 14 (by norm_num) rp85 rp86 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (943166101387537789/25600000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689989/1048576) (5726587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11149/2048) (18299/1048576) (by norm_num) hx14
  have hc14r : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1361886311/2000000000) := cos_encl2 _ (11149/2048) (isub (25580739/39062500) (1361886311/2000000000) (imul_nn (417408863/625000000) (6679558931/10000000000) pt84.1 hd14.1 (by norm_num)) (imul_nx (-8117039/625000000) (8117039/625000000) pt84.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7324308513/10000000000) := sin_encl2 _ (11149/2048) (iadd (-7558575529/10000000000) (-7324308513/10000000000) (imul_py (-7442008633/10000000000) (-7440875409/10000000000) pt84.2 hd14.1 (by norm_num)) (imul_px (-7285431/625000000) (7285431/625000000) pt84.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1361886311/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7324308513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1158793893/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (246007791/2000000000) := imul_nn (1158793893/10000000000) (246007791/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-682681239/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1296044087/10000000000) := imul_px (-682681239/5000000000) (-1296044087/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (153279323/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (603862229/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-81576659/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-132647/4000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2898001/16777216) := rpow_mid 15 (by norm_num) rp88 rp89 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111653/1048576) (149467/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (255/2048) (18907/1048576) (by norm_num) hx15
  have hc15r : (9898578337/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4972488573/5000000000) := cos_encl2 _ (255/2048) (isub (9898578337/10000000000) (4972488573/5000000000) (imul_nn (992097123/1000000000) (9922584253/10000000000) pt87.1 hd15.1 (by norm_num)) (imul_px (-22392893/10000000000) (22392893/10000000000) pt87.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (531392637/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (710408891/5000000000) := sin_encl2 _ (255/2048) (iadd (531392637/5000000000) (710408891/5000000000) (imul_nn (248340117/2000000000) (1241902471/10000000000) pt87.2 hd15.1 (by norm_num)) (imul_px (-178915311/10000000000) (178915311/10000000000) pt87.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9898578337/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4972488573/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (531392637/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (710408891/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (418506911/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1717838867/10000000000) := imul_nn (418506911/2500000000) (1717838867/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (89868053/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (122711997/5000000000) := imul_nn (89868053/5000000000) (122711997/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (198058629/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (117022533/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-562745219/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-43096753/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2779225/16777216) := rpow_mid 16 (by norm_num) rp91 rp92 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (547509/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2101/2048) (9653/524288) (by norm_num) hx16
  have hc16r : (5025145349/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340925537/10000000000) := cos_encl2 _ (2101/2048) (isub (5025145349/10000000000) (5340925537/10000000000) (imul_nn (2591298079/5000000000) (647934341/1250000000) pt90.1 hd16.1 (by norm_num)) (imul_px (-157450809/10000000000) (157450809/10000000000) pt90.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454815269/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4323568619/5000000000) := sin_encl2 _ (2101/2048) (iadd (8454815269/10000000000) (4323568619/5000000000) (imul_nn (8550251521/10000000000) (4275850493/5000000000) pt90.2 hd16.1 (by norm_num)) (imul_px (-23859063/2500000000) (23859063/2500000000) pt90.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025145349/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340925537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454815269/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4323568619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (203650027/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (884749519/10000000000) := imul_nn (203650027/2500000000) (884749519/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (274113203/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1432439089/10000000000) := imul_nn (274113203/2000000000) (1432439089/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1397593199/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (952578211/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (245075577/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1346245583/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1336045/8388608) := rpow_mid 17 (by norm_num) rp94 rp95 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (20251100679971099029/512000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1983175/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3835/2048) (19655/1048576) (by norm_num) hx17
  have hc17r : (-1575503951/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-111701443/400000000) := cos_encl2 _ (3835/2048) (isub (-1575503951/5000000000) (-111701443/400000000) (imul_py (-2972033049/10000000000) (-185719433/625000000) pt93.1 hd17.1 (by norm_num)) (imul_px (-178974853/10000000000) (178974853/10000000000) pt93.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2372688907/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801925693/5000000000) := sin_encl2 _ (3835/2048) (iadd (2372688907/2500000000) (4801925693/5000000000) (imul_nn (9546464809/10000000000) (1909628441/2000000000) pt93.2 hd17.1 (by norm_num)) (imul_nx (-55709181/10000000000) (55709181/10000000000) pt93.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1575503951/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-111701443/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2372688907/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4801925693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-2509289/50000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-435026977/10000000000) := imul_px (-2509289/50000000) (-435026977/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (147848931/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1529595569/10000000000) := imul_nn (147848931/1000000000) (1529595569/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1146664299/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3375285867/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1723564887/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (22467509/78125000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2517369/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1287433/8388608) := rpow_mid 18 (by norm_num) rp97 rp98 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (10329827366247793673/256000000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (352587/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (2735/1024) (2507/131072) (by norm_num) hx18
  have hc18r : (-112490977/125000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1103020627/1250000000) := cos_encl2 _ (2735/1024) (isub (-112490977/125000000) (-1103020627/1250000000) (imul_py (-356501469/400000000) (-8910906451/10000000000) pt96.1 hd18.1 (by norm_num)) (imul_px (-17348287/2000000000) (17348287/2000000000) pt96.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (872750499/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352760151/5000000000) := sin_encl2 _ (2735/1024) (iadd (872750499/2000000000) (2352760151/5000000000) (imul_nn (566777703/1250000000) (4535051173/10000000000) pt96.2 hd18.1 (by norm_num)) (imul_nx (-170469129/10000000000) (170469129/10000000000) pt96.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-112490977/125000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1103020627/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (872750499/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352760151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-43161093/312500000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1324038473/10000000000) := imul_px (-43161093/312500000) (-1324038473/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (163691867/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (361087449/5000000000) := imul_nn (163691867/2500000000) (361087449/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (456086811/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1025623697/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (475666471/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (71960321/200000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2429615/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2486157/16777216) := rpow_mid 19 (by norm_num) rp100 rp101 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1785807/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (877/256) (10289/524288) (by norm_num) hx19
  have hc19r : (-4826959097/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-381680911/400000000) := cos_encl2 _ (877/256) (isub (-4826959097/5000000000) (-381680911/400000000) (imul_py (-9598894689/10000000000) (-239926157/250000000) pt99.1 hd19.1 (by norm_num)) (imul_nx (-11004701/2000000000) (11004701/2000000000) pt99.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1496081193/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1307435711/5000000000) := sin_encl2 _ (877/256) (iadd (-1496081193/5000000000) (-1307435711/5000000000) (imul_py (-140189343/500000000) (-700811737/2500000000) pt99.2 hd19.1 (by norm_num)) (imul_nx (-94187763/5000000000) (94187763/5000000000) pt99.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4826959097/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-381680911/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1496081193/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1307435711/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-357645099/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-276368161/2000000000) := imul_px (-357645099/2500000000) (-276368161/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-221699043/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-189338053/5000000000) := imul_px (-221699043/5000000000) (-189338053/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-259203387/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (669406589/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1934934269/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (402417493/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (293649/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1202413/8388608) := rpow_mid 20 (by norm_num) rp103 rp104 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2161457/524288) (2182351/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (2121/512) (10447/524288) (by norm_num) hx20
  have hc20r : (-695313263/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5225878873/10000000000) := cos_encl2 _ (2121/512) (isub (-695313263/1250000000) (-5225878873/10000000000) (imul_py (-5394727981/10000000000) (-1348414249/2500000000) pt102.1 hd20.1 (by norm_num)) (imul_nx (-167778123/10000000000) (167778123/10000000000) pt102.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-426376301/500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8310862971/10000000000) := sin_encl2 _ (2121/512) (iadd (-426376301/500000000) (-8310862971/10000000000) (imul_py (-4210015143/5000000000) (-1683671741/2000000000) pt102.2 hd20.1 (by norm_num)) (imul_nx (-53747867/5000000000) (53747867/5000000000) pt102.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-695313263/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5225878873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-426376301/500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8310862971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-199330737/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-146348391/2000000000) := imul_px (-199330737/2500000000) (-146348391/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1222325343/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-581854963/5000000000) := imul_px (-1222325343/10000000000) (-581854963/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-657864861/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-31167683/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (356304463/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1027815009/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1137583/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2329935/16777216) := rpow_mid 21 (by norm_num) rp106 rp107 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (87045941016923454271/2048000000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2518431/524288) (2539617/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9879/2048) (10593/524288) (by norm_num) hx21
  have hc21r : (910094667/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (655955093/5000000000) := cos_encl2 _ (9879/2048) (isub (910094667/10000000000) (655955093/5000000000) (imul_nn (111088903/1000000000) (1111115823/10000000000) pt105.1 hd21.1 (by norm_num)) (imul_nx (-200794363/10000000000) (200794363/10000000000) pt105.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9960528963/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239200163/1250000000) := sin_encl2 _ (9879/2048) (iadd (-9960528963/10000000000) (-1239200163/1250000000) (imul_py (-4969039687/5000000000) (-9936050893/10000000000) pt105.2 hd21.1 (by norm_num)) (imul_px (-22449589/10000000000) (22449589/10000000000) pt105.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (910094667/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (655955093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9960528963/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239200163/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (123418357/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (182191459/10000000000) := imul_nn (123418357/10000000000) (182191459/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1383267943/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-268877609/2000000000) := imul_px (-1383267943/10000000000) (-268877609/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-238462273/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (119856093/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-670659017/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (711241973/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (-10534227/2500000000) (83834393/2000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-4685771423/5000000000) (2484658543/2500000000) hT hI21 (by norm_num)
  have e3 := icmul (2591785497/10000000000) (3826020639/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-6821894257/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (1772978347/1250000000) := iadd (-6821894257/10000000000) (1772978347/1250000000) (iadd (-4706839877/5000000000) (10357806137/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16660921213/10000000000) (837412517/5000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-250046007/10000000000) (235778561/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-29048626803/10000000000) (-5646429789/2000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (11335449171/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (7743374461/2500000000) := isub (11335449171/10000000000) (7743374461/2500000000) (isub (-8448349887/5000000000) (1924871041/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (83/128) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (19/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-12810337/2000000000) (-2121253/500000000) hM hr21 (by norm_num)
  have u2 := imul_px (-19329278317/10000000000) (-2346032629/1250000000) hT hi21 (by norm_num)
  have hY := iadd (-9696665001/5000000000) (-4702671523/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (344595141/2000000000) (50917531/200000000) hT hr21 (by norm_num)
  have v2 := imul_nx (46213339/1000000000) (486305137/10000000000) hM hi21 (by norm_num)
  have hYI := isub (154583821/1250000000) (52093579/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2307128907/10000000000) (-1114501953/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1954931268693/10000000000) (-975585213899/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (20722541809/5000000000) (2183380127/500000000) hT h2s (by norm_num)
  have g1 := imul_py (-35617178009/10000000000) (-12040512421/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-241615979/400000000) (-2785913747/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-10414394371/2500000000) (-1853303271/625000000) g1 g2 (by norm_num)
  have g3 := imul_nn (127877103/2500000000) (397793211/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (32789127461/1250000000) (67604843869/2500000000) hw hi21 (by norm_num)
  have hZI := isub (-33738483383/1250000000) (-130758716633/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2418140941/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (23762821729/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4611257313/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (3664674371/1250000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2418140941/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4611257313/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (83/128) (21/32) (14309/1024) (2329935/16777216) (2418140941/10000000000) (4611257313/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp109 rp110 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt108.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt108.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt108.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt108.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-626493341/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6223078067/10000000000) := imul_px (-626493341/1000000000) (-6223078067/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1701885217/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1662995417/10000000000) := imul_px (-1701885217/10000000000) (-1662995417/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (373506659/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3776921933/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1701885217/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1662995417/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp112 rp113 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt111.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt111.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt111.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt111.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4729836023/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4676180421/10000000000) := imul_px (-4729836023/10000000000) (-4676180421/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1704851987/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (54866889/312500000) := imul_nn (1704851987/10000000000) (54866889/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-994769433/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-112407311/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (296677/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (92745031/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp115 rp116 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt114.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt114.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt114.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt114.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1793074209/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3645468403/10000000000) := imul_nn (1793074209/5000000000) (3645468403/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2072318243/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3407549/16000000) := imul_nn (2072318243/10000000000) (3407549/16000000) hp4 hs4 (by norm_num)
  have hS4 : (518275797/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (549241983/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2075285013/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (555615789/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp118 rp119 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt117.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt117.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt117.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt117.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3212056937/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1576568999/5000000000) := imul_px (-3212056937/10000000000) (-1576568999/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-356618449/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-863403499/5000000000) := imul_px (-356618449/2000000000) (-863403499/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-9698093/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-406928083/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (570689/19531250) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (247828079/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp121 rp122 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt120.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt120.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt120.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt120.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3203306781/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3252028109/10000000000) := imul_nn (3203306781/10000000000) (3252028109/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-310706149/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-133903603/5000000000) := imul_px (-310706149/10000000000) (-133903603/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2582628829/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1422550013/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-18513381/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (28481119/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp124 rp125 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt123.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt123.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt123.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt123.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-355683461/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1367398681/10000000000) := imul_px (-355683461/2500000000) (-1367398681/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1280253563/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2618298321/10000000000) := imul_nn (1280253563/5000000000) (2618298321/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (231978997/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (295540269/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (508398749/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2846147273/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp127 rp128 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt126.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt126.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt126.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt126.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-966199773/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-374882263/2000000000) := imul_px (-966199773/5000000000) (-374882263/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-975100439/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1892173419/10000000000) := imul_px (-975100439/5000000000) (-1892173419/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-772504561/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-39670997/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (591792867/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (476986927/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp130 rp131 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt129.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt129.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt129.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt129.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (941706397/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (60628823/312500000) := imul_nn (941706397/5000000000) (60628823/312500000) hp9 hc9 (by norm_num)
  have hi9 : (-414126079/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-800258919/5000000000) := imul_px (-414126079/2500000000) (-800258919/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1110908233/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (771706183/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1064711449/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-40408999/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp133 rp134 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt132.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt132.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt132.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt132.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1664382313/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (171981881/1000000000) := imul_nn (1664382313/10000000000) (171981881/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (200452707/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (207361553/1250000000) := imul_nn (200452707/1250000000) (207361553/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1387645273/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (407903897/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (538910207/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (25308711/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp136 rp137 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt135.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt135.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt135.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt135.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-57091561/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1090021931/10000000000) := imul_px (-57091561/500000000) (-1090021931/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (942403489/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (969350401/5000000000) := imul_nn (942403489/5000000000) (969350401/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (816729663/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (434641849/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (484743437/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1475524621/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp139 rp140 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt138.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt138.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt138.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt138.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2087093213/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2041005671/10000000000) := imul_px (-2087093213/10000000000) (-2041005671/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-38308309/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-85542263/2500000000) := imul_px (-38308309/1000000000) (-85542263/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-453633887/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (66101787/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (408126819/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (260888019/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp142 rp143 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt141.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt141.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt141.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt141.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-569533103/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-525712571/10000000000) := imul_px (-569533103/10000000000) (-525712571/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-388004389/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1892174831/10000000000) := imul_px (-388004389/2000000000) (-1892174831/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-102316699/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-393508997/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2012243/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (716705359/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp145 rp146 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt144.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt144.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt144.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt144.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (5126437/40000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (333320641/2500000000) := imul_nn (5126437/40000000) (333320641/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-281506933/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-42364171/312500000) := imul_px (-281506933/2000000000) (-42364171/312500000) hp14 hs14 (by norm_num)
  have hS14 : (12922113/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (939773567/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-261384503/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-638948113/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp148 rp149 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt147.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt147.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt147.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt147.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (444742197/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1822158387/10000000000) := imul_nn (444742197/2500000000) (1822158387/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (254509373/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (146663361/5000000000) := imul_nn (254509373/10000000000) (146663361/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (254676381/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1380965977/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-526206571/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-345621391/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp151 rp152 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt150.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt150.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt150.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt150.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (421015633/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (88878051/1000000000) := imul_nn (421015633/5000000000) (88878051/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (747684831/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (772139189/5000000000) := imul_nn (747684831/5000000000) (772139189/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1439721157/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (228169529/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (11073913/250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1198656987/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp154 rp155 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt153.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt153.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt153.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt153.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-283062031/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-261943527/5000000000) := imul_px (-283062031/5000000000) (-261943527/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1569998027/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (403910039/2500000000) := imul_nn (1569998027/10000000000) (403910039/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (578329563/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (312682541/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2012954547/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2814297143/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2755339/16777216) := rpow_mid 18 (by norm_num) rp157 rp158 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt156.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt156.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt156.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt156.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-745527079/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-144432303/1000000000) := imul_px (-745527079/5000000000) (-144432303/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (33660429/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (717482057/10000000000) := imul_nn (33660429/500000000) (717482057/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (411132047/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (84125119/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2686163127/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1103681/3125000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (650801/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1331893/8388608) := rpow_mid 19 (by norm_num) rp160 rp161 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt159.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt159.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt159.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt159.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1515128343/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1471282037/10000000000) := imul_px (-1515128343/10000000000) (-1471282037/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-100865509/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-9281823/200000000) := imul_px (-100865509/2000000000) (-9281823/200000000) hp19 hs19 (by norm_num)
  have hS19 : (-692864249/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (211220343/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1090917791/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (61353761/200000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2520063/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (80617/524288) := rpow_mid 20 (by norm_num) rp163 rp164 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4364009/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (267/64) (10519/1048576) (by norm_num) hx20
  have hc20r : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-202379701/400000000) := cos_encl2 _ (267/64) (isub (-1046356787/2000000000) (-202379701/400000000) (imul_py (-1286441923/2500000000) (-160797149/312500000) pt162.1 hd20.1 (by norm_num)) (imul_nx (-86016243/10000000000) (86016243/10000000000) pt162.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4261195439/5000000000) := sin_encl2 _ (267/64) (iadd (-4313031961/5000000000) (-4261195439/5000000000) (imul_py (-8574443123/10000000000) (-8574011677/10000000000) pt162.2 hd20.1 (by norm_num)) (imul_nx (-51620799/10000000000) (51620799/10000000000) pt162.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-202379701/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4261195439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-804463817/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-9499669/125000000) := imul_px (-804463817/10000000000) (-9499669/125000000) hp20 hc20 (by norm_num)
  have hi20 : (-265276869/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-640063343/5000000000) := imul_px (-265276869/2000000000) (-640063343/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-748664033/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-548753177/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (855451237/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (446890341/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (201495307/10000000000) (22459921/400000000) hM hS20 (by norm_num)
  have e2 := imul_nn (5976880737/5000000000) (6247627343/2500000000) hT hI20 (by norm_num)
  have e3 := icmul (-804463817/500000000) (-9499669/6250000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-3934019559/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (10352536997/10000000000) := iadd (-3934019559/10000000000) (10352536997/10000000000) (iadd (12155256781/10000000000) (25552007397/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-20932982677/10000000000) (-38340377/50000000) hT hS20 (by norm_num)
  have f2 := imul_py (-83791939/1250000000) (-314111001/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-265276869/100000000) (-640063343/250000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (1245915511/2500000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (4882486753/2500000000) := isub (1245915511/2500000000) (4882486753/2500000000) (isub (-5154717919/2500000000) (-437358743/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (34881597/1250000000) (75418483/2500000000) hM hr20 (by norm_num)
  have u2 := imul_px (-9271575531/5000000000) (-17888020263/10000000000) hT hi20 (by norm_num)
  have hY := iadd (-9132049143/5000000000) (-17586346331/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2811646213/2500000000) (-2123918183/2000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (470046517/10000000000) (49739413/1000000000) hM hi20 (by norm_num)
  have hYI := isub (-5871989491/5000000000) (-1386204679/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956839848161/10000000000) (-97745953083/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (34934082031/10000000000) (37134971619/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (7428433603/500000000) (157420685351/10000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-4925524501/10000000000) (-894401013/2000000000) hwi hi20 (by norm_num)
  have hZ := iadd (143643147559/10000000000) (76474340143/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1493687051/5000000000) (-41482777/156250000) hwi hr20 (by norm_num)
  have g4 := imul_nx (12512720299/500000000) (64888043507/2500000000) hw hi20 (by norm_num)
  have hZI := isub (-26253954813/1000000000) (-63227325927/2500000000) g3 g4 (by norm_num)
  have hPR2 : (34110417/62500000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (5030468077/2500000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1179320747/1250000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (12174073869/5000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (34110417/62500000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1179320747/1250000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (5/8) (81/128) (57263/4096) (80617/524288) (34110417/62500000) (1179320747/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp109 rp110 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (19845843500175409341/2048000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3572673/1048576) (3577919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6983/2048) (2623/1048576) (by norm_num) hx2
  have hc2r : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636168837/10000000000) := cos_encl2 _ (6983/2048) (isub (-964945069/1000000000) (-9636168837/10000000000) (imul_py (-9642824849/10000000000) (-4821397339/5000000000) pt165.1 hd2.1 (by norm_num)) (imul_nx (-6625841/10000000000) (6625841/10000000000) pt165.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-656157547/2500000000) := sin_encl2 _ (6983/2048) (iadd (-534576259/2000000000) (-656157547/2500000000) (imul_py (-1324379943/5000000000) (-2648751597/10000000000) pt165.2 hd2.1 (by norm_num)) (imul_nx (-24121409/10000000000) (24121409/10000000000) pt165.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9636168837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-656157547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1564224003/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6214536673/10000000000) := imul_px (-1564224003/2500000000) (-6214536673/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1733149467/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-169267069/1000000000) := imul_px (-1733149467/10000000000) (-169267069/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (935775997/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3785463327/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1733149467/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-169267069/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp112 rp113 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (31454917742974306907/2048000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (365963/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2863/1024) (501/131072) (by norm_num) hx3
  have hc3r : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9395383761/10000000000) := cos_encl2 _ (2863/1024) (isub (-4710678197/5000000000) (-9395383761/10000000000) (imul_py (-9408404443/10000000000) (-294010491/312500000) pt166.1 hd3.1 (by norm_num)) (imul_px (-12951951/10000000000) (12951951/10000000000) pt166.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3424461051/10000000000) := sin_encl2 _ (2863/1024) (iadd (209532019/625000000) (3424461051/10000000000) (imul_nn (33884743/100000000) (677699811/2000000000) pt166.2 hd3.1 (by norm_num)) (imul_nx (-8990499/2500000000) (8990499/2500000000) pt166.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9395383761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3424461051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4741467223/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1171995893/2500000000) := imul_px (-4741467223/10000000000) (-1171995893/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (83639599/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1723421677/10000000000) := imul_nn (83639599/500000000) (1723421677/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-199672647/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-180504049/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-60357487/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (30750987/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp115 rp116 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (39691687000377445977/2048000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278395/524288) (283269/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1097/2048) (2437/524288) (by norm_num) hx4
  have hc4r : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4311561333/5000000000) := cos_encl2 _ (1097/2048) (isub (4287790639/5000000000) (4311561333/5000000000) (imul_nn (4299652761/5000000000) (4299699211/5000000000) pt167.1 hd4.1 (by norm_num)) (imul_px (-5931061/2500000000) (5931061/2500000000) pt167.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2571962917/5000000000) := sin_encl2 _ (1097/2048) (iadd (5063927099/10000000000) (2571962917/5000000000) (imul_nn (5103898897/10000000000) (1275988509/2500000000) pt167.2 hd4.1 (by norm_num)) (imul_px (-19985899/5000000000) (19985899/5000000000) pt167.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4311561333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2571962917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3566747239/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (226598613/625000000) := imul_nn (3566747239/10000000000) (226598613/625000000) hp4 hc4 (by norm_num)
  have hi4 : (526545881/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (540688799/2500000000) := imul_nn (526545881/2500000000) (540688799/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (642096001/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2723057563/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2045826037/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2193506183/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp118 rp119 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (92161243179660441921/4096000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (957021/262144) (959907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (117/32) (1443/262144) (by norm_num) hx5
  have hc5r : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1084673353/1250000000) := cos_encl2 _ (117/32) (isub (-4365855049/5000000000) (-1084673353/1250000000) (imul_py (-8704614401/10000000000) (-8704482521/10000000000) pt168.1 hd5.1 (by norm_num)) (imul_nx (-27095697/10000000000) (27095697/10000000000) pt168.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218594011/2500000000) := sin_encl2 _ (117/32) (iadd (-994056321/2000000000) (-1218594011/2500000000) (imul_py (-4922366113/10000000000) (-307643221/625000000) pt168.2 hd5.1 (by norm_num)) (imul_nx (-11978873/2500000000) (11978873/2500000000) pt168.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1084673353/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218594011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3193325921/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1566901913/5000000000) := imul_px (-3193325921/10000000000) (-1566901913/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1817711411/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-176036157/1000000000) := imul_px (-1817711411/10000000000) (-176036157/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-624941917/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-410746263/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (114057313/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (433144613/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp121 rp122 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (102601522486352629823/4096000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6513221/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12709/2048) (6213/1048576) (by norm_num) hx6
  have hc6r : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987243047/5000000000) := cos_encl2 _ (12709/2048) (isub (4982561099/5000000000) (4987243047/5000000000) (imul_nn (62310729/62500000) (2492472913/2500000000) pt169.1 hd6.1 (by norm_num)) (imul_nx (-2297221/5000000000) (2297221/5000000000) pt169.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35816143/500000000) := sin_encl2 _ (12709/2048) (iadd (-834483249/10000000000) (-35816143/500000000) (imul_py (-775409861/10000000000) (-96924531/1250000000) pt169.2 hd6.1 (by norm_num)) (imul_px (-14768347/2500000000) (14768347/2500000000) pt169.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987243047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-35816143/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (801675503/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1627482001/5000000000) := imul_nn (801675503/2500000000) (1627482001/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-272316079/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-115253677/5000000000) := imul_px (-272316079/10000000000) (-115253677/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (516352019/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2844217739/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-44201453/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (202637259/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp124 rp125 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (111428652865300904677/4096000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1086071/524288) (1093001/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (3465/524288) (by norm_num) hx7
  have hc7r : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200142443/2500000000) := cos_encl2 _ (133/64) (isub (-1229051641/2500000000) (-1200142443/2500000000) (imul_py (-4858441221/10000000000) (-971667023/2000000000) pt170.1 hd7.1 (by norm_num)) (imul_px (-57765343/10000000000) (57765343/10000000000) pt170.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772563991/10000000000) := sin_encl2 _ (133/64) (iadd (8708154587/10000000000) (8772563991/10000000000) (imul_nn (4370131923/5000000000) (2185113683/2500000000) pt170.2 hd7.1 (by norm_num)) (imul_nx (-32109259/10000000000) (32109259/10000000000) pt170.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1200142443/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772563991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1456948009/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1401212393/10000000000) := imul_px (-1456948009/10000000000) (-1401212393/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (635444057/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2599803217/10000000000) := imul_nn (635444057/2500000000) (2599803217/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (562406043/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (721502673/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (99902991/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (700610119/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp127 rp128 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (119075061001158907963/4096000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4144297/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (505/128) (7337/1048576) (by norm_num) hx8
  have hc8r : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722447333/2500000000) := cos_encl2 _ (505/128) (isub (-1398141917/2000000000) (-1722447333/2500000000) (imul_py (-867541801/1250000000) (-6940164509/10000000000) pt171.1 hd8.1 (by norm_num)) (imul_nx (-50375177/10000000000) (50375177/10000000000) pt171.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7150689123/10000000000) := sin_encl2 _ (505/128) (iadd (-7247989911/10000000000) (-7150689123/10000000000) (imul_py (-3599713819/5000000000) (-1799812849/2500000000) pt171.2 hd8.1 (by norm_num)) (imul_nx (-48562273/10000000000) (48562273/10000000000) pt171.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722447333/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7150689123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-476464143/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1848072977/10000000000) := imul_px (-476464143/2500000000) (-1848072977/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1975998149/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-959027533/5000000000) := imul_px (-1975998149/10000000000) (-959027533/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-390522243/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-405067631/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (260788313/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (88438541/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp130 rp131 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (31454917742987591923/1024000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5856243/1048576) (5871629/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11453/2048) (7693/1048576) (by norm_num) hx9
  have hc9r : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876739219/5000000000) := cos_encl2 _ (11453/2048) (isub (1914942153/2500000000) (3876739219/5000000000) (imul_nn (7706519819/10000000000) (7706727231/10000000000) pt172.1 hd9.1 (by norm_num)) (imul_nx (-46751207/10000000000) (46751207/10000000000) pt172.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6315598819/10000000000) := sin_encl2 _ (11453/2048) (iadd (-1607213231/2500000000) (-6315598819/10000000000) (imul_py (-6372311621/10000000000) (-3186070061/5000000000) pt172.2 hd9.1 (by norm_num)) (imul_px (-56541303/10000000000) (56541303/10000000000) pt172.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3876739219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6315598819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (381407097/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (196379119/1000000000) := imul_nn (381407097/2000000000) (196379119/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1628291719/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1572380533/10000000000) := imul_px (-1628291719/10000000000) (-1572380533/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1125990999/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1558723559/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1106715093/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-687995123/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp133 rp134 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (13185293018006445793/409600000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (406081/524288) (414143/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (801/1024) (4031/524288) (by norm_num) hx10
  have hc10r : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7147652179/10000000000) := cos_encl2 _ (801/1024) (isub (439940987/625000000) (7147652179/10000000000) (imul_nn (1418649831/2000000000) (55417647/78125000) pt173.1 hd10.1 (by norm_num)) (imul_px (-54193363/10000000000) (54193363/10000000000) pt173.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3551571949/5000000000) := sin_encl2 _ (801/1024) (iadd (6993859129/10000000000) (3551571949/5000000000) (imul_nn (3524198673/5000000000) (7048605681/10000000000) pt173.2 hd10.1 (by norm_num)) (imul_px (-54538217/10000000000) (54538217/10000000000) pt173.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7147652179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3551571949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1639462969/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (211872043/1250000000) := imul_nn (1639462969/10000000000) (211872043/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (407234059/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (842210881/5000000000) := imul_nn (407234059/2500000000) (842210881/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (172840873/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3253699903/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (522221143/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (996426639/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp136 rp137 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (68655338503099731571/2048000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2226425/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1083/512) (8441/1048576) (by norm_num) hx11
  have hc11r : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555172989/5000000000) := cos_encl2 _ (1083/512) (isub (-1312058893/2500000000) (-2555172989/5000000000) (imul_py (-1294843671/2500000000) (-2589603433/5000000000) pt174.1 hd11.1 (by norm_num)) (imul_px (-8607611/1250000000) (8607611/1250000000) pt174.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595878603/10000000000) := sin_encl2 _ (1083/512) (iadd (2128053467/2500000000) (8595878603/10000000000) (imul_nn (8553907653/10000000000) (4277092409/5000000000) pt174.2 hd11.1 (by norm_num)) (imul_nx (-8338757/2000000000) (8338757/2000000000) pt174.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2555172989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595878603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-293145469/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-280145517/2500000000) := imul_px (-293145469/2500000000) (-280145517/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1866533941/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1920525731/10000000000) := imul_nn (1866533941/10000000000) (1920525731/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (398218023/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (426623567/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (597188771/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (291695237/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp139 rp140 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (142293209486756588569/4096000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3485071/1048576) (3502705/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (853/256) (8817/1048576) (by norm_num) hx12
  have hc12r : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9802949447/10000000000) := cos_encl2 _ (853/256) (isub (-4917564791/5000000000) (-9802949447/10000000000) (imul_py (-9819213079/10000000000) (-196377319/200000000) pt175.1 hd12.1 (by norm_num)) (imul_nx (-15916503/10000000000) (15916503/10000000000) pt175.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72410543/400000000) := sin_encl2 _ (853/256) (iadd (-987730557/5000000000) (-72410543/400000000) (imul_py (-473223951/2500000000) (-378565777/2000000000) pt175.2 hd12.1 (by norm_num)) (imul_nx (-8256531/1000000000) (8256531/1000000000) pt175.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9802949447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72410543/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2081095889/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2034403389/10000000000) := imul_px (-2081095889/10000000000) (-2034403389/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-418004051/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-375683499/10000000000) := imul_px (-418004051/10000000000) (-375683499/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-488223797/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (49357223/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1970751033/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2541268871/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp142 rp143 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (146876695056266280537/4096000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658443/1048576) (4676341/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2279/512) (8949/1048576) (by norm_num) hx13
  have hc13r : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2500022417/10000000000) := cos_encl2 _ (2279/512) (isub (-2665014723/10000000000) (-2500022417/10000000000) (imul_py (-2582565597/10000000000) (-2582471543/10000000000) pt176.1 hd13.1 (by norm_num)) (imul_nx (-41224563/5000000000) (41224563/5000000000) pt176.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409592781/2500000000) := sin_encl2 _ (2279/512) (iadd (-4841402207/5000000000) (-2409592781/2500000000) (imul_py (-2415190921/2500000000) (-4830205927/5000000000) pt176.2 hd13.1 (by norm_num)) (imul_nx (-2204073/1000000000) (2204073/1000000000) pt176.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2500022417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2409592781/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-134098933/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-493203651/10000000000) := imul_px (-134098933/2500000000) (-493203651/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-60902747/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1901454883/10000000000) := imul_px (-60902747/312500000) (-1901454883/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1024619529/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-78897841/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (21863129/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (159953497/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp145 rp146 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (1889004248321310077/51200000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5744643/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5619/1024) (9213/1048576) (by norm_num) hx14
  have hc14r : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7059334177/10000000000) := cos_encl2 _ (5619/1024) (isub (693351281/1000000000) (7059334177/10000000000) (imul_nn (437268029/625000000) (6996558523/10000000000) pt177.1 hd14.1 (by norm_num)) (imul_nx (-31387827/5000000000) (31387827/5000000000) pt177.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083051173/10000000000) := sin_encl2 _ (5619/1024) (iadd (-72062733/100000000) (-7083051173/10000000000) (imul_py (-7144800127/10000000000) (-3572262173/5000000000) pt177.2 hd14.1 (by norm_num)) (imul_px (-61473173/10000000000) (61473173/10000000000) pt177.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7059334177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083051173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (652587569/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (27130889/200000000) := imul_nn (652587569/5000000000) (27130889/200000000) hp14 hc14 (by norm_num)
  have hi14 : (-1384780747/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-133332447/1000000000) := imul_px (-1384780747/10000000000) (-133332447/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (280555609/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (192411049/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-681458809/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-346755241/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp148 rp149 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (155071078665662081273/4096000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167765/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (173/1024) (9387/1048576) (by norm_num) hx15
  have hc15r : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9872678911/10000000000) := cos_encl2 _ (173/1024) (isub (4921089577/5000000000) (9872678911/10000000000) (imul_nn (2464307883/2500000000) (9857626533/10000000000) pt178.1 hd15.1 (by norm_num)) (imul_px (-7526189/5000000000) (7526189/5000000000) pt178.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (884837287/5000000000) := sin_encl2 _ (173/1024) (iadd (63724539/400000000) (884837287/5000000000) (imul_nn (105085021/625000000) (1681427713/10000000000) pt178.2 hd15.1 (by norm_num)) (imul_px (-88246861/10000000000) (88246861/10000000000) pt178.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9872678911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (884837287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (44338983/250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (72683919/400000000) := imul_nn (44338983/250000000) (72683919/400000000) hp15 hc15 (by norm_num)
  have hi15 : (287078827/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (162857119/5000000000) := imul_nn (287078827/10000000000) (162857119/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2054114929/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (138957661/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1075838791/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-91949061/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp151 rp152 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (79383374000781404723/2048000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (278395/262144) (283269/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1097/1024) (2437/262144) (by norm_num) hx16
  have hc16r : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (487153633/1000000000) := cos_encl2 _ (1097/1024) (isub (1177029493/2500000000) (487153633/1000000000) (imul_nn (239486183/500000000) (2394965321/5000000000) pt179.1 hd16.1 (by norm_num)) (imul_px (-10200711/1250000000) (10200711/1250000000) pt179.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8822716049/10000000000) := sin_encl2 _ (1097/1024) (iadd (8733278339/10000000000) (8822716049/10000000000) (imul_nn (8777807533/10000000000) (1755637371/2000000000) pt179.2 hd16.1 (by norm_num)) (imul_px (-22264597/5000000000) (22264597/5000000000) pt179.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (487153633/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8822716049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (407225353/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (861174733/10000000000) := imul_nn (407225353/5000000000) (861174733/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1510757537/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (48739117/312500000) := imul_nn (1510757537/10000000000) (48739117/312500000) hp16 hs16 (by norm_num)
  have hS16 : (573713127/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3640327953/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (217459373/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (2383711/20000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp154 rp155 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (40559573930159317397/1024000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (500527/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1965/1024) (2513/262144) (by norm_num) hx17
  have hc17r : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3321315429/10000000000) := cos_encl2 _ (1965/1024) (isub (-3501696387/10000000000) (-3321315429/10000000000) (imul_py (-106612009/312500000) (-426428441/1250000000) pt180.1 hd17.1 (by norm_num)) (imul_px (-90112099/10000000000) (90112099/10000000000) pt180.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358190677/2500000000) := sin_encl2 _ (1965/1024) (iadd (1170865201/1250000000) (2358190677/2500000000) (imul_nn (2349906549/2500000000) (235001453/250000000) pt180.2 hd17.1 (by norm_num)) (imul_nx (-8176147/2500000000) (8176147/2500000000) pt180.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3321315429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2358190677/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-149000721/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-110585017/2000000000) := imul_px (-149000721/2500000000) (-110585017/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (779691969/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (802747177/5000000000) := imul_nn (779691969/5000000000) (802747177/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2272562751/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (771850717/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (498575671/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1398674927/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2755339/16777216) := rpow_mid 18 (by norm_num) rp157 rp158 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (20688919746544276489/512000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840097/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5567/2048) (10207/1048576) (by norm_num) hx18
  have hc18r : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9076836723/10000000000) := cos_encl2 _ (5567/2048) (isub (-1144655551/1250000000) (-9076836723/10000000000) (imul_py (-455862827/500000000) (-9116824591/10000000000) pt181.1 hd18.1 (by norm_num)) (imul_px (-9996967/2500000000) (9996967/2500000000) pt181.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4196745029/10000000000) := sin_encl2 _ (5567/2048) (iadd (4019052849/10000000000) (4196745029/10000000000) (imul_nn (2053900813/5000000000) (1026999063/2500000000) pt181.2 hd18.1 (by norm_num)) (imul_nx (-88748777/10000000000) (88748777/10000000000) pt181.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9076836723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4196745029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-375975857/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-291482111/2000000000) := imul_px (-375975857/2500000000) (-291482111/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (25812561/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (689235643/10000000000) := imul_nn (25812561/400000000) (689235643/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (768659323/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1629992313/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2639616709/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3486585497/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (650801/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1331893/8388608) := rpow_mid 19 (by norm_num) rp160 rp161 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (168607409263953969237/4096000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (913419/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1779/512) (2571/262144) (by norm_num) hx19
  have hc19r : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883617969/2000000000) := cos_encl2 _ (1779/512) (isub (-9482665487/10000000000) (-1883617969/2000000000) (imul_py (-9450604927/10000000000) (-1890030081/2000000000) pt182.1 hd19.1 (by norm_num)) (imul_nx (-400757/125000000) (400757/125000000) pt182.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3176110111/10000000000) := sin_encl2 _ (1779/512) (iadd (-672328517/2000000000) (-3176110111/10000000000) (imul_py (-1634477479/5000000000) (-1634398869/5000000000) pt182.2 hd19.1 (by norm_num)) (imul_nx (-92687627/10000000000) (92687627/10000000000) pt182.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1883617969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3176110111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-188200113/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-730669771/5000000000) := imul_px (-188200113/1250000000) (-730669771/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-266870751/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-49281493/1000000000) := imul_px (-266870751/5000000000) (-49281493/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-736941581/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (168652771/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2105875207/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2993770567/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2520063/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (80617/524288) := rpow_mid 20 (by norm_num) rp163 rp164 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (171544617180468244887/4096000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4406007/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8585/2048) (10487/1048576) (by norm_num) hx20
  have hc20r : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443037691/5000000000) := cos_encl2 _ (8585/2048) (isub (-1011971859/2000000000) (-2443037691/5000000000) (imul_py (-310818231/625000000) (-4972842981/10000000000) pt183.1 hd20.1 (by norm_num)) (imul_nx (-86767599/10000000000) (86767599/10000000000) pt183.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2156390807/2500000000) := sin_encl2 _ (8585/2048) (iadd (-1745094143/2000000000) (-2156390807/2500000000) (imul_py (-8675733917/10000000000) (-4337650013/5000000000) pt183.2 hd20.1 (by norm_num)) (imul_nx (-24868399/5000000000) (24868399/5000000000) pt183.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443037691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2156390807/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-24313371/312500000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-183481243/2500000000) := imul_px (-24313371/312500000) (-183481243/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1341669603/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-647811971/5000000000) := imul_px (-1341669603/10000000000) (-647811971/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1514969453/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-565272201/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (191051401/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (13585173/80000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2443445/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2502265/16777216) := rpow_mid 21 (by norm_num) rp185 rp186 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (174338488351302429503/4096000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2550123/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4991/1024) (5269/524288) (by norm_num) hx21
  have hc21r : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1708504001/10000000000) := cos_encl2 _ (4991/1024) (isub (377511551/2500000000) (1708504001/10000000000) (imul_nn (1609234467/10000000000) (804657869/5000000000) pt184.1 hd21.1 (by norm_num)) (imul_nx (-99188263/10000000000) (99188263/10000000000) pt184.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852983913/10000000000) := sin_encl2 _ (4991/1024) (iadd (-1977165799/2000000000) (-9852983913/10000000000) (imul_py (-9869655661/10000000000) (-9869157247/10000000000) pt184.2 hd21.1 (by norm_num)) (imul_px (-8086667/5000000000) (8086667/5000000000) pt184.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1708504001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852983913/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (109962071/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (254817591/10000000000) := imul_nn (109962071/5000000000) (254817591/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-737218973/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-143499519/1000000000) := imul_px (-737218973/5000000000) (-143499519/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1295045311/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-31045461/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-355116171/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (52630287/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (28498763/2500000000) (60705249/1250000000) hM hS21 (by norm_num)
  have e2 := imul_px (-4966944687/5000000000) (3680650809/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (2309203491/5000000000) (5351169411/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-260074367/500000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (2379365553/2500000000) := iadd (-260074367/500000000) (2379365553/2500000000) (iadd (-4909947161/5000000000) (4166292801/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-18113561003/10000000000) (-2170112589/5000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-98681789/10000000000) (266337129/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-15481598433/5000000000) (-3013489899/1000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (5877500429/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (26721653477/10000000000) := isub (5877500429/5000000000) (26721653477/10000000000) (isub (-4594974533/2500000000) (-4241543389/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-95556597/10000000000) (-16150679/2000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-10311346427/5000000000) (-20061555069/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-20718249451/10000000000) (-1258894279/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1537294451/5000000000) (3564086863/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (65864037/1250000000) (55291423/1000000000) hM hi21 (by norm_num)
  have hYI := isub (157604667/625000000) (3037174567/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1958683378697/10000000000) (-48919043079/250000000) hm hsq (by norm_num)
  have hwi := imul_nn (34950561523/10000000000) (928812027/250000000) hT h2s (by norm_num)
  have g1 := imul_py (-4991069801/1000000000) (-21516957153/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-547790279/1000000000) (-5015388767/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-69235751/12500000) (-48049303073/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (30745889/400000000) (946710573/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (280794366071/10000000000) (18049731861/625000000) hw hi21 (by norm_num)
  have hZI := isub (-288027062551/10000000000) (-139923827749/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4649870857/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (19685915101/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (113668113/125000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (6087577393/2500000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4649870857/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (113668113/125000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (5/8) (81/128) (28645/2048) (2502265/16777216) (4649870857/10000000000) (113668113/125000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp187 rp188 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt108.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt108.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt108.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt108.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1557774811/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6189469761/10000000000) := imul_px (-1557774811/2500000000) (-6189469761/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1692694079/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1654014257/10000000000) := imul_px (-1692694079/10000000000) (-1654014257/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (942225189/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3810530239/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1692694079/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1654014257/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp189 rp190 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt111.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt111.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt111.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt111.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4689414063/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1159054291/2500000000) := imul_px (-4689414063/10000000000) (-1159054291/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (105642631/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4351839/25000000) := imul_nn (105642631/625000000) (4351839/25000000) hp3 hs3 (by norm_num)
  have hS3 : (-920513307/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-33027477/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2411983/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (86721343/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp191 rp192 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt114.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt114.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt114.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt114.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3547518231/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (450774939/1250000000) := imul_nn (3547518231/10000000000) (450774939/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (1024997559/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (263347107/1250000000) := imul_nn (1024997559/5000000000) (263347107/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (656751231/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2780512587/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (409516627/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2193498199/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp193 rp194 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt117.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt117.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt117.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt117.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-634384407/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3113739807/10000000000) := imul_px (-634384407/2000000000) (-3113739807/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1760812369/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-426307673/2500000000) := imul_px (-1760812369/10000000000) (-426307673/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-544917111/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-16661361/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (143385383/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (488267507/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp195 rp196 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt120.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt120.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt120.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt120.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3158778493/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (641364627/2000000000) := imul_nn (3158778493/10000000000) (641364627/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-306387163/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-66021123/2500000000) := imul_px (-306387163/10000000000) (-66021123/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1306930691/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (574719183/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-19616397/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (44836603/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp197 rp198 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt123.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt123.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt123.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt123.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-87579281/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1346767957/10000000000) := imul_px (-87579281/625000000) (-1346767957/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1260937647/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2578795017/10000000000) := imul_nn (1260937647/5000000000) (2578795017/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (606296443/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (763413979/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2502258897/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (175186127/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp199 rp200 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt126.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt126.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt126.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt126.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-47531513/250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-922102991/5000000000) := imul_px (-47531513/250000000) (-922102991/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-959387499/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1861681857/10000000000) := imul_px (-959387499/5000000000) (-1861681857/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-344333817/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-39672253/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (583483899/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (37651847/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp201 rp202 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt129.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt129.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt129.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt129.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1851358597/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1907102499/10000000000) := imul_nn (1851358597/10000000000) (1907102499/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-325662301/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-157327829/1000000000) := imul_px (-325662301/2000000000) (-157327829/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (1162690963/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (63588979/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-522413803/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-126396423/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp203 rp204 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt132.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt132.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt132.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt132.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1634709369/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (422289451/2500000000) := imul_nn (1634709369/10000000000) (422289451/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (315006393/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (101832351/625000000) := imul_nn (315006393/2000000000) (101832351/625000000) hp10 hs10 (by norm_num)
  have hS10 : (699350083/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3278882279/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (530204359/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (997335501/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp205 rp206 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt135.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt135.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt135.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt135.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1120639721/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1069792203/10000000000) := imul_px (-1120639721/10000000000) (-1069792203/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (924913413/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1902720023/10000000000) := imul_nn (924913413/5000000000) (1902720023/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1676760611/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (552272519/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (476006237/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (725013881/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp207 rp208 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt138.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt138.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt138.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt138.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-511741669/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-100088251/500000000) := imul_px (-511741669/2500000000) (-100088251/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-375717919/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-5243601/156250000) := imul_px (-375717919/10000000000) (-5243601/156250000) hp12 hs12 (by norm_num)
  have hS12 : (-74041213/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1619727/78125000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1002156633/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (128223253/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp209 rp210 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt141.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt141.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt141.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt141.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-55823403/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-32205177/625000000) := imul_px (-55823403/1000000000) (-32205177/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-1901533491/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-927317759/5000000000) := imul_px (-1901533491/10000000000) (-927317759/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-185688019/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-19247361/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4111191/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (354914771/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp211 rp212 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt144.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt144.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt144.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt144.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (627728081/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (65303743/500000000) := imul_nn (627728081/5000000000) (65303743/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1378811731/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-331997351/2500000000) := imul_px (-1378811731/10000000000) (-331997351/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (327016067/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (249529271/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-319007989/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-309079931/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp213 rp214 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt147.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt147.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt147.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt147.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (435431781/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1784012791/10000000000) := imul_nn (435431781/2500000000) (1784012791/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (249181369/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (143593067/5000000000) := imul_nn (249181369/10000000000) (143593067/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2068743191/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (22257039/80000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1026850587/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-10342929/312500000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 16 (by norm_num) rp215 rp216 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt150.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt150.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt150.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt150.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (164797631/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (434867959/5000000000) := imul_nn (164797631/2000000000) (434867959/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (731663383/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (755593961/5000000000) := imul_nn (731663383/5000000000) (755593961/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1446365673/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3651865793/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (436476179/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (590107097/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1396519/8388608) := rpow_mid 17 (by norm_num) rp217 rp218 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt153.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt153.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt153.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt153.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-553730811/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-512418509/10000000000) := imul_px (-553730811/10000000000) (-512418509/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1535628799/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (395067881/2500000000) := imul_nn (1535628799/10000000000) (395067881/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (467800107/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (784861821/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (986052489/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1380242859/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2633665/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2693817/16777216) := rpow_mid 18 (by norm_num) rp219 rp220 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt156.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt156.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt156.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt156.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1457761473/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1412074419/10000000000) := imul_px (-1457761473/10000000000) (-1412074419/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (82272161/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (87682739/1250000000) := imul_nn (82272161/1250000000) (87682739/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (440619531/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (345474573/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1315141133/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (346194763/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2544005/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2603209/16777216) := rpow_mid 19 (by norm_num) rp221 rp222 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt159.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt159.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt159.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt159.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1480672899/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1437823873/10000000000) := imul_px (-1480672899/10000000000) (-1437823873/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-246429331/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-90707467/2000000000) := imul_px (-246429331/5000000000) (-90707467/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-599433837/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (4524203/156250000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (534355901/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (601682059/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-106318771/10000000000) (220104613/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (29867572607/10000000000) (21029125821/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-28132785081/10000000000) (-27318653587/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (325693751/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (3739925667/2500000000) := iadd (325693751/2000000000) (3739925667/2500000000) (iadd (7440313459/2500000000) (8455671251/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-52376373/62500000) (505994993/1250000000) hT hS19 (by norm_num)
  have f2 := imul_py (-34520333/312500000) (-768136607/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-4682157289/5000000000) (-1723441873/2000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (251281573/2500000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (7258462589/5000000000) := isub (251281573/2500000000) (7258462589/5000000000) (isub (-7612083073/10000000000) (25763053/50000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (258358977/5000000000) (543684581/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1722568699/2500000000) (-3168782093/5000000000) hT hi19 (by norm_num)
  have hY := iadd (-3186778421/5000000000) (-1158775921/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10350069851/5000000000) (-401832457/200000000) hT hr19 (by norm_num)
  have v2 := imul_nx (162989979/10000000000) (9048577/500000000) hM hi19 (by norm_num)
  have hYI := isub (-10440555621/5000000000) (-20254612829/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-122301193513/625000000) (-977449154853/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (18558731079/5000000000) (19659690857/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (140539972949/5000000000) (289740900401/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-1937889787/10000000000) (-841707743/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (279142056111/10000000000) (57611496983/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5821914291/10000000000) (-5336837319/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (44330968479/5000000000) (48221762077/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-20453087689/2000000000) (-93998774277/10000000000) g3 g4 (by norm_num)
  have hPR2 : (287485791/500000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (19409891111/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10683900081/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (12272602737/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (287485791/500000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10683900081/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (81/128) (41/64) (57263/4096) (2603209/16777216) (287485791/500000000) (10683900081/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp187 rp188 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (19845843500175409341/2048000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3572673/1048576) (3577919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6983/2048) (2623/1048576) (by norm_num) hx2
  have hc2r : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636168837/10000000000) := cos_encl2 _ (6983/2048) (isub (-964945069/1000000000) (-9636168837/10000000000) (imul_py (-9642824849/10000000000) (-4821397339/5000000000) pt165.1 hd2.1 (by norm_num)) (imul_nx (-6625841/10000000000) (6625841/10000000000) pt165.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-656157547/2500000000) := sin_encl2 _ (6983/2048) (iadd (-534576259/2000000000) (-656157547/2500000000) (imul_py (-1324379943/5000000000) (-2648751597/10000000000) pt165.2 hd2.1 (by norm_num)) (imul_nx (-24121409/10000000000) (24121409/10000000000) pt165.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9636168837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-656157547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6223105253/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-193155453/312500000) := imul_px (-6223105253/10000000000) (-193155453/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-430947371/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-841764633/5000000000) := imul_px (-430947371/2500000000) (-841764633/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3776894747/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (119344547/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-430947371/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-841764633/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp189 rp190 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (31454917742974306907/2048000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (365963/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2863/1024) (501/131072) (by norm_num) hx3
  have hc3r : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9395383761/10000000000) := cos_encl2 _ (2863/1024) (isub (-4710678197/5000000000) (-9395383761/10000000000) (imul_py (-9408404443/10000000000) (-294010491/312500000) pt166.1 hd3.1 (by norm_num)) (imul_px (-12951951/10000000000) (12951951/10000000000) pt166.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3424461051/10000000000) := sin_encl2 _ (2863/1024) (iadd (209532019/625000000) (3424461051/10000000000) (imul_nn (33884743/100000000) (677699811/2000000000) pt166.2 hd3.1 (by norm_num)) (imul_nx (-8990499/2500000000) (8990499/2500000000) pt166.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9395383761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3424461051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-235047293/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1161979861/2500000000) := imul_px (-235047293/500000000) (-1161979861/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (829248039/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (170869303/1000000000) := imul_nn (829248039/5000000000) (170869303/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-924051113/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-41444697/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-32646703/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6290941/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp191 rp192 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (39691687000377445977/2048000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278395/524288) (283269/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1097/2048) (2437/524288) (by norm_num) hx4
  have hc4r : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4311561333/5000000000) := cos_encl2 _ (1097/2048) (isub (4287790639/5000000000) (4311561333/5000000000) (imul_nn (4299652761/5000000000) (4299699211/5000000000) pt167.1 hd4.1 (by norm_num)) (imul_px (-5931061/2500000000) (5931061/2500000000) pt167.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2571962917/5000000000) := sin_encl2 _ (1097/2048) (iadd (5063927099/10000000000) (2571962917/5000000000) (imul_nn (5103898897/10000000000) (1275988509/2500000000) pt167.2 hd4.1 (by norm_num)) (imul_px (-19985899/5000000000) (19985899/5000000000) pt167.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4311561333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2571962917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3528326043/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3586523177/10000000000) := imul_nn (3528326043/10000000000) (3586523177/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (5208739/25000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2139458053/10000000000) := imul_nn (5208739/25000000) (2139458053/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (260427493/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2757629237/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1009101097/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2164621817/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp193 rp194 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (92161243179660441921/4096000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (957021/262144) (959907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (117/32) (1443/262144) (by norm_num) hx5
  have hc5r : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1084673353/1250000000) := cos_encl2 _ (117/32) (isub (-4365855049/5000000000) (-1084673353/1250000000) (imul_py (-8704614401/10000000000) (-8704482521/10000000000) pt168.1 hd5.1 (by norm_num)) (imul_nx (-27095697/10000000000) (27095697/10000000000) pt168.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218594011/2500000000) := sin_encl2 _ (117/32) (iadd (-994056321/2000000000) (-1218594011/2500000000) (imul_py (-4922366113/10000000000) (-307643221/625000000) pt168.2 hd5.1 (by norm_num)) (imul_nx (-11978873/2500000000) (11978873/2500000000) pt168.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1084673353/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218594011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-394178133/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-618929443/2000000000) := imul_px (-394178133/1250000000) (-618929443/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-358999793/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1738366003/10000000000) := imul_px (-358999793/2000000000) (-1738366003/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-274575067/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-168508989/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (223203229/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (213127907/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp195 rp196 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (102601522486352629823/4096000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6513221/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12709/2048) (6213/1048576) (by norm_num) hx6
  have hc6r : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987243047/5000000000) := cos_encl2 _ (12709/2048) (isub (4982561099/5000000000) (4987243047/5000000000) (imul_nn (62310729/62500000) (2492472913/2500000000) pt169.1 hd6.1 (by norm_num)) (imul_nx (-2297221/5000000000) (2297221/5000000000) pt169.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35816143/500000000) := sin_encl2 _ (12709/2048) (iadd (-834483249/10000000000) (-35816143/500000000) (imul_py (-775409861/10000000000) (-96924531/1250000000) pt169.2 hd6.1 (by norm_num)) (imul_px (-14768347/2500000000) (14768347/2500000000) pt169.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987243047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-35816143/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (49408227/156250000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1604859109/5000000000) := imul_nn (49408227/156250000) (1604859109/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-16783171/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-45460627/2000000000) := imul_px (-16783171/625000000) (-45460627/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1306488197/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (35908753/125000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-45327507/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (198952679/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp197 rp198 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (111428652865300904677/4096000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1086071/524288) (1093001/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (3465/524288) (by norm_num) hx7
  have hc7r : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200142443/2500000000) := cos_encl2 _ (133/64) (isub (-1229051641/2500000000) (-1200142443/2500000000) (imul_py (-4858441221/10000000000) (-971667023/2000000000) pt170.1 hd7.1 (by norm_num)) (imul_px (-57765343/10000000000) (57765343/10000000000) pt170.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772563991/10000000000) := sin_encl2 _ (133/64) (iadd (8708154587/10000000000) (8772563991/10000000000) (imul_nn (4370131923/5000000000) (2185113683/2500000000) pt170.2 hd7.1 (by norm_num)) (imul_nx (-32109259/10000000000) (32109259/10000000000) pt170.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1200142443/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772563991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-717483229/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1380071501/10000000000) := imul_px (-717483229/5000000000) (-1380071501/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2503426999/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (640144739/2500000000) := imul_nn (2503426999/10000000000) (640144739/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (73625621/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1492628739/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (614524873/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (551906327/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp199 rp200 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (119075061001158907963/4096000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4144297/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (505/128) (7337/1048576) (by norm_num) hx8
  have hc8r : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722447333/2500000000) := cos_encl2 _ (505/128) (isub (-1398141917/2000000000) (-1722447333/2500000000) (imul_py (-867541801/1250000000) (-6940164509/10000000000) pt171.1 hd8.1 (by norm_num)) (imul_nx (-50375177/10000000000) (50375177/10000000000) pt171.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7150689123/10000000000) := sin_encl2 _ (505/128) (iadd (-7247989911/10000000000) (-7150689123/10000000000) (imul_py (-3599713819/5000000000) (-1799812849/2500000000) pt171.2 hd8.1 (by norm_num)) (imul_nx (-48562273/10000000000) (48562273/10000000000) pt171.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722447333/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7150689123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1875145263/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-909146037/5000000000) := imul_px (-1875145263/10000000000) (-909146037/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1944156567/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-29486663/156250000) := imul_px (-1944156567/10000000000) (-29486663/156250000) hp8 hs8 (by norm_num)
  have hS8 : (-697135327/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-65132667/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (20557717/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (872385203/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp201 rp202 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (31454917742987591923/1024000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5856243/1048576) (5871629/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11453/2048) (7693/1048576) (by norm_num) hx9
  have hc9r : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876739219/5000000000) := cos_encl2 _ (11453/2048) (isub (1914942153/2500000000) (3876739219/5000000000) (imul_nn (7706519819/10000000000) (7706727231/10000000000) pt172.1 hd9.1 (by norm_num)) (imul_nx (-46751207/10000000000) (46751207/10000000000) pt172.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6315598819/10000000000) := sin_encl2 _ (11453/2048) (iadd (-1607213231/2500000000) (-6315598819/10000000000) (imul_py (-6372311621/10000000000) (-3186070061/5000000000) pt172.2 hd9.1 (by norm_num)) (imul_px (-56541303/10000000000) (56541303/10000000000) pt172.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3876739219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6315598819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (117161203/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1930368523/10000000000) := imul_nn (117161203/625000000) (1930368523/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3126131/19531250) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1545619859/10000000000) := imul_px (-3126131/19531250) (-1545619859/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1177443921/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (401176297/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1086636147/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-21038583/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp203 rp204 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (13185293018006445793/409600000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (406081/524288) (414143/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (801/1024) (4031/524288) (by norm_num) hx10
  have hc10r : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7147652179/10000000000) := cos_encl2 _ (801/1024) (isub (439940987/625000000) (7147652179/10000000000) (imul_nn (1418649831/2000000000) (55417647/78125000) pt173.1 hd10.1 (by norm_num)) (imul_px (-54193363/10000000000) (54193363/10000000000) pt173.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3551571949/5000000000) := sin_encl2 _ (801/1024) (iadd (6993859129/10000000000) (3551571949/5000000000) (imul_nn (3524198673/5000000000) (7048605681/10000000000) pt173.2 hd10.1 (by norm_num)) (imul_px (-54538217/10000000000) (54538217/10000000000) pt173.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7147652179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3551571949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (402558573/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (166475823/1000000000) := imul_nn (402558573/2500000000) (166475823/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1599895233/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (330878363/2000000000) := imul_nn (1599895233/10000000000) (330878363/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2787678213/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1634731709/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (256629543/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (981157159/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp205 rp206 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (68655338503099731571/2048000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2226425/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1083/512) (8441/1048576) (by norm_num) hx11
  have hc11r : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555172989/5000000000) := cos_encl2 _ (1083/512) (isub (-1312058893/2500000000) (-2555172989/5000000000) (imul_py (-1294843671/2500000000) (-2589603433/5000000000) pt174.1 hd11.1 (by norm_num)) (imul_px (-8607611/1250000000) (8607611/1250000000) pt174.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595878603/10000000000) := sin_encl2 _ (1083/512) (iadd (2128053467/2500000000) (8595878603/10000000000) (imul_nn (8553907653/10000000000) (4277092409/5000000000) pt174.2 hd11.1 (by norm_num)) (imul_nx (-8338757/2000000000) (8338757/2000000000) pt174.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2555172989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595878603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1150819669/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-549892587/5000000000) := imul_px (-1150819669/10000000000) (-549892587/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1831892919/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (471220567/2500000000) := imul_nn (1831892919/10000000000) (471220567/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (102303659/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (542419561/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (469030401/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2866039427/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp207 rp208 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (142293209486756588569/4096000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3485071/1048576) (3502705/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (853/256) (8817/1048576) (by norm_num) hx12
  have hc12r : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9802949447/10000000000) := cos_encl2 _ (853/256) (isub (-4917564791/5000000000) (-9802949447/10000000000) (imul_py (-9819213079/10000000000) (-196377319/200000000) pt175.1 hd12.1 (by norm_num)) (imul_nx (-15916503/10000000000) (15916503/10000000000) pt175.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72410543/400000000) := sin_encl2 _ (853/256) (iadd (-987730557/5000000000) (-72410543/400000000) (imul_py (-473223951/2500000000) (-378565777/2000000000) pt175.2 hd12.1 (by norm_num)) (imul_nx (-8256531/1000000000) (8256531/1000000000) pt175.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9802949447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72410543/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-127567791/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-79811587/400000000) := imul_px (-127567791/625000000) (-79811587/400000000) hp12 hc12 (by norm_num)
  have hi12 : (-3202871/78125000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-368460557/10000000000) := imul_px (-3202871/78125000) (-368460557/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-6316033/156250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (174388569/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1935184517/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (249757887/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp209 rp210 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (146876695056266280537/4096000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658443/1048576) (4676341/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2279/512) (8949/1048576) (by norm_num) hx13
  have hc13r : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2500022417/10000000000) := cos_encl2 _ (2279/512) (isub (-2665014723/10000000000) (-2500022417/10000000000) (imul_py (-2582565597/10000000000) (-2582471543/10000000000) pt176.1 hd13.1 (by norm_num)) (imul_nx (-41224563/5000000000) (41224563/5000000000) pt176.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409592781/2500000000) := sin_encl2 _ (2279/512) (iadd (-4841402207/5000000000) (-2409592781/2500000000) (imul_py (-2415190921/2500000000) (-4830205927/5000000000) pt176.2 hd13.1 (by norm_num)) (imul_nx (-2204073/1000000000) (2204073/1000000000) pt176.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2500022417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2409592781/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-262877039/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-96683773/2000000000) := imul_px (-262877039/5000000000) (-96683773/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-477555889/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1863731461/10000000000) := imul_px (-477555889/2500000000) (-1863731461/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-92998019/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-38628787/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (24960961/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (633847409/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp211 rp212 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (1889004248321310077/51200000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5744643/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5619/1024) (9213/1048576) (by norm_num) hx14
  have hc14r : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7059334177/10000000000) := cos_encl2 _ (5619/1024) (isub (693351281/1000000000) (7059334177/10000000000) (imul_nn (437268029/625000000) (6996558523/10000000000) pt177.1 hd14.1 (by norm_num)) (imul_nx (-31387827/5000000000) (31387827/5000000000) pt177.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083051173/10000000000) := sin_encl2 _ (5619/1024) (iadd (-72062733/100000000) (-7083051173/10000000000) (imul_py (-7144800127/10000000000) (-3572262173/5000000000) pt177.2 hd14.1 (by norm_num)) (imul_px (-61473173/10000000000) (61473173/10000000000) pt177.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7059334177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083051173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (639270577/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1328862051/10000000000) := imul_nn (639270577/5000000000) (1328862051/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-678261071/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-653058029/5000000000) := imul_px (-678261071/5000000000) (-653058029/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (87140241/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (203966351/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1331561181/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-672268649/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp213 rp214 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (155071078665662081273/4096000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167765/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (173/1024) (9387/1048576) (by norm_num) hx15
  have hc15r : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9872678911/10000000000) := cos_encl2 _ (173/1024) (isub (4921089577/5000000000) (9872678911/10000000000) (imul_nn (2464307883/2500000000) (9857626533/10000000000) pt178.1 hd15.1 (by norm_num)) (imul_px (-7526189/5000000000) (7526189/5000000000) pt178.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (884837287/5000000000) := sin_encl2 _ (173/1024) (iadd (63724539/400000000) (884837287/5000000000) (imul_nn (105085021/625000000) (1681427713/10000000000) pt178.2 hd15.1 (by norm_num)) (imul_px (-88246861/10000000000) (88246861/10000000000) pt178.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9872678911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (884837287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (17364309/100000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (355811663/2000000000) := imul_nn (17364309/100000000) (355811663/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (281069001/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (318895641/10000000000) := imul_nn (281069001/10000000000) (318895641/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (260623983/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (279889007/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-52524609/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-22085813/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 16 (by norm_num) rp215 rp216 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (79383374000781404723/2048000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (278395/262144) (283269/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1097/1024) (2437/262144) (by norm_num) hx16
  have hc16r : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (487153633/1000000000) := cos_encl2 _ (1097/1024) (isub (1177029493/2500000000) (487153633/1000000000) (imul_nn (239486183/500000000) (2394965321/5000000000) pt179.1 hd16.1 (by norm_num)) (imul_px (-10200711/1250000000) (10200711/1250000000) pt179.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8822716049/10000000000) := sin_encl2 _ (1097/1024) (iadd (8733278339/10000000000) (8822716049/10000000000) (imul_nn (8777807533/10000000000) (1755637371/2000000000) pt179.2 hd16.1 (by norm_num)) (imul_px (-22264597/5000000000) (22264597/5000000000) pt179.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (487153633/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8822716049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (398499297/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (842721671/10000000000) := imul_nn (398499297/5000000000) (842721671/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (369596227/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1526231871/10000000000) := imul_nn (369596227/2500000000) (1526231871/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1440995229/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3641611741/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (53486591/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1172858863/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1396519/8388608) := rpow_mid 17 (by norm_num) rp217 rp218 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (40559573930159317397/1024000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (500527/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1965/1024) (2513/262144) (by norm_num) hx17
  have hc17r : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3321315429/10000000000) := cos_encl2 _ (1965/1024) (isub (-3501696387/10000000000) (-3321315429/10000000000) (imul_py (-106612009/312500000) (-426428441/1250000000) pt180.1 hd17.1 (by norm_num)) (imul_px (-90112099/10000000000) (90112099/10000000000) pt180.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358190677/2500000000) := sin_encl2 _ (1965/1024) (iadd (1170865201/1250000000) (2358190677/2500000000) (imul_nn (2349906549/2500000000) (235001453/250000000) pt180.2 hd17.1 (by norm_num)) (imul_nx (-8176147/2500000000) (8176147/2500000000) pt180.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3321315429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2358190677/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-72869443/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-540820861/10000000000) := imul_px (-72869443/1250000000) (-540820861/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (305049413/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1570347827/10000000000) := imul_nn (305049413/2000000000) (1570347827/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1149517457/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (19379943/62500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1953139793/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (274320669/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2633665/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2693817/16777216) := rpow_mid 18 (by norm_num) rp219 rp220 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (20688919746544276489/512000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840097/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5567/2048) (10207/1048576) (by norm_num) hx18
  have hc18r : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9076836723/10000000000) := cos_encl2 _ (5567/2048) (isub (-1144655551/1250000000) (-9076836723/10000000000) (imul_py (-455862827/500000000) (-9116824591/10000000000) pt181.1 hd18.1 (by norm_num)) (imul_px (-9996967/2500000000) (9996967/2500000000) pt181.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4196745029/10000000000) := sin_encl2 _ (5567/2048) (iadd (4019052849/10000000000) (4196745029/10000000000) (imul_nn (2053900813/5000000000) (1026999063/2500000000) pt181.2 hd18.1 (by norm_num)) (imul_nx (-88748777/10000000000) (88748777/10000000000) pt181.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9076836723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4196745029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1470323841/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1424869727/10000000000) := imul_px (-1470323841/10000000000) (-1424869727/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (630905557/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (42115387/625000000) := imul_nn (630905557/10000000000) (42115387/625000000) hp18 hs18 (by norm_num)
  have hS18 : (828711073/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1675921153/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (51680907/200000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1708526441/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2544005/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2603209/16777216) := rpow_mid 19 (by norm_num) rp221 rp222 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (168607409263953969237/4096000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (913419/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1779/512) (2571/262144) (by norm_num) hx19
  have hc19r : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883617969/2000000000) := cos_encl2 _ (1779/512) (isub (-9482665487/10000000000) (-1883617969/2000000000) (imul_py (-9450604927/10000000000) (-1890030081/2000000000) pt182.1 hd19.1 (by norm_num)) (imul_nx (-400757/125000000) (400757/125000000) pt182.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3176110111/10000000000) := sin_encl2 _ (1779/512) (iadd (-672328517/2000000000) (-3176110111/10000000000) (imul_py (-1634477479/5000000000) (-1634398869/5000000000) pt182.2 hd19.1 (by norm_num)) (imul_nx (-92687627/10000000000) (92687627/10000000000) pt182.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1883617969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3176110111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1471362123/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1428107479/10000000000) := imul_px (-1471362123/10000000000) (-1428107479/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-260801859/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-240803957/5000000000) := imul_px (-260801859/5000000000) (-240803957/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-12853021/200000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (123906837/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (64451301/312500000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (366930621/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-22748521/2500000000) (235973433/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (28833397259/10000000000) (41057529839/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-27955880337/10000000000) (-27134042101/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (393261419/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (14159461171/10000000000) := iadd (393261419/5000000000) (14159461171/10000000000) (iadd (1149696127/400000000) (5161687909/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-35954569/40000000) (1733062181/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-10778587/100000000) (-741189961/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-4955235321/5000000000) (-4575275183/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (903098077/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (1806806713/1250000000) := isub (903098077/10000000000) (1806806713/1250000000) (isub (-8247452289/10000000000) (2271991531/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4105809/80000000) (27013289/500000000) hM hr19 (by norm_num)
  have u2 := imul_px (-7295575441/10000000000) (-6732986811/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-1695587329/2500000000) (-6192721031/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10289835941/5000000000) (-9982631661/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (43269461/2500000000) (95763183/5000000000) hM hi19 (by norm_num)
  have hYI := isub (-2596399781/1250000000) (-10069170583/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-244832828343/1250000000) (-978370485603/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (18567485809/5000000000) (39337921143/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (34930455193/1250000000) (288190200073/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-2051880593/10000000000) (-1788449621/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (277391760951/10000000000) (71600437613/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5788032717/10000000000) (-530327307/1000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (47119096869/5000000000) (51082285421/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-107952603559/10000000000) (-12442683351/1250000000) g3 g4 (by norm_num)
  have hPR2 : (5099513883/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (9403391929/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1312349041/1250000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (3050433431/1250000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5099513883/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1312349041/1250000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (81/128) (41/64) (28645/2048) (2603209/16777216) (5099513883/10000000000) (1312349041/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp109 rp110 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (1985520098711295603/204800000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447793/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (437/128) (305/131072) (by norm_num) hx2
  have hc2r : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9624803521/10000000000) := cos_encl2 _ (437/128) (isub (-4818676919/5000000000) (-9624803521/10000000000) (imul_py (-4815545859/5000000000) (-9631065641/10000000000) pt223.1 hd2.1 (by norm_num)) (imul_nx (-156553/250000000) (156553/250000000) pt223.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533738273/2000000000) := sin_encl2 _ (437/128) (iadd (-1356760543/5000000000) (-533738273/2000000000) (imul_py (-2691109869/10000000000) (-1345551291/5000000000) pt223.2 hd2.1 (by norm_num)) (imul_nx (-22411217/10000000000) (22411217/10000000000) pt223.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9624803521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-533738273/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6249052173/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3103603489/5000000000) := imul_px (-6249052173/10000000000) (-3103603489/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1759501117/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-860543263/5000000000) := imul_px (-1759501117/10000000000) (-860543263/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3750947827/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1896396511/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1759501117/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-860543263/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp112 rp113 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (3146974900887131381/204800000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1467735/524288) (1471657/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5741/2048) (1961/524288) (by norm_num) hx3
  have hc3r : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420488033/10000000000) := cos_encl2 _ (5741/2048) (isub (-4722692969/5000000000) (-9420488033/10000000000) (imul_py (-4716484989/5000000000) (-9432903993/10000000000) pt224.1 hd3.1 (by norm_num)) (imul_px (-310399/250000000) (310399/250000000) pt224.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3354781811/10000000000) := sin_encl2 _ (5741/2048) (iadd (51315533/156250000) (3354781811/10000000000) (imul_nn (3319476351/10000000000) (829874893/2500000000) pt224.2 hd3.1 (by norm_num)) (imul_nx (-35282239/10000000000) (35282239/10000000000) pt224.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9420488033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3354781811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4753560523/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-587563721/1250000000) := imul_px (-4753560523/10000000000) (-587563721/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (819351739/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (337670869/2000000000) := imul_nn (819351739/5000000000) (337670869/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-125326587/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-453858373/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-120797639/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-32732181/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp115 rp116 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (3971040197425255191/204800000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566531/1048576) (576253/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (279/512) (4861/1048576) (by norm_num) hx4
  have hc4r : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8575707681/10000000000) := cos_encl2 _ (279/512) (isub (8527556219/10000000000) (8575707681/10000000000) (imul_nn (2137896501/2500000000) (1068959737/1250000000) pt225.1 hd4.1 (by norm_num)) (imul_px (-4805957/2000000000) (4805957/2000000000) pt225.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (326447299/625000000) := sin_encl2 _ (279/512) (iadd (128595329/250000000) (326447299/625000000) (imul_nn (2591728561/5000000000) (2591756411/5000000000) pt225.2 hd4.1 (by norm_num)) (imul_px (-19821981/5000000000) (19821981/5000000000) pt225.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8575707681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (326447299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (709354541/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (721128451/2000000000) := imul_nn (709354541/2000000000) (721128451/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (427881931/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2196067719/10000000000) := imul_nn (427881931/2000000000) (2196067719/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2544160009/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2697925509/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (126163251/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1081667769/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp118 rp119 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (9220469800329613743/409600000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (959719/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7509/2048) (1433/262144) (by norm_num) hx5
  have hc5r : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4313080241/5000000000) := cos_encl2 _ (7509/2048) (isub (-8681078613/10000000000) (-4313080241/5000000000) (imul_py (-2163421049/2500000000) (-8653554899/10000000000) pt226.1 hd5.1 (by norm_num)) (imul_nx (-27394417/10000000000) (27394417/10000000000) pt226.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496398217/1000000000) := sin_encl2 _ (7509/2048) (iadd (-1011733421/2000000000) (-496398217/1000000000) (imul_py (-1252840519/2500000000) (-5011287199/10000000000) pt226.2 hd5.1 (by norm_num)) (imul_nx (-47305029/10000000000) (47305029/10000000000) pt226.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4313080241/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-496398217/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1587404589/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-778825909/2500000000) := imul_px (-1587404589/5000000000) (-778825909/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1850035401/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1792722467/10000000000) := imul_px (-1850035401/10000000000) (-1792722467/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-630649169/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-417378127/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (33715323/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (370613071/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp121 rp122 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (10264989999202176209/409600000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628255/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12733/2048) (1569/262144) (by norm_num) hx6
  have hc6r : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (199644703/200000000) := cos_encl2 _ (12733/2048) (isub (9974173537/10000000000) (199644703/200000000) (imul_nn (9978114979/10000000000) (2494573427/2500000000) pt227.1 hd6.1 (by norm_num)) (imul_nx (-1970721/5000000000) (1970721/5000000000) pt227.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119758029/2000000000) := sin_encl2 _ (12733/2048) (iadd (-179561827/2500000000) (-119758029/2000000000) (imul_py (-5268197/80000000) (-164628207/2500000000) pt227.2 hd6.1 (by norm_num)) (imul_px (-59722683/10000000000) (59722683/10000000000) pt227.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (199644703/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-119758029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1604807333/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3257492743/10000000000) := imul_nn (1604807333/5000000000) (3257492743/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-234384921/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-192686203/10000000000) := imul_px (-234384921/10000000000) (-192686203/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2578965497/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (355014327/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-32904153/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (44481717/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp124 rp125 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (11148119243932537291/409600000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185593/1048576) (2199175/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2141/1024) (6791/1048576) (by norm_num) hx7
  have hc7r : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912702629/10000000000) := cos_encl2 _ (2141/1024) (isub (-251260611/500000000) (-4912702629/10000000000) (imul_py (-496900953/1000000000) (-4968905319/10000000000) pt228.1 hd7.1 (by norm_num)) (imul_px (-5620269/1000000000) (5620269/1000000000) pt228.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (54439087/62500000) := sin_encl2 _ (2141/1024) (iadd (8645709313/10000000000) (54439087/62500000) (imul_nn (4338945309/5000000000) (1735614523/2000000000) pt228.2 hd7.1 (by norm_num)) (imul_nx (-6436261/2000000000) (6436261/2000000000) pt228.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4912702629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (54439087/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-297850501/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1433942247/10000000000) := imul_px (-297850501/2000000000) (-1433942247/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1261774707/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (645334311/2500000000) := imul_nn (1261774707/5000000000) (645334311/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (34053531/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1406172369/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (614435277/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (172454007/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp127 rp128 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (11913120592278423829/409600000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1039649/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (2027/512) (1825/262144) (by norm_num) hx8
  have hc8r : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1358063271/2000000000) := cos_encl2 _ (2027/512) (isub (-1723009047/2500000000) (-1358063271/2000000000) (imul_py (-3420629583/5000000000) (-6841093377/10000000000) pt229.1 hd8.1 (by norm_num)) (imul_nx (-25388511/5000000000) (25388511/5000000000) pt229.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7245834833/10000000000) := sin_encl2 _ (2027/512) (iadd (-7341266851/10000000000) (-7245834833/10000000000) (imul_py (-3646819609/5000000000) (-3646731233/5000000000) pt229.2 hd8.1 (by norm_num)) (imul_nx (-47627633/10000000000) (47627633/10000000000) pt229.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1358063271/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7245834833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-939477767/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-910695491/5000000000) := imul_px (-939477767/5000000000) (-910695491/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2001427967/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-971788171/5000000000) := imul_px (-2001427967/10000000000) (-971788171/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-394621271/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-415218613/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (456313141/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (81568777/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp130 rp131 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (3146974900888460509/102400000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5870941/1048576) (5886627/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5741/1024) (7843/1048576) (by norm_num) hx9
  have hc9r : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7843026297/10000000000) := cos_encl2 _ (5741/1024) (isub (7749124659/10000000000) (7843026297/10000000000) (imul_nn (7795966437/10000000000) (7796184519/10000000000) pt230.1 hd9.1 (by norm_num)) (imul_nx (-23420889/5000000000) (23420889/5000000000) pt230.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6204059909/10000000000) := sin_encl2 _ (5741/1024) (iadd (-6320860831/10000000000) (-6204059909/10000000000) (imul_py (-6262547961/10000000000) (-6262372779/10000000000) pt230.2 hd9.1 (by norm_num)) (imul_px (-5831287/1000000000) (5831287/1000000000) pt230.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7843026297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6204059909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (96464113/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (993235879/5000000000) := imul_nn (96464113/500000000) (993235879/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1600939619/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-77230547/500000000) := imul_px (-1600939619/10000000000) (-77230547/500000000) hp9 hs9 (by norm_num)
  have hS9 : (570019859/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (314250629/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-572313239/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-72892317/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp133 rp134 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (1319150999775752719/40960000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (413995/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1633/2048) (4053/524288) (by norm_num) hx10
  have hc10r : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7041270411/10000000000) := cos_encl2 _ (1633/2048) (isub (3465217939/5000000000) (7041270411/10000000000) (imul_nn (6985748773/10000000000) (1746489379/2500000000) pt231.1 hd10.1 (by norm_num)) (imul_px (-11062579/2000000000) (11062579/2000000000) pt231.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7209170631/10000000000) := sin_encl2 _ (1633/2048) (iadd (3550473583/5000000000) (7209170631/10000000000) (imul_nn (7154951999/10000000000) (3577582899/5000000000) pt231.2 hd10.1 (by norm_num)) (imul_px (-54004833/10000000000) (54004833/10000000000) pt231.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7041270411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7209170631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1614164359/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (834874619/5000000000) := imul_nn (1614164359/10000000000) (834874619/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (826939029/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (427391169/2500000000) := imul_nn (826939029/5000000000) (427391169/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2754204077/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3241002383/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (25462579/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (490320753/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp136 rp137 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (6868771008928249693/204800000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226033/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1091/512) (8335/1048576) (by norm_num) hx11
  have hc11r : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1311220931/2500000000) := cos_encl2 _ (1091/512) (isub (-268987037/500000000) (-1311220931/2500000000) (imul_py (-1328099037/2500000000) (-1328057079/2500000000) pt232.1 hd11.1 (by norm_num)) (imul_px (-4209037/625000000) (4209037/625000000) pt232.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257221883/5000000000) := sin_encl2 _ (1091/512) (iadd (2107430239/2500000000) (4257221883/5000000000) (imul_nn (2117987133/2500000000) (847221619/1000000000) pt232.2 hd11.1 (by norm_num)) (imul_nx (-5278447/1250000000) (5278447/1250000000) pt232.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1311220931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4257221883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1201963289/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-14376039/125000000) := imul_px (-1201963289/10000000000) (-14376039/125000000) hp11 hc11 (by norm_num)
  have hi11 : (1848445131/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1902331233/10000000000) := imul_nn (1848445131/10000000000) (1902331233/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (388060197/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2090919263/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2357696711/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2882972739/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp139 rp140 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (14236030196630083927/409600000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1751067/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6857/2048) (4325/524288) (by norm_num) hx12
  have hc12r : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9770187773/10000000000) := cos_encl2 _ (6857/2048) (isub (-9804357093/10000000000) (-9770187773/10000000000) (imul_py (-305857467/312500000) (-4893552961/5000000000) pt233.1 hd12.1 (by norm_num)) (imul_nx (-16918149/10000000000) (16918149/10000000000) pt233.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-394010767/2000000000) := sin_encl2 _ (6857/2048) (iadd (-532900581/2500000000) (-394010767/2000000000) (imul_py (-2050862971/10000000000) (-512698297/2500000000) pt233.2 hd12.1 (by norm_num)) (imul_nx (-80739353/10000000000) (80739353/10000000000) pt233.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9770187773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-394010767/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-414916897/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-126725273/625000000) := imul_px (-414916897/2000000000) (-126725273/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-451043253/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-408844727/10000000000) := imul_px (-451043253/10000000000) (-408844727/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-522343697/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (12662979/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (953326729/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (618532003/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp142 rp143 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (14694594868891771671/409600000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4675687/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4575/1024) (9113/1048576) (by norm_num) hx13
  have hc13r : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29217759/125000000) := cos_encl2 _ (4575/1024) (isub (-2506154431/10000000000) (-29217759/125000000) (imul_py (-2421833307/10000000000) (-605435461/2500000000) pt234.1 hd13.1 (by norm_num)) (imul_nx (-21080281/2500000000) (21080281/2500000000) pt234.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4840445447/5000000000) := sin_encl2 _ (4575/1024) (iadd (-972335281/1000000000) (-4840445447/5000000000) (imul_py (-4851152529/5000000000) (-4850969323/5000000000) pt234.2 hd13.1 (by norm_num)) (imul_nx (-2630969/1250000000) (2630969/1250000000) pt234.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-29217759/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4840445447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-504421431/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-461125639/10000000000) := imul_px (-504421431/10000000000) (-461125639/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-489262301/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-190984317/1000000000) := imul_px (-489262301/2500000000) (-190984317/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-128345641/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-49726343/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-25197873/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (282142421/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp145 rp146 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (188989493017005491/5120000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5781519/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5637/1024) (9231/1048576) (by norm_num) hx14
  have hc14r : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436573857/2000000000) := cos_encl2 _ (5637/1024) (isub (7058981451/10000000000) (1436573857/2000000000) (imul_nn (3560393699/5000000000) (3560531669/5000000000) pt235.1 hd14.1 (by norm_num)) (imul_nx (-61805947/10000000000) (61805947/10000000000) pt235.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2717873/3906250) := sin_encl2 _ (5637/1024) (iadd (-708340561/1000000000) (-2717873/3906250) (imul_py (-7020716271/10000000000) (-7020444219/10000000000) pt235.2 hd14.1 (by norm_num)) (imul_px (-62689339/10000000000) (62689339/10000000000) pt235.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436573857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2717873/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (332198387/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (345070839/2500000000) := imul_nn (332198387/2500000000) (345070839/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-272234019/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1309738503/10000000000) := imul_px (-272234019/2000000000) (-1309738503/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (15101421/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (245618153/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1411565841/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-745453661/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp148 rp149 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (15514419602109181559/409600000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (205667/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (383/2048) (9571/1048576) (by norm_num) hx15
  have hc15r : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842612523/10000000000) := cos_encl2 _ (383/2048) (isub (4904131219/5000000000) (9842612523/10000000000) (imul_nn (2456308207/2500000000) (9825642133/10000000000) pt236.1 hd15.1 (by norm_num)) (imul_px (-1697039/1000000000) (1697039/1000000000) pt236.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948920211/10000000000) := sin_encl2 _ (383/2048) (iadd (442368341/2500000000) (1948920211/10000000000) (imul_nn (929579031/5000000000) (1859235513/10000000000) pt236.2 hd15.1 (by norm_num)) (imul_px (-44842349/5000000000) (44842349/5000000000) pt236.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9842612523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1948920211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1767447533/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2830569/15625000) := imul_nn (1767447533/10000000000) (2830569/15625000) hp15 hc15 (by norm_num)
  have hi15 : (63771771/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (44838121/1250000000) := imul_nn (63771771/2000000000) (44838121/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (2069475953/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (698509193/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-546353493/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-386748693/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp151 rp152 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (7942080394853162909/204800000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1133063/1048576) (1152505/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (279/256) (9721/1048576) (by norm_num) hx16
  have hc16r : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (941685701/2000000000) := cos_encl2 _ (279/256) (isub (2271925313/5000000000) (941685701/2000000000) (imul_nn (1156510041/2500000000) (4626238967/10000000000) pt237.1 hd16.1 (by norm_num)) (imul_px (-41094769/5000000000) (41094769/5000000000) pt237.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8908434729/10000000000) := sin_encl2 _ (279/256) (iadd (88222771/100000000) (8908434729/10000000000) (imul_nn (4432582713/5000000000) (8865546403/10000000000) pt237.2 hd16.1 (by norm_num)) (imul_px (-21444163/5000000000) (21444163/5000000000) pt237.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (941685701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8908434729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (786034329/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (832341049/10000000000) := imul_nn (786034329/10000000000) (832341049/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1526153307/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (78740241/500000000) := imul_nn (1526153307/10000000000) (78740241/500000000) hp16 hs16 (by norm_num)
  have hS16 : (1427755141/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3626377821/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (433446321/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1188056127/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp154 rp155 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (4057869812023169051/102400000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1021029/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3969/2048) (4965/524288) (by norm_num) hx17
  have hc17r : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3501411863/10000000000) := cos_encl2 _ (3969/2048) (isub (-3678347003/10000000000) (-3501411863/10000000000) (imul_py (-3589959921/10000000000) (-717959789/2000000000) pt238.1 hd17.1 (by norm_num)) (imul_px (-44193541/5000000000) (44193541/5000000000) pt238.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367387883/10000000000) := sin_encl2 _ (3969/2048) (iadd (9298975627/10000000000) (9367387883/10000000000) (imul_nn (4666486249/5000000000) (2333347753/2500000000) pt238.2 hd17.1 (by norm_num)) (imul_nx (-33996871/10000000000) (33996871/10000000000) pt238.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3501411863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9367387883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-626069533/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-582907133/10000000000) := imul_px (-626069533/10000000000) (-582907133/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (387018111/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (797183647/5000000000) := imul_nn (387018111/2500000000) (797183647/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2229440749/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (95108459/312500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (396303753/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2782423421/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2755339/16777216) := rpow_mid 18 (by norm_num) rp157 rp158 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (2069867475122717287/51200000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860055/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2803/1024) (10217/1048576) (by norm_num) hx18
  have hc18r : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577531283/5000000000) := cos_encl2 _ (2803/1024) (isub (-4616077691/5000000000) (-4577531283/5000000000) (imul_py (-9193827189/10000000000) (-9193390759/10000000000) pt239.1 hd18.1 (by norm_num)) (imul_px (-38328193/10000000000) (38328193/10000000000) pt239.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005806023/2500000000) := sin_encl2 _ (2803/1024) (iadd (3843873747/10000000000) (1005806023/2500000000) (imul_nn (1966727777/5000000000) (786728457/2000000000) pt239.2 hd18.1 (by norm_num)) (imul_nx (-89581807/10000000000) (89581807/10000000000) pt239.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4577531283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1005806023/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1516206133/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-734985393/5000000000) := imul_px (-1516206133/10000000000) (-734985393/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (617186619/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (330369063/5000000000) := imul_nn (617186619/10000000000) (330369063/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (89154327/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (786749951/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (324838173/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3443161547/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (650801/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1331893/8388608) := rpow_mid 19 (by norm_num) rp160 rp161 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (16868690911639143771/409600000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (918571/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1789/512) (2603/262144) (by norm_num) hx19
  have hc19r : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870042181/2000000000) := cos_encl2 _ (1789/512) (isub (-117740573/125000000) (-1870042181/2000000000) (imul_py (-2346239927/2500000000) (-9384497037/10000000000) pt240.1 hd19.1 (by norm_num)) (imul_nx (-8571533/2500000000) (8571533/2500000000) pt240.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-335954221/1000000000) := sin_encl2 _ (1789/512) (iadd (-1773045649/5000000000) (-335954221/1000000000) (imul_py (-3452901867/10000000000) (-3452731641/10000000000) pt240.2 hd19.1 (by norm_num)) (imul_nx (-93189431/10000000000) (93189431/10000000000) pt240.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1870042181/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-335954221/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-186941439/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1450807239/10000000000) := imul_px (-186941439/1250000000) (-1450807239/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-112605433/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-260638407/5000000000) := imul_px (-112605433/2000000000) (-260638407/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-12223389/156250000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (122692663/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2035678219/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2921884733/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2520063/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (80617/524288) := rpow_mid 20 (by norm_num) rp163 rp164 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (17162550195185417721/409600000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1101385/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8625/2048) (2615/262144) (by norm_num) hx20
  have hc20r : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294685657/625000000) := cos_encl2 _ (8625/2048) (isub (-1222550647/2500000000) (-294685657/625000000) (imul_py (-4802706029/10000000000) (-4802467071/10000000000) pt241.1 hd20.1 (by norm_num)) (imul_nx (-87496559/10000000000) (87496559/10000000000) pt241.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8722858243/10000000000) := sin_encl2 _ (8625/2048) (iadd (-8819112801/10000000000) (-8722858243/10000000000) (imul_py (-8771203727/10000000000) (-8770767317/10000000000) pt241.2 hd20.1 (by norm_num)) (imul_nx (-23954537/5000000000) (23954537/5000000000) pt241.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-294685657/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8722858243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-150388131/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2766499/39062500) := imul_px (-150388131/2000000000) (-2766499/39062500) hp20 hc20 (by norm_num)
  have hi20 : (-1356068453/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1310238379/10000000000) := imul_px (-1356068453/10000000000) (-1310238379/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1534237551/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-585531081/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (339804883/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (805823177/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2443445/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2502265/16777216) := rpow_mid 21 (by norm_num) rp185 rp186 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (17442069045712093649/409600000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5121187/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10023/2048) (10589/1048576) (by norm_num) hx21
  have hc21r : (68286033/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (238236117/1250000000) := cos_encl2 _ (10023/2048) (isub (68286033/400000000) (238236117/1250000000) (imul_nn (903236911/5000000000) (1806565939/10000000000) pt242.1 hd21.1 (by norm_num)) (imul_nx (-99322997/10000000000) (99322997/10000000000) pt242.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4926852937/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2454179327/2500000000) := sin_encl2 _ (10023/2048) (iadd (-4926852937/5000000000) (-2454179327/2500000000) (imul_py (-1229432793/1250000000) (-4917480419/5000000000) pt242.2 hd21.1 (by norm_num)) (imul_px (-1824353/1000000000) (1824353/1000000000) pt242.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (68286033/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (238236117/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4926852937/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2454179327/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (3884853/156250000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (284256887/10000000000) := imul_nn (3884853/156250000) (284256887/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1469646891/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-714856649/5000000000) := imul_px (-1469646891/10000000000) (-714856649/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1285606959/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-150637097/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-6320297/80000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (177669/9765625) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1186281/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2430559/16777216) := rpow_mid 22 (by norm_num) rp244 rp245 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (17708582215284389917/409600000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2912481/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2839/512) (5345/524288) (by norm_num) hx22
  have hc22r : (1831847057/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (233281101/312500000) := cos_encl2 _ (2839/512) (isub (1831847057/2500000000) (233281101/312500000) (imul_nn (3697999773/5000000000) (3698191957/5000000000) pt243.1 hd22.1 (by norm_num)) (imul_nx (-34305659/5000000000) (34305659/5000000000) pt243.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1361089889/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6654290713/10000000000) := sin_encl2 _ (2839/512) (iadd (-1361089889/2000000000) (-6654290713/10000000000) (imul_py (-6730044949/10000000000) (-6729695209/10000000000) pt243.2 hd22.1 (by norm_num)) (imul_px (-4712781/625000000) (4712781/625000000) pt243.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1831847057/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (233281101/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1361089889/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6654290713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (518103923/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (33796041/312500000) := imul_nn (518103923/5000000000) (33796041/312500000) hp22 hc22 (by norm_num)
  have hi22 : (-197184639/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-5881383/62500000) := imul_px (-197184639/2000000000) (-5881383/62500000) hp22 hs22 (by norm_num)
  have hS22 : (-249399113/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (390099559/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1387469/7812500) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-23721507/312500000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2306753/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1181981/8388608) := rpow_mid 23 (by norm_num) rp247 rp248 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (8981623181526346087/204800000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3227761/524288) (3238799/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6315/1024) (5519/524288) (by norm_num) hx23
  have hc23r : (4959908821/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310774233/312500000) := cos_encl2 _ (6315/1024) (isub (4959908821/5000000000) (310774233/312500000) (imul_nn (993202139/1000000000) (2483142927/2500000000) pt246.1 hd23.1 (by norm_num)) (imul_nx (-3050937/2500000000) (3050937/2500000000) pt246.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1263875231/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1054697443/10000000000) := sin_encl2 _ (6315/1024) (iadd (-1263875231/10000000000) (-1054697443/10000000000) (imul_py (-579659227/5000000000) (-57962711/500000000) pt246.2 hd23.1 (by norm_num)) (imul_px (-104556777/10000000000) (104556777/10000000000) pt246.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4959908821/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (310774233/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1263875231/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1054697443/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1363907403/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1401249843/10000000000) := imul_nn (1363907403/10000000000) (1401249843/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-89041979/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-145013719/10000000000) := imul_px (-89041979/5000000000) (-145013719/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (111450829/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (2181448961/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-977022139/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-904101943/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-818043361/10000000000) (-51154189/1250000000) hM hS23 (by norm_num)
  have e2 := imul_px (-2734373923/1000000000) (-12645507889/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (31369870269/10000000000) (32228746389/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (1604043839/5000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (4793501247/2500000000) := iadd (1604043839/5000000000) (4793501247/2500000000) (iadd (-28161782591/10000000000) (-13054741401/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3117684567/2000000000) (15262952893/5000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (82993733/2500000000) (146553321/2000000000) hM hI23 (by norm_num)
  have f3 := icmul (-2047965517/5000000000) (-3335315537/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (18190971767/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (133944773/39062500) := isub (18190971767/10000000000) (133944773/39062500) (isub (1485565623/1000000000) (15096965427/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-131367173/2500000000) (-500809749/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-2492001519/10000000000) (-253535033/1250000000) hT hi23 (by norm_num)
  have hY := iadd (-3017470211/10000000000) (-2529090013/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (476918061/250000000) (2451032631/1250000000) hT hr23 (by norm_num)
  have v2 := imul_nx (6655903/1250000000) (13356297/2000000000) hM hi23 (by norm_num)
  have hYI := isub (3801988191/2000000000) (305547091/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-490131944567/2500000000) (-30603207089/156250000) hm hsq (by norm_num)
  have hwi := imul_nn (6993408203/2000000000) (1858499527/500000000) hT h2s (by norm_num)
  have g1 := imul_py (-5494378483/200000000) (-267135620507/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-41371119/625000000) (-253535033/5000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-137690431027/5000000000) (-267642690573/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (476918061/1000000000) (5208444341/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (28402463189/10000000000) (34913854653/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-30144674043/10000000000) (-724813089/312500000) g3 g4 (by norm_num)
  have hPR2 : (3474875937/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (19713020201/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8304245021/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (24700855111/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3474875937/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8304245021/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (5/8) (81/128) (57317/4096) (1181981/8388608) (3474875937/10000000000) (8304245021/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp109 rp110 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (19864558474050502719/2048000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790987/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (7001/2048) (1269/524288) (by norm_num) hx2
  have hc2r : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505681/2000000000) := cos_encl2 _ (7001/2048) (isub (-9625788603/10000000000) (-1922505681/2000000000) (imul_py (-9619172593/10000000000) (-1923828883/2000000000) pt249.1 hd2.1 (by norm_num)) (imul_nx (-661601/1000000000) (661601/1000000000) pt249.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2710117383/10000000000) := sin_encl2 _ (7001/2048) (iadd (-2756690371/10000000000) (-2710117383/10000000000) (imul_py (-2733407881/10000000000) (-2733399873/10000000000) pt249.2 hd2.1 (by norm_num)) (imul_nx (-2328249/1000000000) (2328249/1000000000) pt249.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2710117383/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1560388261/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6199290537/10000000000) := imul_px (-1560388261/2500000000) (-6199290537/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1787492941/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-873901451/5000000000) := imul_px (-1787492941/10000000000) (-873901451/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (939611739/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3800709463/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1787492941/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-873901451/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp112 rp113 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (31484580274768320713/2048000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943237/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1439/512) (3835/1048576) (by norm_num) hx3
  have hc3r : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590317419/625000000) := cos_encl2 _ (1439/512) (isub (-9468917027/10000000000) (-590317419/625000000) (imul_py (-9457029491/10000000000) (-59106039/62500000) pt250.1 hd3.1 (by norm_num)) (imul_px (-742971/625000000) (742971/625000000) pt250.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3284909601/10000000000) := sin_encl2 _ (1439/512) (iadd (3215712697/10000000000) (3284909601/10000000000) (imul_nn (3250300279/10000000000) (3250322019/10000000000) pt250.2 hd3.1 (by norm_num)) (imul_nx (-17293791/5000000000) (17293791/5000000000) pt250.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-590317419/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3284909601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-595675371/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2356389847/5000000000) := imul_px (-595675371/1250000000) (-2356389847/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (401133383/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1653189897/10000000000) := imul_nn (401133383/2500000000) (1653189897/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-251739003/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-912070231/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-182959409/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-18922601/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp115 rp116 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (39729116948127657843/2048000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (586127/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1135/2048) (5007/1048576) (by norm_num) hx4
  have hc4r : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528350627/10000000000) := cos_encl2 _ (1135/2048) (isub (1059749389/1250000000) (8528350627/10000000000) (imul_nn (4251562199/5000000000) (8503221341/10000000000) pt251.1 hd4.1 (by norm_num)) (imul_px (-12564643/5000000000) (12564643/5000000000) pt251.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060645751/2000000000) := sin_encl2 _ (1135/2048) (iadd (5221962187/10000000000) (1060645751/2000000000) (imul_nn (164455171/312500000) (526262547/1000000000) pt251.2 hd4.1 (by norm_num)) (imul_px (-8120657/2000000000) (8120657/2000000000) pt251.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528350627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1060645751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1763079649/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3585731059/10000000000) := imul_nn (1763079649/5000000000) (3585731059/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2171913321/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (278716731/1250000000) := imul_nn (2171913321/10000000000) (278716731/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (1259601643/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (668415207/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (248619239/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2135120843/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp118 rp119 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (92248152826931832939/4096000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481285/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7531/2048) (699/131072) (by norm_num) hx5
  have hc5r : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572011141/10000000000) := cos_encl2 _ (7531/2048) (isub (-345062899/400000000) (-8572011141/10000000000) (imul_py (-8599352951/10000000000) (-1719846133/2000000000) pt252.1 hd5.1 (by norm_num)) (imul_nx (-6804881/2500000000) (6804881/2500000000) pt252.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5058098173/10000000000) := sin_encl2 _ (7531/2048) (iadd (-5149890539/10000000000) (-5058098173/10000000000) (imul_py (-5104030647/10000000000) (-1020791613/2000000000) pt252.2 hd5.1 (by norm_num)) (imul_nx (-11464973/2500000000) (11464973/2500000000) pt252.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572011141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5058098173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-788718853/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-386968477/1250000000) := imul_px (-788718853/2500000000) (-386968477/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1883397269/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-228339011/1250000000) := imul_px (-1883397269/10000000000) (-228339011/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-317836063/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-105521747/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (105556643/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (61681751/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp121 rp122 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (102698277497690894357/4096000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631303/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12757/2048) (1593/262144) (by norm_num) hx6
  have hc6r : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994308181/5000000000) := cos_encl2 _ (12757/2048) (isub (9981850209/10000000000) (4994308181/5000000000) (imul_nn (9985141101/10000000000) (998532547/1000000000) pt253.1 hd6.1 (by norm_num)) (imul_nx (-822723/2500000000) (822723/2500000000) pt253.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24043/500000) := sin_encl2 _ (12757/2048) (iadd (-602227909/10000000000) (-24043/500000) (imul_py (-108309791/2000000000) (-270769477/5000000000) pt253.2 hd6.1 (by norm_num)) (imul_px (-30339477/5000000000) (30339477/5000000000) pt253.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994308181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-24043/500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3212084961/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1629787559/5000000000) := imul_nn (3212084961/10000000000) (1629787559/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-49131107/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-77368581/5000000000) := imul_px (-49131107/2500000000) (-77368581/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (515282567/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (283748813/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-18193557/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (153671593/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp124 rp125 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (111533732013349841143/4096000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1099445/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/512) (3403/524288) (by norm_num) hx7
  have hc7r : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2511378579/5000000000) := cos_encl2 _ (1077/512) (isub (-2567344919/5000000000) (-2511378579/5000000000) (imul_py (-507877699/1000000000) (-2539335003/5000000000) pt254.1 hd7.1 (by norm_num)) (imul_px (-3494553/625000000) (3494553/625000000) pt254.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647256719/10000000000) := sin_encl2 _ (1077/512) (iadd (8581145549/10000000000) (8647256719/10000000000) (imul_nn (1722822081/2000000000) (8614291863/10000000000) pt254.2 hd7.1 (by norm_num)) (imul_nx (-4120607/1250000000) (4120607/1250000000) pt254.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2511378579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647256719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1521696869/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1466065469/10000000000) := imul_px (-1521696869/10000000000) (-1466065469/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (500940849/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2562667637/10000000000) := imul_nn (500940849/2000000000) (2562667637/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (527357983/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1371422661/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (120686823/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (271633923/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp127 rp128 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (119187350844409568617/4096000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4172895/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1017/256) (7263/1048576) (by norm_num) hx8
  have hc8r : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689580693/10000000000) := cos_encl2 _ (1017/256) (isub (-135841359/200000000) (-6689580693/10000000000) (imul_py (-3370452587/5000000000) (-6740743469/10000000000) pt255.1 hd8.1 (by norm_num)) (imul_nx (-6395347/1250000000) (6395347/1250000000) pt255.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1834904793/2500000000) := sin_encl2 _ (1017/256) (iadd (-3716589309/5000000000) (-1834904793/2500000000) (imul_py (-7386487491/10000000000) (-7386310299/10000000000) pt255.2 hd8.1 (by norm_num)) (imul_nx (-46691127/10000000000) (46691127/10000000000) pt255.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689580693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1834904793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1851701487/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1794370293/10000000000) := imul_px (-1851701487/10000000000) (-1794370293/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2026485601/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1968732453/10000000000) := imul_px (-2026485601/10000000000) (-1968732453/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-796985521/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-26434227/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (387250859/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (747606777/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp130 rp131 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (31484580274781618257/1024000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943237/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1439/256) (3835/524288) (by norm_num) hx9
  have hc9r : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1983012417/2500000000) := cos_encl2 _ (1439/256) (isub (1568380409/2000000000) (1983012417/2500000000) (imul_nn (7886870357/10000000000) (1971770339/2500000000) pt256.1 hd9.1 (by norm_num)) (imul_nx (-5621039/1250000000) (5621039/1250000000) pt256.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044911139/5000000000) := sin_encl2 _ (1439/256) (iadd (-620536973/1000000000) (-3044911139/5000000000) (imul_py (-6147678237/10000000000) (-6147513771/10000000000) pt256.2 hd9.1 (by norm_num)) (imul_px (-57691493/10000000000) (57691493/10000000000) pt256.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1983012417/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044911139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1952380839/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (401803897/2000000000) := imul_nn (1952380839/10000000000) (401803897/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1571688179/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-379042363/2500000000) := imul_px (-1571688179/10000000000) (-379042363/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (577697659/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1586071853/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-29610933/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-30742507/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp133 rp134 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (13197726977508608587/409600000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (843819/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (13/16) (8149/1048576) (by norm_num) hx10
  have hc10r : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (433329833/625000000) := cos_encl2 _ (13/16) (isub (6820226249/10000000000) (433329833/625000000) (imul_nn (3438323977/5000000000) (6876855623/10000000000) pt257.1 hd10.1 (by norm_num)) (imul_px (-11284341/2000000000) (11284341/2000000000) pt257.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656764991/5000000000) := sin_encl2 _ (13/16) (iadd (3603211941/5000000000) (3656764991/5000000000) (imul_nn (7259867311/10000000000) (7260086553/10000000000) pt257.2 hd10.1 (by norm_num)) (imul_px (-53443429/10000000000) (53443429/10000000000) pt257.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (433329833/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656764991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1588495489/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (411035007/2500000000) := imul_nn (1588495489/10000000000) (411035007/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1678444587/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1734312191/10000000000) := imul_nn (1678444587/10000000000) (1734312191/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2743890807/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3230211881/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (494007267/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (241437379/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp136 rp137 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (68720081675465262289/2048000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2242227/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1099/512) (8525/1048576) (by norm_num) hx11
  have hc11r : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343936057/2500000000) := cos_encl2 _ (1099/512) (isub (-5512317181/10000000000) (-1343936057/2500000000) (imul_py (-5444120667/10000000000) (-2721970371/5000000000) pt258.1 hd11.1 (by norm_num)) (imul_px (-34098257/5000000000) (34098257/5000000000) pt258.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686488059/2000000000) := sin_encl2 _ (1099/512) (iadd (2085910217/2500000000) (1686488059/2000000000) (imul_nn (838790197/1000000000) (8388179193/10000000000) pt258.2 hd11.1 (by norm_num)) (imul_nx (-22130551/5000000000) (22130551/5000000000) pt258.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1343936057/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1686488059/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-24631681/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-589388919/5000000000) := imul_px (-24631681/200000000) (-589388919/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (365913947/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (235501211/1250000000) := imul_nn (365913947/2000000000) (235501211/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1512306757/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2051434043/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1161788501/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (712439801/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp139 rp140 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (142427394445845089971/4096000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759711/524288) (1768481/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6891/2048) (4385/524288) (by norm_num) hx12
  have hc12r : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866596867/5000000000) := cos_encl2 _ (6891/2048) (isub (-4885276831/5000000000) (-4866596867/5000000000) (imul_py (-4876022121/5000000000) (-4875851577/5000000000) pt259.1 hd12.1 (by norm_num)) (imul_nx (-925471/500000000) (925471/500000000) pt259.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1065709431/5000000000) := sin_encl2 _ (6891/2048) (iadd (-2294623077/10000000000) (-1065709431/5000000000) (imul_py (-276632459/1250000000) (-2212982267/10000000000) pt259.2 hd12.1 (by norm_num)) (imul_nx (-16312681/2000000000) (16312681/2000000000) pt259.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866596867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1065709431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2067431739/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-403985401/2000000000) := imul_px (-2067431739/10000000000) (-403985401/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-485538153/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-442332767/10000000000) := imul_px (-485538153/10000000000) (-442332767/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-277562491/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (15753519/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1838038849/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2407426437/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp142 rp143 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (147015202321569152883/4096000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693799/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9185/2048) (8921/1048576) (by norm_num) hx13
  have hc13r : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355289/5000000000) := cos_encl2 _ (9185/2048) (isub (-1169280739/5000000000) (-1086355289/5000000000) (imul_py (-1127838423/5000000000) (-225559521/1000000000) pt260.1 hd13.1 (by norm_num)) (imul_nx (-10360579/1250000000) (10360579/1250000000) pt260.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861365861/5000000000) := sin_encl2 _ (9185/2048) (iadd (-9761465677/10000000000) (-4861365861/5000000000) (imul_py (-974227499/1000000000) (-9741922409/10000000000) pt260.2 hd13.1 (by norm_num)) (imul_nx (-19190687/10000000000) (19190687/10000000000) pt260.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4861365861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-470689481/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-53578959/1250000000) := imul_px (-470689481/10000000000) (-53578959/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1964720299/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-479524379/2500000000) := imul_px (-1964720299/10000000000) (-479524379/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1025814463/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-198562317/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-2533629/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (489328921/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp145 rp146 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (1890785612018799743/51200000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5780865/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11309/2048) (9343/1048576) (by norm_num) hx14
  have hc14r : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (114085359/156250000) := cos_encl2 _ (11309/2048) (isub (3589125381/5000000000) (114085359/156250000) (imul_nn (723971317/1000000000) (905000071/1250000000) pt261.1 hd14.1 (by norm_num)) (imul_nx (-7682801/1250000000) (7682801/1250000000) pt261.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-683321559/1000000000) := sin_encl2 _ (11309/2048) (iadd (-3481254409/5000000000) (-683321559/1000000000) (imul_py (-1379599823/2000000000) (-6897725293/10000000000) pt261.2 hd14.1 (by norm_num)) (imul_px (-64509703/10000000000) (64509703/10000000000) pt261.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (114085359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-683321559/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1351244987/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (701536351/5000000000) := imul_nn (1351244987/10000000000) (701536351/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1337938177/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-257259007/2000000000) := imul_px (-1337938177/10000000000) (-257259007/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (81357631/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (251487017/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1464619627/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-398483057/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp148 rp149 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (155217313376521549907/4096000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (205081/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (419/2048) (9447/1048576) (by norm_num) hx15
  have hc15r : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809747887/10000000000) := cos_encl2 _ (419/2048) (isub (1954548533/2000000000) (9809747887/10000000000) (imul_nn (4895523293/5000000000) (4895721983/5000000000) pt262.1 hd15.1 (by norm_num)) (imul_px (-18303921/10000000000) (18303921/10000000000) pt262.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1059935203/5000000000) := sin_encl2 _ (419/2048) (iadd (1943358637/10000000000) (1059935203/5000000000) (imul_nn (1015786647/5000000000) (2031655749/10000000000) pt262.2 hd15.1 (by norm_num)) (imul_px (-88214657/10000000000) (88214657/10000000000) pt262.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9809747887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1059935203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (880523437/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (45137883/250000000) := imul_nn (880523437/5000000000) (45137883/250000000) hp15 hc15 (by norm_num)
  have hi15 : (350192957/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (78033779/2000000000) := imul_nn (350192957/10000000000) (78033779/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1043238699/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (702865847/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-111442667/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-406797219/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp151 rp152 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (79458233896281853457/2048000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152051/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2269/2048) (9677/1048576) (by norm_num) hx16
  have hc16r : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4547899609/10000000000) := cos_encl2 _ (2269/2048) (isub (438255853/1000000000) (4547899609/10000000000) (imul_nn (558141749/1250000000) (4465324147/10000000000) pt263.1 hd16.1 (by norm_num)) (imul_px (-41287731/5000000000) (41287731/5000000000) pt263.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449444187/500000000) := sin_encl2 _ (2269/2048) (iadd (4453042187/5000000000) (449444187/500000000) (imul_nn (447364677/500000000) (4473837287/5000000000) pt263.2 hd16.1 (by norm_num)) (imul_px (-20604583/5000000000) (20604583/5000000000) pt263.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4547899609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (449444187/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (189533159/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (40198163/500000000) := imul_nn (189533159/2500000000) (40198163/500000000) hp16 hc16 (by norm_num)
  have hi16 : (154065101/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1589026341/10000000000) := imul_nn (154065101/1000000000) (1589026341/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1422305017/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (451928331/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (21311217/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (591114561/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp154 rp155 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (40597822310304063623/1024000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2061387/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4007/2048) (9803/1048576) (by norm_num) hx17
  have hc17r : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459465853/1250000000) := cos_encl2 _ (4007/2048) (isub (-1924564561/5000000000) (-459465853/1250000000) (imul_py (-1881255093/5000000000) (-23514661/62500000) pt264.1 hd17.1 (by norm_num)) (imul_px (-10827367/1250000000) (10827367/1250000000) pt264.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9300352879/10000000000) := sin_encl2 _ (4007/2048) (iadd (9229597549/10000000000) (9300352879/10000000000) (imul_nn (4632386383/5000000000) (4632588831/5000000000) pt264.2 hd17.1 (by norm_num)) (imul_nx (-35175217/10000000000) (35175217/10000000000) pt264.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-459465853/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9300352879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-655137341/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-611926693/10000000000) := imul_px (-655137341/10000000000) (-611926693/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1536522539/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (316591533/2000000000) := imul_nn (1536522539/10000000000) (316591533/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2189472693/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (600699991/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1962746879/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2765186787/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2755339/16777216) := rpow_mid 18 (by norm_num) rp157 rp158 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (20708429755910069251/512000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880013/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5645/2048) (10227/1048576) (by norm_num) hx18
  have hc18r : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922997189/1000000000) := cos_encl2 _ (5645/2048) (isub (-465185761/500000000) (-922997189/1000000000) (imul_py (-9267063939/10000000000) (-9266623171/10000000000) pt265.1 hd18.1 (by norm_num)) (imul_px (-36651281/10000000000) (36651281/10000000000) pt265.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (962061417/2500000000) := sin_encl2 _ (5645/2048) (iadd (366729937/1000000000) (962061417/2500000000) (imul_nn (3757683151/10000000000) (3757861887/10000000000) pt265.2 hd18.1 (by norm_num)) (imul_nx (-90383781/10000000000) (90383781/10000000000) pt265.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-922997189/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (962061417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-381989619/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-296399701/2000000000) := imul_px (-381989619/2500000000) (-296399701/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (294417591/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (158000311/2500000000) := imul_nn (294417591/5000000000) (158000311/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (661514217/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (30430029/200000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2551582061/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3397188031/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (650801/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1331893/8388608) := rpow_mid 19 (by norm_num) rp160 rp161 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (168766408968828906183/4096000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3673503/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7195/2048) (10337/1048576) (by norm_num) hx19
  have hc19r : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29003941/31250000) := cos_encl2 _ (7195/2048) (isub (-4676651639/5000000000) (-29003941/31250000) (imul_py (-372700343/400000000) (-9317055823/10000000000) pt266.1 hd19.1 (by norm_num)) (imul_nx (-35794703/10000000000) (35794703/10000000000) pt266.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221184553/625000000) := sin_encl2 _ (7195/2048) (iadd (-930708933/2500000000) (-221184553/625000000) (imul_py (-907745627/2500000000) (-453850759/1250000000) pt266.2 hd19.1 (by norm_num)) (imul_nx (-11481653/1250000000) (11481653/1250000000) pt266.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-29003941/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-221184553/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-742530773/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-72005439/500000000) := imul_px (-742530773/5000000000) (-72005439/500000000) hp19 hc19 (by norm_num)
  have hi19 : (-591089589/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-137278679/2500000000) := imul_px (-591089589/10000000000) (-137278679/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-823547329/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (8139267/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (245061559/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (569614663/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2520063/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (80617/524288) := rpow_mid 20 (by norm_num) rp163 rp164 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (171706386723240109533/4096000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2223769/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4333/1024) (5273/524288) (by norm_num) hx20
  have hc20r : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4536760811/10000000000) := cos_encl2 _ (4333/1024) (isub (-18419239/39062500) (-4536760811/10000000000) (imul_py (-925231997/2000000000) (-462592601/1000000000) pt267.1 hd20.1 (by norm_num)) (imul_nx (-89165199/10000000000) (89165199/10000000000) pt267.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818611859/10000000000) := sin_encl2 _ (4333/1024) (iadd (-2228028747/2500000000) (-8818611859/10000000000) (imul_py (-4432793809/5000000000) (-8865139229/10000000000) pt267.2 hd20.1 (by norm_num)) (imul_nx (-4652737/1000000000) (4652737/1000000000) pt267.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4536760811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818611859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-725050679/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-681455317/10000000000) := imul_px (-725050679/10000000000) (-681455317/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-342592227/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1324621287/10000000000) := imul_px (-342592227/2500000000) (-1324621287/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-193574751/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-600062647/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (147530891/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (380863007/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2443445/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2502265/16777216) := rpow_mid 21 (by norm_num) rp185 rp186 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (174502892562939443477/4096000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5142127/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (629/128) (10641/1048576) (by norm_num) hx21
  have hc21r : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2102515877/10000000000) := cos_encl2 _ (629/128) (isub (1903565229/10000000000) (2102515877/10000000000) (imul_nn (2002988981/10000000000) (16024737/80000000) pt268.1 hd21.1 (by norm_num)) (imul_nx (-12427969/1250000000) (12427969/1250000000) pt268.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977649533/1000000000) := sin_encl2 _ (629/128) (iadd (-4908827381/5000000000) (-977649533/1000000000) (imul_py (-4898663643/5000000000) (-4898411403/5000000000) pt268.2 hd21.1 (by norm_num)) (imul_px (-5081869/2500000000) (5081869/2500000000) pt268.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2102515877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-977649533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (277236517/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (31358313/1000000000) := imul_nn (277236517/10000000000) (31358313/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-146426999/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-711927671/5000000000) := imul_px (-146426999/1000000000) (-711927671/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1271361491/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-286479517/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-437073213/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (49798343/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1186281/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2430559/16777216) := rpow_mid 22 (by norm_num) rp244 rp245 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (177169280299084548241/4096000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824947/1048576) (5846605/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5699/1024) (10829/1048576) (by norm_num) hx22
  have hc22r : (298580531/400000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1900189977/2500000000) := cos_encl2 _ (5699/1024) (isub (298580531/400000000) (1900189977/2500000000) (imul_nn (7532435739/10000000000) (1883209361/2500000000) pt269.1 hd22.1 (by norm_num)) (imul_nx (-2122577/312500000) (2122577/312500000) pt269.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1330950183/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-812351481/1250000000) := sin_encl2 _ (5699/1024) (iadd (-1330950183/2000000000) (-812351481/1250000000) (imul_py (-6576956747/10000000000) (-102759469/156250000) pt269.2 hd22.1 (by norm_num)) (imul_px (-9724271/1250000000) (9724271/1250000000) pt269.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (298580531/400000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1900189977/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1330950183/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-812351481/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1055599483/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (550570947/5000000000) := imul_nn (1055599483/10000000000) (550570947/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-964091107/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-7352273/80000000) := imul_px (-964091107/10000000000) (-7352273/80000000) hp22 hs22 (by norm_num)
  have hS22 : (-26970251/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (814662377/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1838237533/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-819437439/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2306753/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1181981/8388608) := rpow_mid 23 (by norm_num) rp247 rp248 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (89858560987178491651/2048000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3238597/524288) (3249467/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (99/16) (5435/524288) (by norm_num) hx23
  have hc23r : (9943817637/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982080279/5000000000) := cos_encl2 _ (99/16) (isub (9943817637/10000000000) (4982080279/5000000000) (imul_nn (2488430417/2500000000) (9954256527/10000000000) pt270.1 hd23.1 (by norm_num)) (imul_nx (-9904031/10000000000) (9904031/10000000000) pt270.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-264645959/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26629753/312500000) := sin_encl2 _ (99/16) (iadd (-264645959/2500000000) (-26629753/312500000) (imul_py (-477696817/5000000000) (-477671149/5000000000) pt270.2 hd23.1 (by norm_num)) (imul_px (-51595101/5000000000) (51595101/5000000000) pt270.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9943817637/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4982080279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-264645959/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-26629753/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1367207239/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (87748829/625000000) := imul_nn (1367207239/10000000000) (87748829/625000000) hp23 hc23 (by norm_num)
  have hi23 : (-149157761/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-14645639/1250000000) := imul_px (-149157761/10000000000) (-14645639/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (1151445231/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (2218643641/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-993697647/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-936602551/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (140341/1048576) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1150955/8388608) := rpow_mid 24 (by norm_num) rp272 rp273 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (182156511393999056317/4096000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (2005/4096) (2091/4096) hx24r (by norm_num)
  have hd24 := dtrig _ (1/2) (43/4096) (by norm_num) hx24
  have hc24r : (34082077/39062500) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8826155937/10000000000) := cos_encl2 _ (1/2) (isub (34082077/39062500) (8826155937/10000000000) (imul_nn (877534203/1000000000) (8775825619/10000000000) pt271.1 hd24.1 (by norm_num)) (imul_px (-25165159/5000000000) (25165159/5000000000) pt271.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4701862171/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (152699513/312500000) := sin_encl2 _ (1/2) (iadd (4701862171/10000000000) (152699513/312500000) (imul_nn (5992489/12500000) (4794255387/10000000000) pt271.2 hd24.1 (by norm_num)) (imul_px (-92129029/10000000000) (92129029/10000000000) pt271.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (34082077/39062500) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8826155937/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4701862171/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (152699513/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (58387607/500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1210988559/10000000000) := imul_nn (58387607/500000000) (1210988559/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (314647693/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (670434067/10000000000) := imul_nn (314647693/5000000000) (670434067/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2319197371/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (17148161/50000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-339524977/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-66542121/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (68381/524288) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2243923/16777216) := rpow_mid 25 (by norm_num) rp274 rp275 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (23062038206739564019/512000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (278031/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1097/1024) (2801/262144) (by norm_num) hx25
  have hc25r : (4695862573/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (30523283/62500000) := cos_encl2 _ (1097/1024) (isub (4695862573/10000000000) (30523283/62500000) (imul_nn (4789657211/10000000000) (2394965321/5000000000) pt179.1 hd25.1 (by norm_num)) (imul_px (-46897319/5000000000) (46897319/5000000000) pt179.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1745301101/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8829367107/10000000000) := sin_encl2 _ (1097/1024) (iadd (1745301101/2000000000) (8829367107/10000000000) (imul_nn (8777685757/10000000000) (1755637371/2000000000) pt179.2 hd25.1 (by norm_num)) (imul_px (-12795063/2500000000) (12795063/2500000000) pt179.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4695862573/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (30523283/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1745301101/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8829367107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (306232241/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (653189629/10000000000) := imul_nn (306232241/5000000000) (653189629/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1138166757/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (295228063/2500000000) := imul_nn (1138166757/10000000000) (295228063/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (2931661853/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4082821829/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-219933151/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (114342971/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-765529093/5000000000) (-538234793/5000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-1539532057/5000000000) (800400797/625000000) hT hI25 (by norm_num)
  have e3 := icmul (306232241/200000000) (653189629/400000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (42805959/40000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (28059683891/10000000000) := iadd (42805959/40000000) (28059683891/10000000000) (iadd (-46101223/100000000) (5864971583/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20511970511/5000000000) (28579752803/5000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-343028913/10000000000) (20618733/2500000000) hM hI25 (by norm_num)
  have f3 := icmul (1138166757/400000000) (295228063/100000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (1141865979/1000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (14524182797/5000000000) := isub (1141865979/1000000000) (14524182797/5000000000) (isub (4094146609/1000000000) (57502534519/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-244946111/10000000000) (-224889301/10000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (15926832033/10000000000) (2066596441/1250000000) hT hi25 (by norm_num)
  have hY := iadd (7840942961/5000000000) (16307882227/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4285232753/5000000000) (4572327403/5000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-88568419/2000000000) (-208960303/5000000000) hM hi25 (by norm_num)
  have hYI := isub (140443533/156250000) (9587496901/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-200947/1024) (-1960449653267/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (34983520507/10000000000) (119/32) hT h2s (by norm_num)
  have g1 := imul_py (-25636034449/2000000000) (-120070578137/10000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (497713501/1250000000) (2195758719/5000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-124198464237/10000000000) (-115679060699/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (267827047/1250000000) (2429048933/10000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-46347807481/2000000000) (-55782965603/2500000000) hw hi25 (by norm_num)
  have hZI := isub (56318619697/2500000000) (117084043169/5000000000) g3 g4 (by norm_num)
  have hPR2 : (426710751/2000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (9916572031/5000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1843956567/2500000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (12667366413/5000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (426710751/2000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1843956567/2500000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (5/8) (81/128) (14) (2243923/16777216) (426710751/2000000000) (1843956567/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp187 rp188 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (1985520098711295603/204800000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447793/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (437/128) (305/131072) (by norm_num) hx2
  have hc2r : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9624803521/10000000000) := cos_encl2 _ (437/128) (isub (-4818676919/5000000000) (-9624803521/10000000000) (imul_py (-4815545859/5000000000) (-9631065641/10000000000) pt223.1 hd2.1 (by norm_num)) (imul_nx (-156553/250000000) (156553/250000000) pt223.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533738273/2000000000) := sin_encl2 _ (437/128) (iadd (-1356760543/5000000000) (-533738273/2000000000) (imul_py (-2691109869/10000000000) (-1345551291/5000000000) pt223.2 hd2.1 (by norm_num)) (imul_nx (-22411217/10000000000) (22411217/10000000000) pt223.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9624803521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-533738273/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3107651887/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3086842193/5000000000) := imul_px (-3107651887/5000000000) (-3086842193/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1749998821/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-42794791/250000000) := imul_px (-1749998821/10000000000) (-42794791/250000000) hp2 hs2 (by norm_num)
  have hS2 : (1892348113/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1913157807/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1749998821/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-42794791/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp189 rp190 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (3146974900887131381/204800000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1467735/524288) (1471657/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5741/2048) (1961/524288) (by norm_num) hx3
  have hc3r : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420488033/10000000000) := cos_encl2 _ (5741/2048) (isub (-4722692969/5000000000) (-9420488033/10000000000) (imul_py (-4716484989/5000000000) (-9432903993/10000000000) pt224.1 hd3.1 (by norm_num)) (imul_px (-310399/250000000) (310399/250000000) pt224.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3354781811/10000000000) := sin_encl2 _ (5741/2048) (iadd (51315533/156250000) (3354781811/10000000000) (imul_nn (3319476351/10000000000) (829874893/2500000000) pt224.2 hd3.1 (by norm_num)) (imul_nx (-35282239/10000000000) (35282239/10000000000) pt224.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9420488033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3354781811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4712935809/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4660338589/10000000000) := imul_px (-4712935809/10000000000) (-4660338589/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1624698901/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1673925389/10000000000) := imul_nn (1624698901/10000000000) (1673925389/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-928239583/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-33360919/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1566249/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-37866251/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp191 rp192 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (3971040197425255191/204800000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566531/1048576) (576253/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (279/512) (4861/1048576) (by norm_num) hx4
  have hc4r : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8575707681/10000000000) := cos_encl2 _ (279/512) (isub (8527556219/10000000000) (8575707681/10000000000) (imul_nn (2137896501/2500000000) (1068959737/1250000000) pt225.1 hd4.1 (by norm_num)) (imul_px (-4805957/2000000000) (4805957/2000000000) pt225.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (326447299/625000000) := sin_encl2 _ (279/512) (iadd (128595329/250000000) (326447299/625000000) (imul_nn (2591728561/5000000000) (2591756411/5000000000) pt225.2 hd4.1 (by norm_num)) (imul_px (-19821981/5000000000) (19821981/5000000000) pt225.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8575707681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (326447299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (140342667/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (356680237/1000000000) := imul_nn (140342667/400000000) (356680237/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (2116363817/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1086205867/5000000000) := imul_nn (2116363817/10000000000) (1086205867/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (645081773/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (546555879/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1991063897/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2134545483/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp193 rp194 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (9220469800329613743/409600000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (959719/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7509/2048) (1433/262144) (by norm_num) hx5
  have hc5r : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4313080241/5000000000) := cos_encl2 _ (7509/2048) (isub (-8681078613/10000000000) (-4313080241/5000000000) (imul_py (-2163421049/2500000000) (-8653554899/10000000000) pt226.1 hd5.1 (by norm_num)) (imul_nx (-27394417/10000000000) (27394417/10000000000) pt226.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496398217/1000000000) := sin_encl2 _ (7509/2048) (iadd (-1011733421/2000000000) (-496398217/1000000000) (imul_py (-1252840519/2500000000) (-5011287199/10000000000) pt226.2 hd5.1 (by norm_num)) (imul_nx (-47305029/10000000000) (47305029/10000000000) pt226.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4313080241/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-496398217/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3135139689/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3076378183/10000000000) := imul_px (-3135139689/10000000000) (-3076378183/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-228364883/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1770322553/10000000000) := imul_px (-228364883/1250000000) (-1770322553/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-554812597/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-85899697/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (164144833/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (36422293/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp195 rp196 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (10264989999202176209/409600000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628255/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12733/2048) (1569/262144) (by norm_num) hx6
  have hc6r : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (199644703/200000000) := cos_encl2 _ (12733/2048) (isub (9974173537/10000000000) (199644703/200000000) (imul_nn (9978114979/10000000000) (2494573427/2500000000) pt227.1 hd6.1 (by norm_num)) (imul_nx (-1970721/5000000000) (1970721/5000000000) pt227.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119758029/2000000000) := sin_encl2 _ (12733/2048) (iadd (-179561827/2500000000) (-119758029/2000000000) (imul_py (-5268197/80000000) (-164628207/2500000000) pt227.2 hd6.1 (by norm_num)) (imul_px (-59722683/10000000000) (59722683/10000000000) pt227.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (199644703/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-119758029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1582499347/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3212211809/10000000000) := imul_nn (1582499347/5000000000) (3212211809/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-115563421/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-7600309/400000000) := imul_px (-115563421/5000000000) (-7600309/400000000) hp6 hs6 (by norm_num)
  have hS6 : (2610186097/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2868613021/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-66982009/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (34843041/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp197 rp198 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (11148119243932537291/409600000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185593/1048576) (2199175/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2141/1024) (6791/1048576) (by norm_num) hx7
  have hc7r : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912702629/10000000000) := cos_encl2 _ (2141/1024) (isub (-251260611/500000000) (-4912702629/10000000000) (imul_py (-496900953/1000000000) (-4968905319/10000000000) pt228.1 hd7.1 (by norm_num)) (imul_px (-5620269/1000000000) (5620269/1000000000) pt228.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (54439087/62500000) := sin_encl2 _ (2141/1024) (iadd (8645709313/10000000000) (54439087/62500000) (imul_nn (4338945309/5000000000) (1735614523/2000000000) pt228.2 hd7.1 (by norm_num)) (imul_nx (-6436261/2000000000) (6436261/2000000000) pt228.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4912702629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (54439087/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-733391781/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-706153771/5000000000) := imul_px (-733391781/5000000000) (-706153771/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2485475183/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2542391587/10000000000) := imul_nn (2485475183/10000000000) (2542391587/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (228680507/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1456305479/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1209246587/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (339575849/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp199 rp200 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (11913120592278423829/409600000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1039649/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (2027/512) (1825/262144) (by norm_num) hx8
  have hc8r : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1358063271/2000000000) := cos_encl2 _ (2027/512) (isub (-1723009047/2500000000) (-1358063271/2000000000) (imul_py (-3420629583/5000000000) (-6841093377/10000000000) pt229.1 hd8.1 (by norm_num)) (imul_nx (-25388511/5000000000) (25388511/5000000000) pt229.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7245834833/10000000000) := sin_encl2 _ (2027/512) (iadd (-7341266851/10000000000) (-7245834833/10000000000) (imul_py (-3646819609/5000000000) (-3646731233/5000000000) pt229.2 hd8.1 (by norm_num)) (imul_nx (-47627633/10000000000) (47627633/10000000000) pt229.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1358063271/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7245834833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-924338857/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1792040049/10000000000) := imul_px (-924338857/5000000000) (-1792040049/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-492294151/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-478064111/2500000000) := imul_px (-492294151/2500000000) (-478064111/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-705275179/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-33573457/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (44931657/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (201087587/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp201 rp202 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (3146974900888460509/102400000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5870941/1048576) (5886627/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5741/1024) (7843/1048576) (by norm_num) hx9
  have hc9r : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7843026297/10000000000) := cos_encl2 _ (5741/1024) (isub (7749124659/10000000000) (7843026297/10000000000) (imul_nn (7795966437/10000000000) (7796184519/10000000000) pt230.1 hd9.1 (by norm_num)) (imul_nx (-23420889/5000000000) (23420889/5000000000) pt230.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6204059909/10000000000) := sin_encl2 _ (5741/1024) (iadd (-6320860831/10000000000) (-6204059909/10000000000) (imul_py (-6262547961/10000000000) (-6262372779/10000000000) pt230.2 hd9.1 (by norm_num)) (imul_px (-5831287/1000000000) (5831287/1000000000) pt230.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7843026297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6204059909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1896447401/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (48816577/250000000) := imul_nn (1896447401/10000000000) (48816577/250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1573692489/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1518322883/10000000000) := imul_px (-1573692489/10000000000) (-1518322883/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (595586111/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (161692851/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1124375919/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-142794507/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp203 rp204 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (1319150999775752719/40960000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (413995/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1633/2048) (4053/524288) (by norm_num) hx10
  have hc10r : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7041270411/10000000000) := cos_encl2 _ (1633/2048) (isub (3465217939/5000000000) (7041270411/10000000000) (imul_nn (6985748773/10000000000) (1746489379/2500000000) pt231.1 hd10.1 (by norm_num)) (imul_px (-11062579/2000000000) (11062579/2000000000) pt231.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7209170631/10000000000) := sin_encl2 _ (1633/2048) (iadd (3550473583/5000000000) (7209170631/10000000000) (imul_nn (7154951999/10000000000) (3577582899/5000000000) pt231.2 hd10.1 (by norm_num)) (imul_px (-54004833/10000000000) (54004833/10000000000) pt231.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7041270411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7209170631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1585386711/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (819990437/5000000000) := imul_nn (1585386711/10000000000) (819990437/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (812196193/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (20988581/125000000) := imul_nn (812196193/5000000000) (20988581/125000000) hp10 hs10 (by norm_num)
  have hS10 : (2776558933/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (407113673/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (500016467/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (193022789/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp205 rp206 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (6868771008928249693/204800000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226033/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1091/512) (8335/1048576) (by norm_num) hx11
  have hc11r : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1311220931/2500000000) := cos_encl2 _ (1091/512) (isub (-268987037/500000000) (-1311220931/2500000000) (imul_py (-1328099037/2500000000) (-1328057079/2500000000) pt232.1 hd11.1 (by norm_num)) (imul_px (-4209037/625000000) (4209037/625000000) pt232.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257221883/5000000000) := sin_encl2 _ (1091/512) (iadd (2107430239/2500000000) (4257221883/5000000000) (imul_nn (2117987133/2500000000) (847221619/1000000000) pt232.2 hd11.1 (by norm_num)) (imul_nx (-5278447/1250000000) (5278447/1250000000) pt232.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1311220931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4257221883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-589827893/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-282184679/2500000000) := imul_px (-589827893/5000000000) (-282184679/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1814139819/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (373405089/2000000000) := imul_nn (1814139819/10000000000) (373405089/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1596903147/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (532042667/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1157078143/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (283213939/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp207 rp208 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (14236030196630083927/409600000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1751067/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6857/2048) (4325/524288) (by norm_num) hx12
  have hc12r : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9770187773/10000000000) := cos_encl2 _ (6857/2048) (isub (-9804357093/10000000000) (-9770187773/10000000000) (imul_py (-305857467/312500000) (-4893552961/5000000000) pt233.1 hd12.1 (by norm_num)) (imul_nx (-16918149/10000000000) (16918149/10000000000) pt233.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-394010767/2000000000) := sin_encl2 _ (6857/2048) (iadd (-532900581/2500000000) (-394010767/2000000000) (imul_py (-2050862971/10000000000) (-512698297/2500000000) pt233.2 hd12.1 (by norm_num)) (imul_nx (-80739353/10000000000) (80739353/10000000000) pt233.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9770187773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-394010767/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-50867461/250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-497155343/2500000000) := imul_px (-50867461/250000000) (-497155343/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-442371477/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-400984223/10000000000) := imul_px (-442371477/10000000000) (-400984223/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-437795293/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (8721831/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1871784809/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2431155167/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp209 rp210 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (14694594868891771671/409600000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4675687/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4575/1024) (9113/1048576) (by norm_num) hx13
  have hc13r : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29217759/125000000) := cos_encl2 _ (4575/1024) (isub (-2506154431/10000000000) (-29217759/125000000) (imul_py (-2421833307/10000000000) (-605435461/2500000000) pt234.1 hd13.1 (by norm_num)) (imul_nx (-21080281/2500000000) (21080281/2500000000) pt234.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4840445447/5000000000) := sin_encl2 _ (4575/1024) (iadd (-972335281/1000000000) (-4840445447/5000000000) (imul_py (-4851152529/5000000000) (-4850969323/5000000000) pt234.2 hd13.1 (by norm_num)) (imul_nx (-2630969/1250000000) (2630969/1250000000) pt234.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-29217759/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4840445447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-494414121/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-56497157/1250000000) := imul_px (-494414121/10000000000) (-56497157/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1918222943/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1871953331/10000000000) := imul_px (-1918222943/10000000000) (-1871953331/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-466104707/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-7810699/250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-23219067/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (139800459/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp211 rp212 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (188989493017005491/5120000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5781519/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5637/1024) (9231/1048576) (by norm_num) hx14
  have hc14r : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436573857/2000000000) := cos_encl2 _ (5637/1024) (isub (7058981451/10000000000) (1436573857/2000000000) (imul_nn (3560393699/5000000000) (3560531669/5000000000) pt235.1 hd14.1 (by norm_num)) (imul_nx (-61805947/10000000000) (61805947/10000000000) pt235.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2717873/3906250) := sin_encl2 _ (5637/1024) (iadd (-708340561/1000000000) (-2717873/3906250) (imul_py (-7020716271/10000000000) (-7020444219/10000000000) pt235.2 hd14.1 (by norm_num)) (imul_px (-62689339/10000000000) (62689339/10000000000) pt235.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436573857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2717873/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1301677597/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1352116527/10000000000) := imul_nn (1301677597/10000000000) (1352116527/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-666696651/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1283011397/10000000000) := imul_px (-666696651/5000000000) (-1283011397/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (369468183/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1039688567/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-344957859/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-723809561/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp213 rp214 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (15514419602109181559/409600000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (205667/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (383/2048) (9571/1048576) (by norm_num) hx15
  have hc15r : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842612523/10000000000) := cos_encl2 _ (383/2048) (isub (4904131219/5000000000) (9842612523/10000000000) (imul_nn (2456308207/2500000000) (9825642133/10000000000) pt236.1 hd15.1 (by norm_num)) (imul_px (-1697039/1000000000) (1697039/1000000000) pt236.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948920211/10000000000) := sin_encl2 _ (383/2048) (iadd (442368341/2500000000) (1948920211/10000000000) (imul_nn (929579031/5000000000) (1859235513/10000000000) pt236.2 hd15.1 (by norm_num)) (imul_px (-44842349/5000000000) (44842349/5000000000) pt236.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9842612523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1948920211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (86522353/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (443410087/2500000000) := imul_nn (86522353/500000000) (443410087/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (78045933/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (351195733/10000000000) := imul_nn (78045933/2500000000) (351195733/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2099915243/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (562665783/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-133455963/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-93153457/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 16 (by norm_num) rp215 rp216 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (7942080394853162909/204800000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1133063/1048576) (1152505/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (279/256) (9721/1048576) (by norm_num) hx16
  have hc16r : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (941685701/2000000000) := cos_encl2 _ (279/256) (isub (2271925313/5000000000) (941685701/2000000000) (imul_nn (1156510041/2500000000) (4626238967/10000000000) pt237.1 hd16.1 (by norm_num)) (imul_px (-41094769/5000000000) (41094769/5000000000) pt237.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8908434729/10000000000) := sin_encl2 _ (279/256) (iadd (88222771/100000000) (8908434729/10000000000) (imul_nn (4432582713/5000000000) (8865546403/10000000000) pt237.2 hd16.1 (by norm_num)) (imul_px (-21444163/5000000000) (21444163/5000000000) pt237.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (941685701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8908434729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (6153529/80000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (814505829/10000000000) := imul_nn (6153529/80000000) (814505829/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1493450777/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (6164241/40000000) := imul_nn (1493450777/10000000000) (6164241/40000000) hp16 hs16 (by norm_num)
  have hS16 : (44829787/156250000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (453479343/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (425803073/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (584223211/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1396519/8388608) := rpow_mid 17 (by norm_num) rp217 rp218 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (4057869812023169051/102400000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1021029/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3969/2048) (4965/524288) (by norm_num) hx17
  have hc17r : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3501411863/10000000000) := cos_encl2 _ (3969/2048) (isub (-3678347003/10000000000) (-3501411863/10000000000) (imul_py (-3589959921/10000000000) (-717959789/2000000000) pt238.1 hd17.1 (by norm_num)) (imul_px (-44193541/5000000000) (44193541/5000000000) pt238.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367387883/10000000000) := sin_encl2 _ (3969/2048) (iadd (9298975627/10000000000) (9367387883/10000000000) (imul_nn (4666486249/5000000000) (2333347753/2500000000) pt238.2 hd17.1 (by norm_num)) (imul_nx (-33996871/10000000000) (33996871/10000000000) pt238.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3501411863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9367387883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-76545499/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-570146563/10000000000) := imul_px (-76545499/1250000000) (-570146563/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (757091597/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (311892871/2000000000) := imul_nn (757091597/5000000000) (311892871/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (282092797/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3057688181/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1939986267/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2727910777/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2633665/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2693817/16777216) := rpow_mid 18 (by norm_num) rp219 rp220 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (2069867475122717287/51200000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860055/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2803/1024) (10217/1048576) (by norm_num) hx18
  have hc18r : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577531283/5000000000) := cos_encl2 _ (2803/1024) (isub (-4616077691/5000000000) (-4577531283/5000000000) (imul_py (-9193827189/10000000000) (-9193390759/10000000000) pt239.1 hd18.1 (by norm_num)) (imul_px (-38328193/10000000000) (38328193/10000000000) pt239.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005806023/2500000000) := sin_encl2 _ (2803/1024) (iadd (3843873747/10000000000) (1005806023/2500000000) (imul_nn (1966727777/5000000000) (786728457/2000000000) pt239.2 hd18.1 (by norm_num)) (imul_nx (-89581807/10000000000) (89581807/10000000000) pt239.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4577531283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1005806023/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1482351847/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-287429903/2000000000) := imul_px (-1482351847/10000000000) (-287429903/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (18856443/312500000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (25839399/400000000) := imul_nn (18856443/312500000) (25839399/400000000) hp18 hs18 (by norm_num)
  have hS18 : (774390529/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (810269333/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2543392443/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (421736969/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2544005/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2603209/16777216) := rpow_mid 19 (by norm_num) rp221 rp222 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (16868690911639143771/409600000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (918571/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1789/512) (2603/262144) (by norm_num) hx19
  have hc19r : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870042181/2000000000) := cos_encl2 _ (1789/512) (isub (-117740573/125000000) (-1870042181/2000000000) (imul_py (-2346239927/2500000000) (-9384497037/10000000000) pt240.1 hd19.1 (by norm_num)) (imul_nx (-8571533/2500000000) (8571533/2500000000) pt240.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-335954221/1000000000) := sin_encl2 _ (1789/512) (iadd (-1773045649/5000000000) (-335954221/1000000000) (imul_py (-3452901867/10000000000) (-3452731641/10000000000) pt240.2 hd19.1 (by norm_num)) (imul_nx (-93189431/10000000000) (93189431/10000000000) pt240.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1870042181/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-335954221/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-730760859/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1417814689/10000000000) := imul_px (-730760859/5000000000) (-1417814689/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-275111699/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-509422551/10000000000) := imul_px (-275111699/5000000000) (-509422551/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-687131189/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (202723977/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (398633809/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2864473201/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (307721/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (630017/4194304) := rpow_mid 20 (by norm_num) rp276 rp277 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (17162550195185417721/409600000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1101385/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8625/2048) (2615/262144) (by norm_num) hx20
  have hc20r : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294685657/625000000) := cos_encl2 _ (8625/2048) (isub (-1222550647/2500000000) (-294685657/625000000) (imul_py (-4802706029/10000000000) (-4802467071/10000000000) pt241.1 hd20.1 (by norm_num)) (imul_nx (-87496559/10000000000) (87496559/10000000000) pt241.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8722858243/10000000000) := sin_encl2 _ (8625/2048) (iadd (-8819112801/10000000000) (-8722858243/10000000000) (imul_py (-8771203727/10000000000) (-8770767317/10000000000) pt241.2 hd20.1 (by norm_num)) (imul_nx (-23954537/5000000000) (23954537/5000000000) pt241.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-294685657/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8722858243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-734546367/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-345920429/5000000000) := imul_px (-734546367/10000000000) (-345920429/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1324699161/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-319982369/2500000000) := imul_px (-1324699161/10000000000) (-319982369/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-355419389/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-489116881/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (167117471/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (63381749/400000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (175776379/10000000000) (130505557/2500000000) hM hS20 (by norm_num)
  have e2 := imul_nn (467488277/500000000) (554329179/250000000) hT hI20 (by norm_num)
  have e3 := icmul (-734546367/500000000) (-345920429/250000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-5165385421/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (2214593057/2500000000) := iadd (-5165385421/10000000000) (2214593057/2500000000) (iadd (9525541919/10000000000) (5673797347/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-31830583/16000000) (-1368237603/2000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-11636493/200000000) (-60057841/2500000000) hM hI20 (by norm_num)
  have f3 := icmul (-1324699161/500000000) (-319982369/125000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (5944706509/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (4046923971/2000000000) := isub (5944706509/10000000000) (4046923971/2000000000) (isub (-19653883011/10000000000) (-1251872673/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (62157577/2500000000) (53943249/2000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-18537056107/10000000000) (-17902138593/10000000000) hT hi20 (by norm_num)
  have hY := iadd (-18288425799/10000000000) (-4408105587/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5139403579/5000000000) (-9676651063/10000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (91994931/2000000000) (243206487/5000000000) hM hi20 (by norm_num)
  have hYI := isub (-2691305033/2500000000) (-5068312859/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-392101405263/2000000000) (-979292250871/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (37152481079/10000000000) (9839115143/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (27100575643/2000000000) (72004165683/5000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-521354703/1000000000) (-4755255563/10000000000) hwi hi20 (by norm_num)
  have hZ := iadd (26057866237/2000000000) (139253075803/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1445457257/5000000000) (-1285180219/5000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (250685003501/10000000000) (25970820129/1000000000) hw hi20 (by norm_num)
  have hZI := isub (-65649778951/2500000000) (-253255363939/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2096848983/5000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (9291403139/5000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1983771277/2000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (12280999619/5000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2096848983/5000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1983771277/2000000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (81/128) (41/64) (57317/4096) (630017/4194304) (2096848983/5000000000) (1983771277/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp187 rp188 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (19864558474050502719/2048000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790987/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (7001/2048) (1269/524288) (by norm_num) hx2
  have hc2r : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505681/2000000000) := cos_encl2 _ (7001/2048) (isub (-9625788603/10000000000) (-1922505681/2000000000) (imul_py (-9619172593/10000000000) (-1923828883/2000000000) pt249.1 hd2.1 (by norm_num)) (imul_nx (-661601/1000000000) (661601/1000000000) pt249.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2710117383/10000000000) := sin_encl2 _ (7001/2048) (iadd (-2756690371/10000000000) (-2710117383/10000000000) (imul_py (-2733407881/10000000000) (-2733399873/10000000000) pt249.2 hd2.1 (by norm_num)) (imul_nx (-2328249/1000000000) (2328249/1000000000) pt249.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2710117383/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1241569029/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6165810699/10000000000) := imul_px (-1241569029/2000000000) (-6165810699/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1777839473/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-434590933/2500000000) := imul_px (-1777839473/10000000000) (-434590933/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (758430971/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3834189301/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1777839473/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-434590933/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp189 rp190 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (31484580274768320713/2048000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943237/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1439/512) (3835/1048576) (by norm_num) hx3
  have hc3r : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590317419/625000000) := cos_encl2 _ (1439/512) (isub (-9468917027/10000000000) (-590317419/625000000) (imul_py (-9457029491/10000000000) (-59106039/62500000) pt250.1 hd3.1 (by norm_num)) (imul_px (-742971/625000000) (742971/625000000) pt250.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3284909601/10000000000) := sin_encl2 _ (1439/512) (iadd (3215712697/10000000000) (3284909601/10000000000) (imul_nn (3250300279/10000000000) (3250322019/10000000000) pt250.2 hd3.1 (by norm_num)) (imul_nx (-17293791/5000000000) (17293791/5000000000) pt250.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-590317419/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3284909601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2362338523/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2336251827/5000000000) := imul_px (-2362338523/5000000000) (-2336251827/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (99426311/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1639061463/10000000000) := imul_nn (99426311/625000000) (1639061463/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-932522191/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-838314353/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-187018497/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-99302269/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp191 rp192 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (39729116948127657843/2048000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (586127/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1135/2048) (5007/1048576) (by norm_num) hx4
  have hc4r : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528350627/10000000000) := cos_encl2 _ (1135/2048) (isub (1059749389/1250000000) (8528350627/10000000000) (imul_nn (4251562199/5000000000) (8503221341/10000000000) pt251.1 hd4.1 (by norm_num)) (imul_px (-12564643/5000000000) (12564643/5000000000) pt251.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060645751/2000000000) := sin_encl2 _ (1135/2048) (iadd (5221962187/10000000000) (1060645751/2000000000) (imul_nn (164455171/312500000) (526262547/1000000000) pt251.2 hd4.1 (by norm_num)) (imul_px (-8120657/2000000000) (8120657/2000000000) pt251.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528350627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1060645751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3488175317/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3547105657/10000000000) := imul_nn (3488175317/10000000000) (3547105657/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (268564669/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2205715213/10000000000) := imul_nn (268564669/1250000000) (2205715213/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1277826563/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (338598913/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (392299771/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (131650809/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp193 rp194 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (92248152826931832939/4096000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481285/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7531/2048) (699/131072) (by norm_num) hx5
  have hc5r : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572011141/10000000000) := cos_encl2 _ (7531/2048) (isub (-345062899/400000000) (-8572011141/10000000000) (imul_py (-8599352951/10000000000) (-1719846133/2000000000) pt252.1 hd5.1 (by norm_num)) (imul_nx (-6804881/2500000000) (6804881/2500000000) pt252.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5058098173/10000000000) := sin_encl2 _ (7531/2048) (iadd (-5149890539/10000000000) (-5058098173/10000000000) (imul_py (-5104030647/10000000000) (-1020791613/2000000000) pt252.2 hd5.1 (by norm_num)) (imul_nx (-11464973/2500000000) (11464973/2500000000) pt252.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572011141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5058098173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1557727499/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-382133339/1250000000) := imul_px (-1557727499/5000000000) (-382133339/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1859864073/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1803887477/10000000000) := imul_px (-1859864073/10000000000) (-1803887477/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-34987617/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-21767213/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (50817391/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (302525467/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp195 rp196 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (102698277497690894357/4096000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631303/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12757/2048) (1593/262144) (by norm_num) hx6
  have hc6r : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994308181/5000000000) := cos_encl2 _ (12757/2048) (isub (9981850209/10000000000) (4994308181/5000000000) (imul_nn (9985141101/10000000000) (998532547/1000000000) pt253.1 hd6.1 (by norm_num)) (imul_nx (-822723/2500000000) (822723/2500000000) pt253.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24043/500000) := sin_encl2 _ (12757/2048) (iadd (-602227909/10000000000) (-24043/500000) (imul_py (-108309791/2000000000) (-270769477/5000000000) pt253.2 hd6.1 (by norm_num)) (imul_px (-30339477/5000000000) (30339477/5000000000) pt253.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994308181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-24043/500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (63348693/200000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3214265237/10000000000) := imul_nn (63348693/200000000) (3214265237/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-19379263/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-152586203/10000000000) := imul_px (-19379263/1000000000) (-152586203/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1303816389/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2865989829/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-11519731/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2342801/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp197 rp198 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (111533732013349841143/4096000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1099445/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/512) (3403/524288) (by norm_num) hx7
  have hc7r : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2511378579/5000000000) := cos_encl2 _ (1077/512) (isub (-2567344919/5000000000) (-2511378579/5000000000) (imul_py (-507877699/1000000000) (-2539335003/5000000000) pt254.1 hd7.1 (by norm_num)) (imul_px (-3494553/625000000) (3494553/625000000) pt254.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647256719/10000000000) := sin_encl2 _ (1077/512) (iadd (8581145549/10000000000) (8647256719/10000000000) (imul_nn (1722822081/2000000000) (8614291863/10000000000) pt254.2 hd7.1 (by norm_num)) (imul_nx (-4120607/1250000000) (4120607/1250000000) pt254.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2511378579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647256719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-749369213/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1443946103/10000000000) := imul_px (-749369213/5000000000) (-1443946103/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2466914343/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (315500457/1250000000) := imul_nn (2466914343/10000000000) (315500457/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (69305897/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (711021863/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (474951299/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (66848573/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp199 rp200 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (119187350844409568617/4096000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4172895/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1017/256) (7263/1048576) (by norm_num) hx8
  have hc8r : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689580693/10000000000) := cos_encl2 _ (1017/256) (isub (-135841359/200000000) (-6689580693/10000000000) (imul_py (-3370452587/5000000000) (-6740743469/10000000000) pt255.1 hd8.1 (by norm_num)) (imul_nx (-6395347/1250000000) (6395347/1250000000) pt255.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1834904793/2500000000) := sin_encl2 _ (1017/256) (iadd (-3716589309/5000000000) (-1834904793/2500000000) (imul_py (-7386487491/10000000000) (-7386310299/10000000000) pt255.2 hd8.1 (by norm_num)) (imul_nx (-46691127/10000000000) (46691127/10000000000) pt255.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689580693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1834904793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-455465711/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-882727393/5000000000) := imul_px (-455465711/2500000000) (-882727393/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-249228807/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-77480287/400000000) := imul_px (-249228807/1250000000) (-77480287/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-178242123/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-17170553/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (380926039/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (147387149/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp201 rp202 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (31484580274781618257/1024000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943237/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1439/256) (3835/524288) (by norm_num) hx9
  have hc9r : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1983012417/2500000000) := cos_encl2 _ (1439/256) (isub (1568380409/2000000000) (1983012417/2500000000) (imul_nn (7886870357/10000000000) (1971770339/2500000000) pt256.1 hd9.1 (by norm_num)) (imul_nx (-5621039/1250000000) (5621039/1250000000) pt256.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044911139/5000000000) := sin_encl2 _ (1439/256) (iadd (-620536973/1000000000) (-3044911139/5000000000) (imul_py (-6147678237/10000000000) (-6147513771/10000000000) pt256.2 hd9.1 (by norm_num)) (imul_px (-57691493/10000000000) (57691493/10000000000) pt256.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1983012417/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044911139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (95957643/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (123426691/625000000) := imul_nn (95957643/500000000) (123426691/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-1544938893/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-745182723/5000000000) := imul_px (-1544938893/10000000000) (-745182723/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (75386523/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (407853999/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-582006427/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-753429701/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp203 rp204 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (13197726977508608587/409600000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (843819/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (13/16) (8149/1048576) (by norm_num) hx10
  have hc10r : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (433329833/625000000) := cos_encl2 _ (13/16) (isub (6820226249/10000000000) (433329833/625000000) (imul_nn (3438323977/5000000000) (6876855623/10000000000) pt257.1 hd10.1 (by norm_num)) (imul_px (-11284341/2000000000) (11284341/2000000000) pt257.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656764991/5000000000) := sin_encl2 _ (13/16) (iadd (3603211941/5000000000) (3656764991/5000000000) (imul_nn (7259867311/10000000000) (7260086553/10000000000) pt257.2 hd10.1 (by norm_num)) (imul_px (-53443429/10000000000) (53443429/10000000000) pt257.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (433329833/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656764991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1560175471/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1614828227/10000000000) := imul_nn (1560175471/10000000000) (1614828227/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (824260469/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (425848199/2500000000) := imul_nn (824260469/5000000000) (425848199/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2766359839/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3246244223/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (121127021/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (189992619/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp205 rp206 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (68720081675465262289/2048000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2242227/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1099/512) (8525/1048576) (by norm_num) hx11
  have hc11r : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343936057/2500000000) := cos_encl2 _ (1099/512) (isub (-5512317181/10000000000) (-1343936057/2500000000) (imul_py (-5444120667/10000000000) (-2721970371/5000000000) pt258.1 hd11.1 (by norm_num)) (imul_px (-34098257/5000000000) (34098257/5000000000) pt258.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686488059/2000000000) := sin_encl2 _ (1099/512) (iadd (2085910217/2500000000) (1686488059/2000000000) (imul_nn (838790197/1000000000) (8388179193/10000000000) pt258.2 hd11.1 (by norm_num)) (imul_nx (-22130551/5000000000) (22130551/5000000000) pt258.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1343936057/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1686488059/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1208726809/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-144612611/1250000000) := imul_px (-1208726809/10000000000) (-144612611/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (448903683/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (924521967/5000000000) := imul_nn (448903683/2500000000) (924521967/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (155763303/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (417868667/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35626919/156250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2799007029/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp207 rp208 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (142427394445845089971/4096000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759711/524288) (1768481/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6891/2048) (4385/524288) (by norm_num) hx12
  have hc12r : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866596867/5000000000) := cos_encl2 _ (6891/2048) (isub (-4885276831/5000000000) (-4866596867/5000000000) (imul_py (-4876022121/5000000000) (-4875851577/5000000000) pt259.1 hd12.1 (by norm_num)) (imul_nx (-925471/500000000) (925471/500000000) pt259.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1065709431/5000000000) := sin_encl2 _ (6891/2048) (iadd (-2294623077/10000000000) (-1065709431/5000000000) (imul_py (-276632459/1250000000) (-2212982267/10000000000) pt259.2 hd12.1 (by norm_num)) (imul_nx (-16312681/2000000000) (16312681/2000000000) pt259.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866596867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1065709431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1013841607/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-61909113/312500000) := imul_px (-1013841607/5000000000) (-61909113/312500000) hp12 hc12 (by norm_num)
  have hi12 : (-476203177/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-433828417/10000000000) := imul_px (-476203177/10000000000) (-433828417/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-58756273/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (108251719/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1803919639/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (591294653/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp209 rp210 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (147015202321569152883/4096000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693799/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9185/2048) (8921/1048576) (by norm_num) hx13
  have hc13r : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355289/5000000000) := cos_encl2 _ (9185/2048) (isub (-1169280739/5000000000) (-1086355289/5000000000) (imul_py (-1127838423/5000000000) (-225559521/1000000000) pt260.1 hd13.1 (by norm_num)) (imul_nx (-10360579/1250000000) (10360579/1250000000) pt260.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861365861/5000000000) := sin_encl2 _ (9185/2048) (iadd (-9761465677/10000000000) (-4861365861/5000000000) (imul_py (-974227499/1000000000) (-9741922409/10000000000) pt260.2 hd13.1 (by norm_num)) (imul_nx (-19190687/10000000000) (19190687/10000000000) pt260.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4861365861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-92270277/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-84025589/2000000000) := imul_px (-92270277/2000000000) (-84025589/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1925741849/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1880043917/10000000000) := imul_px (-1925741849/10000000000) (-1880043917/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-931401569/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-155938113/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-12182221/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (97026939/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp211 rp212 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (1890785612018799743/51200000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5780865/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11309/2048) (9343/1048576) (by norm_num) hx14
  have hc14r : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (114085359/156250000) := cos_encl2 _ (11309/2048) (isub (3589125381/5000000000) (114085359/156250000) (imul_nn (723971317/1000000000) (905000071/1250000000) pt261.1 hd14.1 (by norm_num)) (imul_nx (-7682801/1250000000) (7682801/1250000000) pt261.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-683321559/1000000000) := sin_encl2 _ (11309/2048) (iadd (-3481254409/5000000000) (-683321559/1000000000) (imul_py (-1379599823/2000000000) (-6897725293/10000000000) pt261.2 hd14.1 (by norm_num)) (imul_px (-64509703/10000000000) (64509703/10000000000) pt261.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (114085359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-683321559/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (661835441/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1374440821/10000000000) := imul_nn (661835441/5000000000) (1374440821/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1310635467/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1260046327/10000000000) := imul_px (-1310635467/10000000000) (-1260046327/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (392269313/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (212512919/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1432457677/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-48431977/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp213 rp214 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (155217313376521549907/4096000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (205081/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (419/2048) (9447/1048576) (by norm_num) hx15
  have hc15r : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809747887/10000000000) := cos_encl2 _ (419/2048) (isub (1954548533/2000000000) (9809747887/10000000000) (imul_nn (4895523293/5000000000) (4895721983/5000000000) pt262.1 hd15.1 (by norm_num)) (imul_px (-18303921/10000000000) (18303921/10000000000) pt262.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1059935203/5000000000) := sin_encl2 _ (419/2048) (iadd (1943358637/10000000000) (1059935203/5000000000) (imul_nn (1015786647/5000000000) (2031655749/10000000000) pt262.2 hd15.1 (by norm_num)) (imul_px (-88214657/10000000000) (88214657/10000000000) pt262.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9809747887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1059935203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (344836079/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (353543627/2000000000) := imul_nn (344836079/2000000000) (353543627/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (342861873/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (191000493/5000000000) := imul_nn (342861873/10000000000) (191000493/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (529112427/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (283028273/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-272398951/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-196455323/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 16 (by norm_num) rp215 rp216 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (79458233896281853457/2048000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152051/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2269/2048) (9677/1048576) (by norm_num) hx16
  have hc16r : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4547899609/10000000000) := cos_encl2 _ (2269/2048) (isub (438255853/1000000000) (4547899609/10000000000) (imul_nn (558141749/1250000000) (4465324147/10000000000) pt263.1 hd16.1 (by norm_num)) (imul_px (-41287731/5000000000) (41287731/5000000000) pt263.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449444187/500000000) := sin_encl2 _ (2269/2048) (iadd (4453042187/5000000000) (449444187/500000000) (imul_nn (447364677/500000000) (4473837287/5000000000) pt263.2 hd16.1 (by norm_num)) (imul_px (-20604583/5000000000) (20604583/5000000000) pt263.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4547899609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (449444187/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (46367957/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (786736113/10000000000) := imul_nn (46367957/625000000) (786736113/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (753818911/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (310995407/2000000000) := imul_nn (753818911/5000000000) (310995407/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (142916851/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3617018843/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (209021009/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1162066389/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1396519/8388608) := rpow_mid 17 (by norm_num) rp217 rp218 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (40597822310304063623/1024000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2061387/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4007/2048) (9803/1048576) (by norm_num) hx17
  have hc17r : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459465853/1250000000) := cos_encl2 _ (4007/2048) (isub (-1924564561/5000000000) (-459465853/1250000000) (imul_py (-1881255093/5000000000) (-23514661/62500000) pt264.1 hd17.1 (by norm_num)) (imul_px (-10827367/1250000000) (10827367/1250000000) pt264.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9300352879/10000000000) := sin_encl2 _ (4007/2048) (iadd (9229597549/10000000000) (9300352879/10000000000) (imul_nn (4632386383/5000000000) (4632588831/5000000000) pt264.2 hd17.1 (by norm_num)) (imul_nx (-35175217/10000000000) (35175217/10000000000) pt264.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-459465853/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9300352879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-80099433/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-11970617/200000000) := imul_px (-80099433/1250000000) (-11970617/200000000) hp17 hc17 (by norm_num)
  have hi17 : (1502886131/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1548304499/10000000000) := imul_nn (1502886131/10000000000) (1548304499/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (554385389/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3018487993/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1920928149/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (338796361/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2633665/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2693817/16777216) := rpow_mid 18 (by norm_num) rp219 rp220 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (20708429755910069251/512000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880013/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5645/2048) (10227/1048576) (by norm_num) hx18
  have hc18r : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922997189/1000000000) := cos_encl2 _ (5645/2048) (isub (-465185761/500000000) (-922997189/1000000000) (imul_py (-9267063939/10000000000) (-9266623171/10000000000) pt265.1 hd18.1 (by norm_num)) (imul_px (-36651281/10000000000) (36651281/10000000000) pt265.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (962061417/2500000000) := sin_encl2 _ (5645/2048) (iadd (366729937/1000000000) (962061417/2500000000) (imul_nn (3757683151/10000000000) (3757861887/10000000000) pt265.2 hd18.1 (by norm_num)) (imul_nx (-90383781/10000000000) (90383781/10000000000) pt265.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-922997189/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (962061417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1493841781/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1448908681/10000000000) := imul_px (-1493841781/10000000000) (-1448908681/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (115137553/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (617889739/10000000000) := imul_nn (115137553/2000000000) (617889739/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (28947991/400000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (98098707/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1248307957/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3328260627/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2544005/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2603209/16777216) := rpow_mid 19 (by norm_num) rp221 rp222 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (168766408968828906183/4096000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3673503/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7195/2048) (10337/1048576) (by norm_num) hx19
  have hc19r : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29003941/31250000) := cos_encl2 _ (7195/2048) (isub (-4676651639/5000000000) (-29003941/31250000) (imul_py (-372700343/400000000) (-9317055823/10000000000) pt266.1 hd19.1 (by norm_num)) (imul_nx (-35794703/10000000000) (35794703/10000000000) pt266.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221184553/625000000) := sin_encl2 _ (7195/2048) (iadd (-930708933/2500000000) (-221184553/625000000) (imul_py (-907745627/2500000000) (-453850759/1250000000) pt266.2 hd19.1 (by norm_num)) (imul_nx (-11481653/1250000000) (11481653/1250000000) pt266.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-29003941/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-221184553/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1451289849/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-703679761/5000000000) := imul_px (-1451289849/10000000000) (-703679761/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-72205957/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-134156849/2500000000) := imul_px (-72205957/1250000000) (-134156849/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-363795037/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (16221979/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (959484129/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2791633231/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (307721/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (630017/4194304) := rpow_mid 20 (by norm_num) rp276 rp277 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (171706386723240109533/4096000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2223769/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4333/1024) (5273/524288) (by norm_num) hx20
  have hc20r : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4536760811/10000000000) := cos_encl2 _ (4333/1024) (isub (-18419239/39062500) (-4536760811/10000000000) (imul_py (-925231997/2000000000) (-462592601/1000000000) pt267.1 hd20.1 (by norm_num)) (imul_nx (-89165199/10000000000) (89165199/10000000000) pt267.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818611859/10000000000) := sin_encl2 _ (4333/1024) (iadd (-2228028747/2500000000) (-8818611859/10000000000) (imul_py (-4432793809/5000000000) (-8865139229/10000000000) pt267.2 hd20.1 (by norm_num)) (imul_nx (-4652737/1000000000) (4652737/1000000000) pt267.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4536760811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818611859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-88534803/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-665691649/10000000000) := imul_px (-88534803/1250000000) (-665691649/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1338668811/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1293979673/10000000000) := imul_px (-1338668811/10000000000) (-1293979673/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-717934249/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-503471859/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (580299447/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (748826779/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (596503/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1221725/8388608) := rpow_mid 21 (by norm_num) rp278 rp279 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (174502892562939443477/4096000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5142127/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (629/128) (10641/1048576) (by norm_num) hx21
  have hc21r : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2102515877/10000000000) := cos_encl2 _ (629/128) (isub (1903565229/10000000000) (2102515877/10000000000) (imul_nn (2002988981/10000000000) (16024737/80000000) pt268.1 hd21.1 (by norm_num)) (imul_nx (-12427969/1250000000) (12427969/1250000000) pt268.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977649533/1000000000) := sin_encl2 _ (629/128) (iadd (-4908827381/5000000000) (-977649533/1000000000) (imul_py (-4898663643/5000000000) (-4898411403/5000000000) pt268.2 hd21.1 (by norm_num)) (imul_px (-5081869/2500000000) (5081869/2500000000) pt268.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2102515877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-977649533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (270720093/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (306212451/10000000000) := imul_nn (270720093/10000000000) (306212451/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-357463189/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-347596931/2500000000) := imul_px (-357463189/2500000000) (-347596931/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-233029681/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-12328713/625000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-849553309/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (53632917/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (70890099/10000000000) (42782793/1000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-5946873163/5000000000) (375430419/2500000000) hT hI21 (by norm_num)
  have e3 := icmul (5685121953/10000000000) (6430461471/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-3068867137/5000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (8360011077/10000000000) := iadd (-3068867137/5000000000) (8360011077/10000000000) (iadd (-11822856227/10000000000) (964774803/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1631207767/1000000000) (-1380165709/5000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-19693337/5000000000) (77986339/2500000000) hM hI21 (by norm_num)
  have f3 := icmul (-7506726969/2500000000) (-7299535551/2500000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (6287059589/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (6826490783/2500000000) := isub (6287059589/5000000000) (6826490783/2500000000) (isub (-8312011513/5000000000) (-340118093/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-22487477/2000000000) (-97290033/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-2502242323/1250000000) (-9728131491/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-20130375969/10000000000) (-3910710603/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (378829677/1000000000) (2143487157/5000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (124917647/2500000000) (525024059/10000000000) hM hi21 (by norm_num)
  have hYI := isub (3263272711/10000000000) (1893651863/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-981176147461/5000000000) (-1960428901313/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (37169990539/10000000000) (63/16) hT h2s (by norm_num)
  have g1 := imul_py (-15022417649/2500000000) (-6634093681/1250000000) hw hr21 (by norm_num)
  have g2 := imul_px (-5630045227/10000000000) (-2584034927/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-65719715823/10000000000) (-29120409651/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1006266329/10000000000) (602855763/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (34071953477/1250000000) (140293741857/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-55916243477/2000000000) (-27136991629/1000000000) g3 g4 (by norm_num)
  have hPR2 : (3378249709/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (181940847/100000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9571018039/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (2459746203/1000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3378249709/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9571018039/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (81/128) (41/64) (14) (1221725/8388608) (3378249709/10000000000) (9571018039/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

end RB2_H_c100
end EM

#print axioms EM.RB2_H_c100.tile0
#print axioms EM.RB2_H_c100.tile1
#print axioms EM.RB2_H_c100.tile2
#print axioms EM.RB2_H_c100.tile3
#print axioms EM.RB2_H_c100.tile4
#print axioms EM.RB2_H_c100.tile5
#print axioms EM.RB2_H_c100.tile6
#print axioms EM.RB2_H_c100.tile7
#print axioms EM.RB2_H_c100.tile8
#print axioms EM.RB2_H_c100.tile9
