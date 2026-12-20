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
namespace RB2_H_c101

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

theorem logb26 : (3258096538020537/1000000000000000) ≤ Real.log (((26:ℕ)):ℝ) ∧ Real.log (((26:ℕ)):ℝ) ≤ (3258096538022381/1000000000000000) :=
  log_next 25 (by norm_num) 40 (402359478108407/125000000000000) (3218875824869099/1000000000000000) (3258096538020537/1000000000000000) (3258096538022381/1000000000000000) logb25.1 logb25.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-1931128649/2000000000) ≤ Real.cos (6973/2048) ∧ Real.cos (6973/2048) ≤ (-2413910811/2500000000)) ∧ ((-325205549/1250000000) ≤ Real.sin (6973/2048) ∧ Real.sin (6973/2048) ≤ (-2601644391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (83/128) 83 128 (10703373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1345187/2097152) :=
  rpow_hi 2 (by norm_num) (41/64) 82 128 (1345187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9385021229/10000000000) ≤ Real.cos (357/128) ∧ Real.cos (357/128) ≤ (-2346255307/2500000000)) ∧ ((1726367323/5000000000) ≤ Real.sin (357/128) ∧ Real.sin (357/128) ≤ (3452734647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (83/128) 83 128 (8228799/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (8299735/16777216) :=
  rpow_hi 3 (by norm_num) (41/64) 82 128 (8299735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8646378809/10000000000) ≤ Real.cos (539/1024) ∧ Real.cos (539/1024) ≤ (864637881/1000000000)) ∧ ((5023955959/10000000000) ≤ Real.sin (539/1024) ∧ Real.sin (539/1024) ≤ (125598899/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (83/128) 83 128 (6828439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (6902801/16777216) :=
  rpow_hi 4 (by norm_num) (41/64) 82 128 (6902801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1094623517/1250000000) ≤ Real.cos (3733/1024) ∧ Real.cos (3733/1024) ≤ (-1751397627/2000000000)) ∧ ((-2414288653/5000000000) ≤ Real.sin (3733/1024) ∧ Real.sin (3733/1024) ≤ (-965715461/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (83/128) 83 128 (1477139/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5983323/16777216) :=
  rpow_hi 5 (by norm_num) (41/64) 82 128 (5983323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1992024091/2000000000) ≤ Real.cos (12685/2048) ∧ Real.cos (12685/2048) ≤ (1245015057/1250000000)) ∧ ((-223047153/2500000000) ≤ Real.sin (12685/2048) ∧ Real.sin (12685/2048) ≤ (-892188611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (83/128) 83 128 (5249733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5323741/16777216) :=
  rpow_hi 6 (by norm_num) (41/64) 82 128 (5323741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-948558349/2000000000) ≤ Real.cos (4229/2048) ∧ Real.cos (4229/2048) ≤ (-74106121/156250000)) ∧ ((352149801/400000000) ≤ Real.sin (4229/2048) ∧ Real.sin (4229/2048) ≤ (4401872513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (83/128) 83 128 (4750359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1205783/4194304) :=
  rpow_hi 7 (by norm_num) (41/64) 82 128 (1205783/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3519056191/5000000000) ≤ Real.cos (2013/512) ∧ Real.cos (2013/512) ≤ (-7038112381/10000000000)) ∧ ((-7103870361/10000000000) ≤ Real.sin (2013/512) ∧ Real.sin (2013/512) ≤ (-177596759/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (83/128) 83 128 (4356345/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (4427699/16777216) :=
  rpow_hi 8 (by norm_num) (41/64) 82 128 (4427699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7612559333/10000000000) ≤ Real.cos (11423/2048) ∧ Real.cos (11423/2048) ≤ (3806279667/5000000000)) ∧ ((-6484515433/10000000000) ≤ Real.sin (11423/2048) ∧ Real.sin (11423/2048) ≤ (-810564429/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (83/128) 83 128 (4036017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2052951/8388608) :=
  rpow_hi 9 (by norm_num) (41/64) 82 128 (2052951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((719933489/1000000000) ≤ Real.cos (1571/2048) ∧ Real.cos (1571/2048) ≤ (7199334891/10000000000)) ∧ ((1388086123/2000000000) ≤ Real.sin (1571/2048) ∧ Real.sin (1571/2048) ≤ (867553827/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (83/128) 83 128 (1884743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3837913/16777216) :=
  rpow_hi 10 (by norm_num) (41/64) 82 128 (3837913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-630109037/1250000000) ≤ Real.cos (4299/2048) ∧ Real.cos (4299/2048) ≤ (-1008174459/2000000000)) ∧ ((1727305491/2000000000) ≤ Real.sin (4299/2048) ∧ Real.sin (4299/2048) ≤ (269891483/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (83/128) 83 128 (1771787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3610589/16777216) :=
  rpow_hi 11 (by norm_num) (41/64) 82 128 (3610589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9849283549/10000000000) ≤ Real.cos (3395/1024) ∧ Real.cos (3395/1024) ≤ (-2462320887/2500000000)) ∧ ((-864814083/5000000000) ≤ Real.sin (3395/1024) ∧ Real.sin (3395/1024) ≤ (-345925633/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (83/128) 83 128 (418647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3414835/16777216) :=
  rpow_hi 12 (by norm_num) (41/64) 82 128 (3414835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-85852543/312500000) ≤ Real.cos (9081/2048) ∧ Real.cos (9081/2048) ≤ (-21978251/80000000)) ∧ ((-9615219449/10000000000) ≤ Real.sin (9081/2048) ∧ Real.sin (9081/2048) ≤ (-1201902431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (83/128) 83 128 (3179779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3244145/16777216) :=
  rpow_hi 13 (by norm_num) (41/64) 82 128 (3244145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((859179907/1250000000) ≤ Real.cos (11203/2048) ∧ Real.cos (11203/2048) ≤ (6873439257/10000000000)) ∧ ((-7263321059/10000000000) ≤ Real.sin (11203/2048) ∧ Real.sin (11203/2048) ≤ (-3631660529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (83/128) 83 128 (1515295/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3093727/16777216) :=
  rpow_hi 14 (by norm_num) (41/64) 82 128 (3093727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9886393539/10000000000) ≤ Real.cos (309/2048) ∧ Real.cos (309/2048) ≤ (494319677/500000000)) ∧ ((1503071117/10000000000) ≤ Real.sin (309/2048) ∧ Real.sin (309/2048) ≤ (751535559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (83/128) 83 128 (724499/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2959967/16777216) :=
  rpow_hi 15 (by norm_num) (41/64) 82 128 (2959967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((247386531/500000000) ≤ Real.cos (2157/2048) ∧ Real.cos (2157/2048) ≤ (4947730621/10000000000)) ∧ ((8690222189/10000000000) ≤ Real.sin (2157/2048) ∧ Real.sin (2157/2048) ≤ (869022219/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (83/128) 83 128 (694805/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1420041/8388608) :=
  rpow_hi 16 (by norm_num) (41/64) 82 128 (1420041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-3236591907/10000000000) ≤ Real.cos (973/512) ∧ Real.cos (973/512) ≤ (-1618295953/5000000000)) ∧ ((1892347461/2000000000) ≤ Real.sin (973/512) ∧ Real.sin (973/512) ≤ (4730868653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2672085/16777216) ≤ (((17:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (83/128) 83 128 (2672085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2731895/16777216) :=
  rpow_hi 17 (by norm_num) (41/64) 82 128 (2731895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9642824849/10000000000) ≤ Real.cos (6983/2048) ∧ Real.cos (6983/2048) ≤ (-602676553/625000000)) ∧ ((-1324379943/5000000000) ≤ Real.sin (6983/2048) ∧ Real.sin (6983/2048) ≤ (-529751977/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-9408404443/10000000000) ≤ Real.cos (2863/1024) ∧ Real.cos (2863/1024) ≤ (-4704202221/5000000000)) ∧ ((1694249527/5000000000) ≤ Real.sin (2863/1024) ∧ Real.sin (2863/1024) ≤ (677699811/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((8599398421/10000000000) ≤ Real.cos (1097/2048) ∧ Real.cos (1097/2048) ≤ (4299699211/5000000000)) ∧ ((1020790807/2000000000) ≤ Real.sin (1097/2048) ∧ Real.sin (1097/2048) ≤ (1275988509/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-8704614401/10000000000) ≤ Real.cos (117/32) ∧ Real.cos (117/32) ≤ (-340024/390625)) ∧ ((-4922366113/10000000000) ≤ Real.sin (117/32) ∧ Real.sin (117/32) ≤ (-153823941/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((9969891651/10000000000) ≤ Real.cos (12709/2048) ∧ Real.cos (12709/2048) ≤ (2492472913/2500000000)) ∧ ((-775409861/10000000000) ≤ Real.sin (12709/2048) ∧ Real.sin (12709/2048) ≤ (-38770493/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-4858441221/10000000000) ≤ Real.cos (133/64) ∧ Real.cos (133/64) ≤ (-242922061/500000000)) ∧ ((8740454731/10000000000) ≤ Real.sin (133/64) ∧ Real.sin (133/64) ≤ (2185113683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-867541801/1250000000) ≤ Real.cos (505/128) ∧ Real.cos (505/128) ≤ (-6940334407/10000000000)) ∧ ((-3599713819/5000000000) ≤ Real.sin (505/128) ∧ Real.sin (505/128) ≤ (-7199427637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((770672723/1000000000) ≤ Real.cos (11453/2048) ∧ Real.cos (11453/2048) ≤ (7706727231/10000000000)) ∧ ((-6372311621/10000000000) ≤ Real.sin (11453/2048) ∧ Real.sin (11453/2048) ≤ (-318615581/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((1418691763/2000000000) ≤ Real.cos (801/1024) ∧ Real.cos (801/1024) ≤ (55417647/78125000)) ∧ ((88107571/125000000) ≤ Real.sin (801/1024) ∧ Real.sin (801/1024) ≤ (7048605681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-1294843671/2500000000) ≤ Real.cos (1083/512) ∧ Real.cos (1083/512) ≤ (-5179374683/10000000000)) ∧ ((8554184817/10000000000) ≤ Real.sin (1083/512) ∧ Real.sin (1083/512) ≤ (4277092409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-9819213079/10000000000) ≤ Real.cos (853/256) ∧ Real.cos (853/256) ≤ (-4909606539/5000000000)) ∧ ((-473223951/2500000000) ≤ Real.sin (853/256) ∧ Real.sin (853/256) ≤ (-1892895803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-2582565597/10000000000) ≤ Real.cos (2279/512) ∧ Real.cos (2279/512) ≤ (-645641399/2500000000)) ∧ ((-2415190921/2500000000) ≤ Real.sin (2279/512) ∧ Real.sin (2279/512) ≤ (-9660763683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((3498279261/5000000000) ≤ Real.cos (5619/1024) ∧ Real.cos (5619/1024) ≤ (6996558523/10000000000)) ∧ ((-7144800127/10000000000) ≤ Real.sin (5619/1024) ∧ Real.sin (5619/1024) ≤ (-3572400063/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((2464406633/2500000000) ≤ Real.cos (173/1024) ∧ Real.cos (173/1024) ≤ (9857626533/10000000000)) ∧ ((6568077/39062500) ≤ Real.sin (173/1024) ∧ Real.sin (173/1024) ≤ (1681427713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((4789930641/10000000000) ≤ Real.cos (1097/1024) ∧ Real.cos (1097/1024) ≤ (2394965321/5000000000)) ∧ ((4389093427/5000000000) ≤ Real.sin (1097/1024) ∧ Real.sin (1097/1024) ≤ (1755637371/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-106612009/312500000) ≤ Real.cos (1965/1024) ∧ Real.cos (1965/1024) ≤ (-3411584287/10000000000)) ∧ ((9400058119/10000000000) ≤ Real.sin (1965/1024) ∧ Real.sin (1965/1024) ≤ (235001453/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-455862827/500000000) ≤ Real.cos (5567/2048) ∧ Real.cos (5567/2048) ≤ (-9117256539/10000000000)) ∧ ((4107996251/10000000000) ≤ Real.sin (5567/2048) ∧ Real.sin (5567/2048) ≤ (1026999063/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (2574861/16777216) ≤ (((18:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (83/128) 83 128 (2574861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((18:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1316835/8388608) :=
  rpow_hi 18 (by norm_num) (41/64) 82 128 (1316835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((-2412315701/2500000000) ≤ Real.cos (3489/1024) ∧ Real.cos (3489/1024) ≤ (-9649262803/10000000000)) ∧ ((-2625209963/10000000000) ≤ Real.sin (3489/1024) ∧ Real.sin (3489/1024) ≤ (-1312604981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 84 128 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((2:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (5351689/8388608) :=
  rpow_hi 2 (by norm_num) (83/128) 83 128 (5351689/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((-375870709/400000000) ≤ Real.cos (5719/2048) ∧ Real.cos (5719/2048) ≤ (-2349191931/2500000000)) ∧ ((342063683/1000000000) ≤ Real.sin (5719/2048) ∧ Real.sin (5719/2048) ≤ (3420636831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 84 128 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((3:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2057201/4194304) :=
  rpow_hi 3 (by norm_num) (83/128) 83 128 (2057201/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((8621744799/10000000000) ≤ Real.cos (17/32) ∧ Real.cos (17/32) ≤ (10777181/12500000)) ∧ ((1266528637/2500000000) ≤ Real.sin (17/32) ∧ Real.sin (17/32) ≤ (5066114549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 84 128 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((4:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1707111/4194304) :=
  rpow_hi 4 (by norm_num) (83/128) 83 128 (1707111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((-4365463603/5000000000) ≤ Real.cos (7477/2048) ∧ Real.cos (7477/2048) ≤ (-1746185441/2000000000)) ∧ ((-1218885509/2500000000) ≤ Real.sin (7477/2048) ∧ Real.sin (7477/2048) ≤ (-975108407/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 84 128 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((5:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (5908561/16777216) :=
  rpow_hi 5 (by norm_num) (83/128) 83 128 (5908561/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((2491294279/2500000000) ≤ Real.cos (12697/2048) ∧ Real.cos (12697/2048) ≤ (9965177117/10000000000)) ∧ ((-16676271/200000000) ≤ Real.sin (12697/2048) ∧ Real.sin (12697/2048) ≤ (-833813549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 84 128 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((6:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2624869/8388608) :=
  rpow_hi 6 (by norm_num) (83/128) 83 128 (2624869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((-4798578967/10000000000) ≤ Real.cos (2121/1024) ∧ Real.cos (2121/1024) ≤ (-2399289483/5000000000)) ∧ ((2193365563/2500000000) ≤ Real.sin (2121/1024) ∧ Real.sin (2121/1024) ≤ (8773462253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 84 128 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((7:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1187591/4194304) :=
  rpow_hi 7 (by norm_num) (83/128) 83 128 (1187591/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((-3494693351/5000000000) ≤ Real.cos (4033/1024) ∧ Real.cos (4033/1024) ≤ (-6989386701/10000000000)) ∧ ((-7151816101/10000000000) ≤ Real.sin (4033/1024) ∧ Real.sin (4033/1024) ≤ (-71518161/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 84 128 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((8:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2178175/8388608) :=
  rpow_hi 8 (by norm_num) (83/128) 83 128 (2178175/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((3829924367/5000000000) ≤ Real.cos (5719/1024) ∧ Real.cos (5719/1024) ≤ (1531969747/2000000000)) ∧ ((-1285717191/2000000000) ≤ Real.sin (5719/1024) ∧ Real.sin (5719/1024) ≤ (-3214292977/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 84 128 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((9:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2018011/8388608) :=
  rpow_hi 9 (by norm_num) (83/128) 83 128 (2018011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((3572446811/5000000000) ≤ Real.cos (1587/2048) ∧ Real.cos (1587/2048) ≤ (7144893623/10000000000)) ∧ ((6996463043/10000000000) ≤ Real.sin (1587/2048) ∧ Real.sin (1587/2048) ≤ (1749115761/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 84 128 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((10:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3769491/16777216) :=
  rpow_hi 10 (by norm_num) (83/128) 83 128 (3769491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((-2556193867/5000000000) ≤ Real.cos (1079/512) ∧ Real.cos (1079/512) ≤ (-5112387733/10000000000)) ∧ ((4297193609/5000000000) ≤ Real.sin (1079/512) ∧ Real.sin (1079/512) ≤ (8594387219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 84 128 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((11:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3543579/16777216) :=
  rpow_hi 11 (by norm_num) (83/128) 83 128 (3543579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-1229323391/1250000000) ≤ Real.cos (6807/2048) ∧ Real.cos (6807/2048) ≤ (-9834587127/10000000000)) ∧ ((-1811324387/10000000000) ≤ Real.sin (6807/2048) ∧ Real.sin (6807/2048) ≤ (-905662193/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (21/32) 84 128 (205299/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((12:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3349181/16777216) :=
  rpow_hi 12 (by norm_num) (83/128) 83 128 (3349181/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((-2662667589/10000000000) ≤ Real.cos (9099/2048) ∧ Real.cos (9099/2048) ≤ (-665666897/2500000000)) ∧ ((-75304639/78125000) ≤ Real.sin (9099/2048) ∧ Real.sin (9099/2048) ≤ (-9638993791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (21/32) 84 128 (1558347/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((13:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (397473/2097152) :=
  rpow_hi 13 (by norm_num) (83/128) 83 128 (397473/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((1733373251/2500000000) ≤ Real.cos (2805/512) ∧ Real.cos (2805/512) ≤ (1386698601/2000000000)) ∧ ((-7206016567/10000000000) ≤ Real.sin (2805/512) ∧ Real.sin (2805/512) ≤ (-3603008283/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (21/32) 84 128 (1484373/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((14:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3030595/16777216) :=
  rpow_hi 14 (by norm_num) (83/128) 83 128 (3030595/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((4936011889/5000000000) ≤ Real.cos (41/256) ∧ Real.cos (41/256) ≤ (9872023779/10000000000)) ∧ ((1594724589/10000000000) ≤ Real.sin (41/256) ∧ Real.sin (41/256) ≤ (159472459/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (21/32) 84 128 (2837329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((15:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2898001/16777216) :=
  rpow_hi 15 (by norm_num) (83/128) 83 128 (2898001/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((4866896677/10000000000) ≤ Real.cos (17/16) ∧ Real.cos (17/16) ≤ (2433448339/5000000000)) ∧ ((8735749351/10000000000) ≤ Real.sin (17/16) ∧ Real.sin (17/16) ≤ (1091968669/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (21/32) 84 128 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((16:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2779225/16777216) :=
  rpow_hi 16 (by norm_num) (83/128) 83 128 (2779225/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((-3324231153/10000000000) ≤ Real.cos (3911/2048) ∧ Real.cos (3911/2048) ≤ (-207764447/625000000)) ∧ ((9431303581/10000000000) ≤ Real.sin (3911/2048) ∧ Real.sin (3911/2048) ≤ (4715651791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (21/32) 84 128 (2613589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((17:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1336045/8388608) :=
  rpow_hi 17 (by norm_num) (83/128) 83 128 (1336045/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((-9078753439/10000000000) ≤ Real.cos (1387/512) ∧ Real.cos (1387/512) ≤ (-4539376719/5000000000)) ∧ ((16376571/39062500) ≤ Real.sin (1387/512) ∧ Real.sin (1387/512) ≤ (4192402177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (2517369/16777216) ≤ (((18:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (21/32) 84 128 (2517369/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((18:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1287433/8388608) :=
  rpow_hi 18 (by norm_num) (83/128) 83 128 (1287433/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((-2370519293/2500000000) ≤ Real.cos (887/256) ∧ Real.cos (887/256) ≤ (-9482077171/10000000000)) ∧ ((-3176509487/10000000000) ≤ Real.sin (887/256) ∧ Real.sin (887/256) ≤ (-1588254743/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (2429615/16777216) ≤ (((19:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (21/32) 84 128 (2429615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((19:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2486157/16777216) :=
  rpow_hi 19 (by norm_num) (83/128) 83 128 (2486157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((-252878859/500000000) ≤ Real.cos (8565/2048) ∧ Real.cos (8565/2048) ≤ (-5057577179/10000000000)) ∧ ((-2156688913/2500000000) ≤ Real.sin (8565/2048) ∧ Real.sin (8565/2048) ≤ (-8626755651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp122 : (293649/2097152) ≤ (((20:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (21/32) 84 128 (293649/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((20:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1202413/8388608) :=
  rpow_hi 20 (by norm_num) (83/128) 83 128 (1202413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((1508030383/10000000000) ≤ Real.cos (9961/2048) ∧ Real.cos (9961/2048) ≤ (94251899/625000000)) ∧ ((-617852393/625000000) ≤ Real.sin (9961/2048) ∧ Real.sin (9961/2048) ≤ (-9885638287/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (1137583/8388608) ≤ (((21:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (21/32) 84 128 (1137583/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((21:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2329935/16777216) :=
  rpow_hi 21 (by norm_num) (83/128) 83 128 (2329935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((7185889551/10000000000) ≤ Real.cos (11293/2048) ∧ Real.cos (11293/2048) ≤ (449118097/625000000)) ∧ ((-1390870107/2000000000) ≤ Real.sin (11293/2048) ∧ Real.sin (11293/2048) ≤ (-3477175267/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (2206757/16777216) ≤ (((22:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 22 (by norm_num) (21/32) 84 128 (2206757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((22:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2260701/16777216) :=
  rpow_hi 22 (by norm_num) (83/128) 83 128 (2260701/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((618218713/625000000) ≤ Real.cos (6283/1024) ∧ Real.cos (6283/1024) ≤ (9891499409/10000000000)) ∧ ((-58763791/400000000) ≤ Real.sin (6283/1024) ∧ Real.sin (6283/1024) ≤ (-734547387/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (2143313/16777216) ≤ (((23:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 23 (by norm_num) (21/32) 84 128 (2143313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((23:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2196469/16777216) :=
  rpow_hi 23 (by norm_num) (83/128) 83 128 (2196469/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((1802843607/2000000000) ≤ Real.cos (917/2048) ∧ Real.cos (917/2048) ≤ (2253554509/2500000000)) ∧ ((8658839/20000000) ≤ Real.sin (917/2048) ∧ Real.sin (917/2048) ≤ (4329419501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (1042139/8388608) ≤ (((24:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 24 (by norm_num) (21/32) 84 128 (1042139/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((24:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2136681/16777216) :=
  rpow_hi 24 (by norm_num) (83/128) 83 128 (2136681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((1049193933/2000000000) ≤ Real.cos (1043/1024) ∧ Real.cos (1043/1024) ≤ (2622984833/5000000000)) ∧ ((1064188381/1250000000) ≤ Real.sin (1043/1024) ∧ Real.sin (1043/1024) ≤ (8513507049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (2029183/16777216) ≤ (((25:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 25 (by norm_num) (21/32) 84 128 (2029183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((25:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (65027/524288) :=
  rpow_hi 25 (by norm_num) (83/128) 83 128 (65027/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((-4815545859/5000000000) ≤ Real.cos (437/128) ∧ Real.cos (437/128) ≤ (-9631091717/10000000000)) ∧ ((-2691109869/10000000000) ≤ Real.sin (437/128) ∧ Real.sin (437/128) ≤ (-672777467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-4716484989/5000000000) ≤ Real.cos (5741/2048) ∧ Real.cos (5741/2048) ≤ (-9432969977/10000000000)) ∧ ((3319499571/10000000000) ≤ Real.sin (5741/2048) ∧ Real.sin (5741/2048) ≤ (829874893/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((1710335579/2000000000) ≤ Real.cos (279/512) ∧ Real.cos (279/512) ≤ (1068959737/1250000000)) ∧ ((5183512821/10000000000) ≤ Real.sin (279/512) ∧ Real.sin (279/512) ≤ (2591756411/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-2163421049/2500000000) ≤ Real.cos (7509/2048) ∧ Real.cos (7509/2048) ≤ (-1730736839/2000000000)) ∧ ((-1252840519/2500000000) ≤ Real.sin (7509/2048) ∧ Real.sin (7509/2048) ≤ (-200454483/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((9978293707/10000000000) ≤ Real.cos (12733/2048) ∧ Real.cos (12733/2048) ≤ (2494573427/2500000000)) ∧ ((-5268197/80000000) ≤ Real.sin (12733/2048) ∧ Real.sin (12733/2048) ≤ (-41157789/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-496900953/1000000000) ≤ Real.cos (2141/1024) ∧ Real.cos (2141/1024) ≤ (-4969009529/10000000000)) ∧ ((4339036307/5000000000) ≤ Real.sin (2141/1024) ∧ Real.sin (2141/1024) ≤ (1735614523/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-3420629583/5000000000) ≤ Real.cos (2027/512) ∧ Real.cos (2027/512) ≤ (-1368251833/2000000000)) ∧ ((-3646819609/5000000000) ≤ Real.sin (2027/512) ∧ Real.sin (2027/512) ≤ (-7293639217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((3898092259/5000000000) ≤ Real.cos (5741/1024) ∧ Real.cos (5741/1024) ≤ (7796184519/10000000000)) ∧ ((-6262547961/10000000000) ≤ Real.sin (5741/1024) ∧ Real.sin (5741/1024) ≤ (-156563699/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((1397191503/2000000000) ≤ Real.cos (1633/2048) ∧ Real.cos (1633/2048) ≤ (1746489379/2500000000)) ∧ ((7155165797/10000000000) ≤ Real.sin (1633/2048) ∧ Real.sin (1633/2048) ≤ (3577582899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-1328099037/2500000000) ≤ Real.cos (1091/512) ∧ Real.cos (1091/512) ≤ (-5312396147/10000000000)) ∧ ((8472216189/10000000000) ≤ Real.sin (1091/512) ∧ Real.sin (1091/512) ≤ (847221619/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-305857467/312500000) ≤ Real.cos (6857/2048) ∧ Real.cos (6857/2048) ≤ (-9787438943/10000000000)) ∧ ((-2050862971/10000000000) ≤ Real.sin (6857/2048) ∧ Real.sin (6857/2048) ≤ (-205086297/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-2421833307/10000000000) ≤ Real.cos (4575/1024) ∧ Real.cos (4575/1024) ≤ (-1210916653/5000000000)) ∧ ((-4851152529/5000000000) ≤ Real.sin (4575/1024) ∧ Real.sin (4575/1024) ≤ (-9702305057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((7121063337/10000000000) ≤ Real.cos (5637/1024) ∧ Real.cos (5637/1024) ≤ (3560531669/5000000000)) ∧ ((-7020716271/10000000000) ≤ Real.sin (5637/1024) ∧ Real.sin (5637/1024) ≤ (-702071627/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((2456410533/2500000000) ≤ Real.cos (383/2048) ∧ Real.cos (383/2048) ≤ (9825642133/10000000000)) ∧ ((232404439/1250000000) ≤ Real.sin (383/2048) ∧ Real.sin (383/2048) ≤ (1859235513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((2313119483/5000000000) ≤ Real.cos (279/256) ∧ Real.cos (279/256) ≤ (4626238967/10000000000)) ∧ ((4432773201/5000000000) ≤ Real.sin (279/256) ∧ Real.sin (279/256) ≤ (8865546403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-3589959921/10000000000) ≤ Real.cos (3969/2048) ∧ Real.cos (3969/2048) ≤ (-44874499/125000000)) ∧ ((9333391011/10000000000) ≤ Real.sin (3969/2048) ∧ Real.sin (3969/2048) ≤ (2333347753/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-9193827189/10000000000) ≤ Real.cos (2803/1024) ∧ Real.cos (2803/1024) ≤ (-2298456797/2500000000)) ∧ ((983410571/2500000000) ≤ Real.sin (2803/1024) ∧ Real.sin (2803/1024) ≤ (786728457/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-9619172593/10000000000) ≤ Real.cos (7001/2048) ∧ Real.cos (7001/2048) ≤ (-601198287/625000000)) ∧ ((-2733407881/10000000000) ≤ Real.sin (7001/2048) ∧ Real.sin (7001/2048) ≤ (-68335197/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-9457029491/10000000000) ≤ Real.cos (1439/512) ∧ Real.cos (1439/512) ≤ (-945702949/1000000000)) ∧ ((1625161009/5000000000) ≤ Real.sin (1439/512) ∧ Real.sin (1439/512) ≤ (3250322019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((425161067/500000000) ≤ Real.cos (1135/2048) ∧ Real.cos (1135/2048) ≤ (8503221341/10000000000)) ∧ ((5262625469/10000000000) ≤ Real.sin (1135/2048) ∧ Real.sin (1135/2048) ≤ (526262547/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-8599352951/10000000000) ≤ Real.cos (7531/2048) ∧ Real.cos (7531/2048) ≤ (-171987059/200000000)) ∧ ((-5104030647/10000000000) ≤ Real.sin (7531/2048) ∧ Real.sin (7531/2048) ≤ (-2552015323/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((9985325469/10000000000) ≤ Real.cos (12757/2048) ∧ Real.cos (12757/2048) ≤ (998532547/1000000000)) ∧ ((-108309791/2000000000) ≤ Real.sin (12757/2048) ∧ Real.sin (12757/2048) ≤ (-270774477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-507877699/1000000000) ≤ Real.cos (1077/512) ∧ Real.cos (1077/512) ≤ (-5078776989/10000000000)) ∧ ((4307145931/5000000000) ≤ Real.sin (1077/512) ∧ Real.sin (1077/512) ≤ (8614291863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-3370452587/5000000000) ≤ Real.cos (1017/256) ∧ Real.cos (1017/256) ≤ (-6740905173/10000000000)) ∧ ((-7386487491/10000000000) ≤ Real.sin (1017/256) ∧ Real.sin (1017/256) ≤ (-738648749/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((1577416271/2000000000) ≤ Real.cos (1439/256) ∧ Real.cos (1439/256) ≤ (1971770339/2500000000)) ∧ ((-6147678237/10000000000) ≤ Real.sin (1439/256) ∧ Real.sin (1439/256) ≤ (-1536919559/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((3438427811/5000000000) ≤ Real.cos (13/16) ∧ Real.cos (13/16) ≤ (6876855623/10000000000)) ∧ ((907510819/1250000000) ≤ Real.sin (13/16) ∧ Real.sin (13/16) ≤ (7260086553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((-5444120667/10000000000) ≤ Real.cos (1099/512) ∧ Real.cos (1099/512) ≤ (-2722060333/5000000000)) ∧ ((1048522399/1250000000) ≤ Real.sin (1099/512) ∧ Real.sin (1099/512) ≤ (8388179193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-4876022121/5000000000) ≤ Real.cos (6891/2048) ∧ Real.cos (6891/2048) ≤ (-9752044241/10000000000)) ∧ ((-276632459/1250000000) ≤ Real.sin (6891/2048) ∧ Real.sin (6891/2048) ≤ (-2213059671/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-1127838423/5000000000) ≤ Real.cos (9185/2048) ∧ Real.cos (9185/2048) ≤ (-451135369/2000000000)) ∧ ((-974227499/1000000000) ≤ Real.sin (9185/2048) ∧ Real.sin (9185/2048) ≤ (-9742274989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((7240000567/10000000000) ≤ Real.cos (11309/2048) ∧ Real.cos (11309/2048) ≤ (905000071/1250000000)) ∧ ((-1379599823/2000000000) ≤ Real.sin (11309/2048) ∧ Real.sin (11309/2048) ≤ (-3448999557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((1958288793/2000000000) ≤ Real.cos (419/2048) ∧ Real.cos (419/2048) ≤ (4895721983/5000000000)) ∧ ((507913937/2500000000) ≤ Real.sin (419/2048) ∧ Real.sin (419/2048) ≤ (2031655749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((2232662073/5000000000) ≤ Real.cos (2269/2048) ∧ Real.cos (2269/2048) ≤ (4465324147/10000000000)) ∧ ((8947674573/10000000000) ≤ Real.sin (2269/2048) ∧ Real.sin (2269/2048) ≤ (4473837287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((-1881255093/5000000000) ≤ Real.cos (4007/2048) ∧ Real.cos (4007/2048) ≤ (-752502037/2000000000)) ∧ ((9265177661/10000000000) ≤ Real.sin (4007/2048) ∧ Real.sin (4007/2048) ≤ (4632588831/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-9267063939/10000000000) ≤ Real.cos (5645/2048) ∧ Real.cos (5645/2048) ≤ (-4633531969/5000000000)) ∧ ((1878930943/5000000000) ≤ Real.sin (5645/2048) ∧ Real.sin (5645/2048) ≤ (3757861887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((-372700343/400000000) ≤ Real.cos (7195/2048) ∧ Real.cos (7195/2048) ≤ (-4658754287/5000000000)) ∧ ((-907745627/2500000000) ≤ Real.sin (7195/2048) ∧ Real.sin (7195/2048) ≤ (-3630982507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (310769/2097152) ≤ (((19:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (83/128) 83 128 (310769/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((19:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1272005/8388608) :=
  rpow_hi 19 (by norm_num) (41/64) 82 128 (1272005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((-962449293/1000000000) ≤ Real.cos (6997/2048) ∧ Real.cos (6997/2048) ≤ (-9624492929/10000000000)) ∧ ((-2714615233/10000000000) ≤ Real.sin (6997/2048) ∧ Real.sin (6997/2048) ≤ (-42415863/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((-2361466193/2500000000) ≤ Real.cos (5749/2048) ∧ Real.cos (5749/2048) ≤ (-9445864771/10000000000)) ∧ ((8206567/25000000) ≤ Real.sin (5749/2048) ∧ Real.sin (5749/2048) ≤ (3282626801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((1705763257/2000000000) ≤ Real.cos (1125/2048) ∧ Real.cos (1125/2048) ≤ (4264408143/5000000000)) ∧ ((81578801/156250000) ≤ Real.sin (1125/2048) ∧ Real.sin (1125/2048) ≤ (1044208653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((-8626643007/10000000000) ≤ Real.cos (235/64) ∧ Real.cos (235/64) ≤ (-4313321503/5000000000)) ∧ ((-1264442329/2500000000) ≤ Real.sin (235/64) ∧ Real.sin (235/64) ≤ (-1011553863/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt180 : ((499099047/500000000) ≤ Real.cos (12745/2048) ∧ Real.cos (12745/2048) ≤ (9981980941/10000000000)) ∧ ((-60004709/1000000000) ≤ Real.sin (12745/2048) ∧ Real.sin (12745/2048) ≤ (-600047089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt181 : ((-200959779/400000000) ≤ Real.cos (4295/2048) ∧ Real.cos (4295/2048) ≤ (-2511997237/5000000000)) ∧ ((864635643/1000000000) ≤ Real.sin (4295/2048) ∧ Real.sin (4295/2048) ≤ (8646356431/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((-6791240847/10000000000) ≤ Real.cos (4061/1024) ∧ Real.cos (4061/1024) ≤ (-3395620423/5000000000)) ∧ ((-3670117429/5000000000) ≤ Real.sin (4061/1024) ∧ Real.sin (4061/1024) ≤ (-7340234857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((784184327/1000000000) ≤ Real.cos (11497/2048) ∧ Real.cos (11497/2048) ≤ (7841843271/10000000000)) ∧ ((-6205279537/10000000000) ≤ Real.sin (11497/2048) ∧ Real.sin (11497/2048) ≤ (-387829971/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((3464922579/5000000000) ≤ Real.cos (1649/2048) ∧ Real.cos (1649/2048) ≤ (6929845159/10000000000)) ∧ ((3604762339/5000000000) ≤ Real.sin (1649/2048) ∧ Real.sin (1649/2048) ≤ (7209524679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((-5378422543/10000000000) ≤ Real.cos (1095/512) ∧ Real.cos (1095/512) ≤ (-2689211271/5000000000)) ∧ ((8430454967/10000000000) ≤ Real.sin (1095/512) ∧ Real.sin (1095/512) ≤ (1053806871/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((-1954015637/2000000000) ≤ Real.cos (3437/1024) ∧ Real.cos (3437/1024) ≤ (-1221259773/1250000000)) ∧ ((-2132034773/10000000000) ≤ Real.sin (3437/1024) ∧ Real.sin (3437/1024) ≤ (-533008693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt187 : ((-23364667/100000000) ≤ Real.cos (573/128) ∧ Real.cos (573/128) ≤ (-2336466699/10000000000)) ∧ ((-9723215691/10000000000) ≤ Real.sin (573/128) ∧ Real.sin (573/128) ≤ (-972321569/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((897811627/1250000000) ≤ Real.cos (2823/512) ∧ Real.cos (2823/512) ≤ (7182493017/10000000000)) ∧ ((-6957858441/10000000000) ≤ Real.sin (2823/512) ∧ Real.sin (2823/512) ≤ (-173946461/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt189 : ((613057619/625000000) ≤ Real.cos (401/2048) ∧ Real.cos (401/2048) ≤ (1961784381/2000000000)) ∧ ((1945520773/10000000000) ≤ Real.sin (401/2048) ∧ Real.sin (401/2048) ≤ (972760387/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((2274070723/5000000000) ≤ Real.cos (1125/1024) ∧ Real.cos (1125/1024) ≤ (4548141447/10000000000)) ∧ ((8905863763/10000000000) ≤ Real.sin (1125/1024) ∧ Real.sin (1125/1024) ≤ (2226465941/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt191 : ((-735278653/2000000000) ≤ Real.cos (997/512) ∧ Real.cos (997/512) ≤ (-229774579/625000000)) ∧ ((9299684541/10000000000) ≤ Real.sin (997/512) ∧ Real.sin (997/512) ≤ (4649842271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt192 : ((-4615901331/5000000000) ≤ Real.cos (2813/1024) ∧ Real.cos (2813/1024) ≤ (-9231802661/10000000000)) ∧ ((3843672673/10000000000) ≤ Real.sin (2813/1024) ∧ Real.sin (2813/1024) ≤ (1921836337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt193 : ((-1870504507/2000000000) ≤ Real.cos (7175/2048) ∧ Real.cos (7175/2048) ≤ (-4676261267/5000000000)) ∧ ((-1769909761/5000000000) ≤ Real.sin (7175/2048) ∧ Real.sin (7175/2048) ≤ (-3539819521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt194 : ((-943364419/2000000000) ≤ Real.cos (8645/2048) ∧ Real.cos (8645/2048) ≤ (-2358411047/5000000000)) ∧ ((-8817686167/10000000000) ≤ Real.sin (8645/2048) ∧ Real.sin (8645/2048) ≤ (-4408843083/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt195 : ((1907321107/10000000000) ≤ Real.cos (2511/512) ∧ Real.cos (2511/512) ≤ (476830277/2500000000)) ∧ ((-2454105313/2500000000) ≤ Real.sin (2511/512) ∧ Real.sin (2511/512) ≤ (-9816421251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt196 : ((93312539/125000000) ≤ Real.cos (11377/2048) ∧ Real.cos (11377/2048) ≤ (7465003121/10000000000)) ∧ ((-3326925323/5000000000) ≤ Real.sin (11377/2048) ∧ Real.sin (11377/2048) ≤ (-1330770129/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt197 : ((4971968439/5000000000) ≤ Real.cos (12651/2048) ∧ Real.cos (12651/2048) ≤ (9943936879/10000000000)) ∧ ((-1057411633/10000000000) ≤ Real.sin (12651/2048) ∧ Real.sin (12651/2048) ≤ (-66088227/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt198 : ((35298093/40000000) ≤ Real.cos (1003/2048) ∧ Real.cos (1003/2048) ≤ (8824523251/10000000000)) ∧ ((4704018431/10000000000) ≤ Real.sin (1003/2048) ∧ Real.sin (1003/2048) ≤ (4593768/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt199 : ((4883949393/10000000000) ≤ Real.cos (543/512) ∧ Real.cos (543/512) ≤ (2441974697/5000000000)) ∧ ((4363113519/5000000000) ≤ Real.sin (543/512) ∧ Real.sin (543/512) ≤ (8726227039/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((-96422761/2500000000) ≤ Real.cos (103/64) ∧ Real.cos (103/64) ≤ (-385691043/10000000000)) ∧ ((1249069919/1250000000) ≤ Real.sin (103/64) ∧ Real.sin (103/64) ≤ (9992559353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (1977621/16777216) ≤ (((26:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 26 (by norm_num) (21/32) 84 128 (1977621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((26:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1014305/8388608) :=
  rpow_hi 26 (by norm_num) (83/128) 83 128 (1014305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((-9696309001/10000000000) ≤ Real.cos (1735/512) ∧ Real.cos (1735/512) ≤ (-9696309/10000000)) ∧ ((-1222864647/5000000000) ≤ Real.sin (1735/512) ∧ Real.sin (1735/512) ≤ (-2445729293/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (2647019/4194304) ≤ (((2:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (85/128) 85 128 (2647019/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 84 128 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((-1858867707/2000000000) ≤ Real.cos (1415/512) ∧ Real.cos (1415/512) ≤ (-4647169267/5000000000)) ∧ ((230617981/625000000) ≤ Real.sin (1415/512) ∧ Real.sin (1415/512) ≤ (3689887697/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (4044375/8388608) ≤ (((3:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (85/128) 85 128 (4044375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 84 128 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((1760289861/2000000000) ≤ Real.cos (1013/2048) ∧ Real.cos (1013/2048) ≤ (4400724653/5000000000)) ∧ ((1186762669/2500000000) ≤ Real.sin (1013/2048) ∧ Real.sin (1013/2048) ≤ (4747050677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp210 : (835265/2097152) ≤ (((4:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (85/128) 85 128 (835265/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 84 128 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt212 : ((-8930103541/10000000000) ≤ Real.cos (3695/1024) ∧ Real.cos (3695/1024) ≤ (-446505177/500000000)) ∧ ((-4500361181/10000000000) ≤ Real.sin (3695/1024) ∧ Real.sin (3695/1024) ≤ (-225018059/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp213 : (5761823/16777216) ≤ (((5:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (85/128) 85 128 (5761823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 84 128 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt215 : ((30982889/31250000) ≤ Real.cos (1575/256) ∧ Real.cos (1575/256) ≤ (9914524481/10000000000)) ∧ ((-1304685527/10000000000) ≤ Real.sin (1575/256) ∧ Real.sin (1575/256) ≤ (-652342763/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp216 : (5104799/16777216) ≤ (((6:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (85/128) 85 128 (5104799/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 84 128 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt218 : ((-4342659397/10000000000) ≤ Real.cos (4137/2048) ∧ Real.cos (4137/2048) ≤ (-1085664849/2500000000)) ∧ ((9007847099/10000000000) ≤ Real.sin (4137/2048) ∧ Real.sin (4137/2048) ≤ (90078471/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp219 : (2304049/8388608) ≤ (((7:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (85/128) 85 128 (2304049/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 84 128 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt221 : ((-3686578561/5000000000) ≤ Real.cos (7953/2048) ∧ Real.cos (7953/2048) ≤ (-7373157121/10000000000)) ∧ ((-337774163/500000000) ≤ Real.sin (7953/2048) ∧ Real.sin (7953/2048) ≤ (-6755483259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp222 : (1054269/4194304) ≤ (((8:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (85/128) 85 128 (1054269/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 84 128 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt224 : ((3636797881/5000000000) ≤ Real.cos (11319/2048) ∧ Real.cos (11319/2048) ≤ (7273595763/10000000000)) ∧ ((-343128273/500000000) ≤ Real.sin (11319/2048) ∧ Real.sin (11319/2048) ≤ (-6862565459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp225 : (1949903/8388608) ≤ (((9:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (85/128) 85 128 (1949903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 84 128 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt227 : ((7558354481/10000000000) ≤ Real.cos (731/1024) ∧ Real.cos (731/1024) ≤ (3779177241/5000000000)) ∧ ((6547616171/10000000000) ≤ Real.sin (731/1024) ∧ Real.sin (731/1024) ≤ (1636904043/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp228 : (1818139/8388608) ≤ (((10:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (85/128) 85 128 (1818139/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 84 128 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt230 : ((-4450113/9765625) ≤ Real.cos (2093/1024) ∧ Real.cos (2093/1024) ≤ (-4556915711/10000000000)) ∧ ((278168043/312500000) ≤ Real.sin (2093/1024) ∧ Real.sin (2093/1024) ≤ (8901377377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp231 : (3413263/16777216) ≤ (((11:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (85/128) 85 128 (3413263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((11:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3477813/16777216) :=
  rpow_hi 11 (by norm_num) (21/32) 84 128 (3477813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt233 : ((-9931973333/10000000000) ≤ Real.cos (6673/2048) ∧ Real.cos (6673/2048) ≤ (-2482993333/2500000000)) ∧ ((-1164433653/10000000000) ≤ Real.sin (6673/2048) ∧ Real.sin (6673/2048) ≤ (-291108413/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp234 : (3221631/16777216) ≤ (((12:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (85/128) 85 128 (3221631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((12:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3284789/16777216) :=
  rpow_hi 12 (by norm_num) (21/32) 84 128 (3284789/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt236 : ((-3310244073/10000000000) ≤ Real.cos (35/8) ∧ Real.cos (35/8) ≤ (-413780509/1250000000)) ∧ ((-2359055481/2500000000) ≤ Real.sin (35/8) ∧ Real.sin (35/8) ≤ (-9436221923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp237 : (1527431/8388608) ≤ (((13:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (85/128) 85 128 (1527431/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((13:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3116699/16777216) :=
  rpow_hi 13 (by norm_num) (21/32) 84 128 (3116699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt239 : ((401099857/625000000) ≤ Real.cos (5539/1024) ∧ Real.cos (5539/1024) ≤ (6417597713/10000000000)) ∧ ((-7669057283/10000000000) ≤ Real.sin (5539/1024) ∧ Real.sin (5539/1024) ≤ (-3834528641/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp240 : (727041/4194304) ≤ (((14:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (85/128) 85 128 (727041/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((14:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2968751/16777216) :=
  rpow_hi 14 (by norm_num) (21/32) 84 128 (2968751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt242 : ((4980269547/5000000000) ≤ Real.cos (91/1024) ∧ Real.cos (91/1024) ≤ (1992107819/2000000000)) ∧ ((11093783/125000000) ≤ Real.sin (91/1024) ∧ Real.sin (91/1024) ≤ (887502641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp243 : (2777931/16777216) ≤ (((15:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (85/128) 85 128 (2777931/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((15:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1418667/8388608) :=
  rpow_hi 15 (by norm_num) (21/32) 84 128 (1418667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt245 : ((2746550987/5000000000) ≤ Real.cos (1013/1024) ∧ Real.cos (1013/1024) ≤ (219724079/400000000)) ∧ ((1044523147/1250000000) ≤ Real.sin (1013/1024) ∧ Real.sin (1013/1024) ≤ (8356185177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp246 : (1330695/8388608) ≤ (((16:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (85/128) 85 128 (1330695/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (((16:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 16 (by norm_num) (21/32) 84 128 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt248 : ((-261102949/1000000000) ≤ Real.cos (1879/1024) ∧ Real.cos (1879/1024) ≤ (-2611029489/10000000000)) ∧ ((4826554801/5000000000) ≤ Real.sin (1879/1024) ∧ Real.sin (1879/1024) ≤ (9653109603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp249 : (2556375/16777216) ≤ (((17:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (85/128) 85 128 (2556375/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((17:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1306797/8388608) :=
  rpow_hi 17 (by norm_num) (21/32) 84 128 (1306797/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (43/64) 86 128 (10530895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((2:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (10588081/16777216) :=
  rpow_hi 2 (by norm_num) (85/128) 85 128 (10588081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (43/64) 86 128 (4009811/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((3:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (8088755/16777216) :=
  rpow_hi 3 (by norm_num) (85/128) 85 128 (8088755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (43/64) 86 128 (1652535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((4:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (6682125/16777216) :=
  rpow_hi 4 (by norm_num) (85/128) 85 128 (6682125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (43/64) 86 128 (5689829/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((5:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (1440457/4194304) :=
  rpow_hi 5 (by norm_num) (85/128) 85 128 (1440457/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (43/64) 86 128 (5033839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((6:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (1276201/4194304) :=
  rpow_hi 6 (by norm_num) (85/128) 85 128 (1276201/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (43/64) 86 128 (2269287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((7:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (4608103/16777216) :=
  rpow_hi 7 (by norm_num) (85/128) 85 128 (4608103/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (43/64) 86 128 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((8:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (4217081/16777216) :=
  rpow_hi 8 (by norm_num) (85/128) 85 128 (4217081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (43/64) 86 128 (3833433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((9:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (3899811/16777216) :=
  rpow_hi 9 (by norm_num) (85/128) 85 128 (3899811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (43/64) 86 128 (1785725/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((10:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (3636283/16777216) :=
  rpow_hi 10 (by norm_num) (85/128) 85 128 (3636283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (43/64) 86 128 (837479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((11:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (853317/4194304) :=
  rpow_hi 11 (by norm_num) (85/128) 85 128 (853317/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (43/64) 86 128 (3159691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((12:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (805409/4194304) :=
  rpow_hi 12 (by norm_num) (85/128) 85 128 (805409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (43/64) 86 128 (2994255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((13:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (3054867/16777216) :=
  rpow_hi 13 (by norm_num) (85/128) 85 128 (3054867/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (43/64) 86 128 (1424409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((14:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (2908169/16777216) :=
  rpow_hi 14 (by norm_num) (85/128) 85 128 (2908169/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (43/64) 86 128 (84993/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((15:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (173621/1048576) :=
  rpow_hi 15 (by norm_num) (85/128) 85 128 (173621/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (1302181/8388608) ≤ (((16:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (43/64) 86 128 (1302181/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((16:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (2661395/16777216) :=
  rpow_hi 16 (by norm_num) (85/128) 85 128 (2661395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt281 : ((-9673202181/10000000000) ≤ Real.cos (6959/2048) ∧ Real.cos (6959/2048) ≤ (-483660109/500000000)) ∧ ((-507115749/2000000000) ≤ Real.sin (6959/2048) ∧ Real.sin (6959/2048) ≤ (-316947343/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((-4672827193/5000000000) ≤ Real.cos (5689/2048) ∧ Real.cos (5689/2048) ≤ (-1869130877/2000000000)) ∧ ((711582577/2000000000) ≤ Real.sin (5689/2048) ∧ Real.sin (5689/2048) ≤ (1778956443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((68080121/78125000) ≤ Real.cos (525/1024) ∧ Real.cos (525/1024) ≤ (8714255489/10000000000)) ∧ ((4905277899/10000000000) ≤ Real.sin (525/1024) ∧ Real.sin (525/1024) ≤ (49052779/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((-1766730439/2000000000) ≤ Real.cos (7433/2048) ∧ Real.cos (7433/2048) ≤ (-4416826097/5000000000)) ∧ ((-1171713193/2500000000) ≤ Real.sin (7433/2048) ∧ Real.sin (7433/2048) ≤ (-4686852771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((9942377267/10000000000) ≤ Real.cos (1581/256) ∧ Real.cos (1581/256) ≤ (2485594317/2500000000)) ∧ ((-1071976807/10000000000) ≤ Real.sin (1581/256) ∧ Real.sin (1581/256) ≤ (-535988403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt286 : ((-142946641/312500000) ≤ Real.cos (2095/1024) ∧ Real.cos (2095/1024) ≤ (-4574292511/10000000000)) ∧ ((4446230089/5000000000) ≤ Real.sin (2095/1024) ∧ Real.sin (2095/1024) ≤ (8892460179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt287 : ((-7182307053/10000000000) ≤ Real.cos (4005/1024) ∧ Real.cos (4005/1024) ≤ (-1795576763/2500000000)) ∧ ((-6958050403/10000000000) ≤ Real.sin (4005/1024) ∧ Real.sin (4005/1024) ≤ (-3479025201/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt288 : ((373574873/500000000) ≤ Real.cos (11379/2048) ∧ Real.cos (11379/2048) ≤ (7471497461/10000000000)) ∧ ((-6646557433/10000000000) ≤ Real.sin (11379/2048) ∧ Real.sin (11379/2048) ≤ (-830819679/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt289 : ((1839175657/2500000000) ≤ Real.cos (381/512) ∧ Real.cos (381/512) ≤ (7356702629/10000000000)) ∧ ((169334961/250000000) ≤ Real.sin (381/512) ∧ Real.sin (381/512) ≤ (6773398441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt290 : ((-2418543881/5000000000) ≤ Real.cos (4251/2048) ∧ Real.cos (4251/2048) ≤ (-4837087761/10000000000)) ∧ ((8752290099/10000000000) ≤ Real.sin (4251/2048) ∧ Real.sin (4251/2048) ≤ (87522901/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt291 : ((-4944285717/5000000000) ≤ Real.cos (1685/512) ∧ Real.cos (1685/512) ≤ (-9888571433/10000000000)) ∧ ((-297735117/2000000000) ≤ Real.sin (1685/512) ∧ Real.sin (1685/512) ≤ (-5815139/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt292 : ((-149525303/500000000) ≤ Real.cos (9029/2048) ∧ Real.cos (9029/2048) ≤ (-2990506059/10000000000)) ∧ ((-9542372531/10000000000) ≤ Real.sin (9029/2048) ∧ Real.sin (9029/2048) ≤ (-954237253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt293 : ((667955893/1000000000) ≤ Real.cos (11149/2048) ∧ Real.cos (11149/2048) ≤ (6679558931/10000000000)) ∧ ((-7442008633/10000000000) ≤ Real.sin (11149/2048) ∧ Real.sin (11149/2048) ≤ (-930251079/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt294 : ((2480646063/2500000000) ≤ Real.cos (255/2048) ∧ Real.cos (255/2048) ≤ (9922584253/10000000000)) ∧ ((124190247/1000000000) ≤ Real.sin (255/2048) ∧ Real.sin (255/2048) ≤ (1241902471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt295 : ((5183474727/10000000000) ≤ Real.cos (2101/2048) ∧ Real.cos (2101/2048) ≤ (647934341/1250000000)) ∧ ((1710340197/2000000000) ≤ Real.sin (2101/2048) ∧ Real.sin (2101/2048) ≤ (4275850493/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt296 : ((-2972033049/10000000000) ≤ Real.cos (3835/2048) ∧ Real.cos (3835/2048) ≤ (-371504131/1250000000)) ∧ ((2387035551/2500000000) ≤ Real.sin (3835/2048) ∧ Real.sin (3835/2048) ≤ (1909628441/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt297 : ((-356501469/400000000) ≤ Real.cos (2735/1024) ∧ Real.cos (2735/1024) ≤ (-2228134181/2500000000)) ∧ ((1133762793/2500000000) ≤ Real.sin (2735/1024) ∧ Real.sin (2735/1024) ≤ (4535051173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp298 : (2461161/16777216) ≤ (((18:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (85/128) 85 128 (2461161/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (((18:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1258687/8388608) :=
  rpow_hi 18 (by norm_num) (21/32) 84 128 (1258687/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (625103/4194304) ≤ (((17:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (43/64) 86 128 (625103/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((17:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (639095/4194304) :=
  rpow_hi 17 (by norm_num) (85/128) 85 128 (639095/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (83/128)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-45/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1239489527/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6156043203/10000000000) := imul_px (-1239489527/2000000000) (-6156043203/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1683552533/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-822540833/5000000000) := imul_px (-1683552533/10000000000) (-822540833/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (760510473/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3843956797/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1683552533/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-822540833/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4649337733/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-459659521/1000000000) := imul_px (-4649337733/10000000000) (-459659521/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (837918319/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (431464763/2500000000) := imul_nn (837918319/5000000000) (431464763/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-105848171/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-752638413/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1543179/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (40388693/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3509304323/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3567353361/10000000000) := imul_nn (3509304323/10000000000) (3567353361/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1013956273/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2084082557/10000000000) := imul_nn (1013956273/5000000000) (2084082557/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (532503791/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (703678737/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2020196651/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2164859943/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3132289173/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3074833399/10000000000) := imul_px (-3132289173/10000000000) (-3074833399/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1738811187/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1683923709/10000000000) := imul_px (-1738811187/10000000000) (-1683923709/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-234885109/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-260118451/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (35173183/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (240468117/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3114869651/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3162246009/10000000000) := imul_nn (3114869651/10000000000) (3162246009/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-302128163/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-52082713/2000000000) := imul_px (-302128163/10000000000) (-52082713/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2645099433/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1451063779/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-20742699/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (220522669/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-69006339/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-265289771/2000000000) := imul_px (-69006339/500000000) (-265289771/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1241913493/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (507977461/2000000000) := imul_nn (1241913493/5000000000) (507977461/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1264972653/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1575678703/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2463084287/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1380204987/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1870622557/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-453621993/2500000000) := imul_px (-1870622557/10000000000) (-453621993/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1887854797/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1831682237/10000000000) := imul_px (-1887854797/10000000000) (-1831682237/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-37853119/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-238809269/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (57522949/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (928727737/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1819849541/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1874645161/10000000000) := imul_nn (1819849541/10000000000) (1874645161/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1600598963/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-773251/5000000) := imul_px (-1600598963/10000000000) (-773251/5000000) hp9 hs9 (by norm_num)
  have hS9 : (1214199637/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (408958973/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1025369473/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-617774263/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (321113173/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (414760799/2500000000) := imul_nn (321113173/2000000000) (414760799/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1546952387/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (32005397/200000000) := imul_nn (1546952387/10000000000) (32005397/200000000) hp10 hs10 (by norm_num)
  have hS10 : (1409882751/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (205929943/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (260791457/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (982495587/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-219968357/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-524968791/5000000000) := imul_px (-219968357/2000000000) (-524968791/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (181549529/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1867407471/10000000000) := imul_nn (181549529/1000000000) (1867407471/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1719923717/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1122470753/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (584269551/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1424951529/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1003805737/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-392655761/2000000000) := imul_px (-1003805737/5000000000) (-392655761/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-184247163/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-65827671/2000000000) := imul_px (-184247163/5000000000) (-65827671/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-287687757/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (281662701/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (984291939/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2520764703/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-547159107/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-63132507/1250000000) := imul_px (-547159107/10000000000) (-63132507/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-931904283/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-363568223/2000000000) := imul_px (-931904283/5000000000) (-363568223/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-52177929/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-44679471/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6548457/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (175730897/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1229836711/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (639711279/5000000000) := imul_nn (1229836711/10000000000) (639711279/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1350675131/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-260177961/2000000000) := imul_px (-1350675131/10000000000) (-260177961/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (394989847/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1056025203/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1245899819/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-597966217/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (85263227/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (436666399/2500000000) := imul_nn (85263227/500000000) (436666399/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (9758593/400000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (35146759/1250000000) := imul_nn (9758593/400000000) (35146759/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (2100254387/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2802690799/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-500967497/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-63358429/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1420041/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (403165893/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (425549591/5000000000) := imul_nn (403165893/5000000000) (425549591/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (11187271/78125000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1478806127/10000000000) := imul_nn (11187271/78125000) (1478806127/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2906586173/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3653789981/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (215017847/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (581006991/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2672085/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2731895/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-54160897/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-501200931/10000000000) := imul_px (-54160897/1000000000) (-501200931/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (375502919/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (772838729/5000000000) := imul_nn (375502919/2500000000) (772838729/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2364977203/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (63051781/200000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (193204737/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (33846143/125000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-113296169/1000000000) (-831437297/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (6749430131/2500000000) (7570826901/2000000000) hT hI17 (by norm_num)
  have e3 := icmul (-920735249/1000000000) (-8520415827/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (2082175793/1250000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (28502281381/10000000000) := iadd (2082175793/1250000000) (28502281381/10000000000) (iadd (12932379417/5000000000) (4627837151/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8261830761/2500000000) (44073903021/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-243269153/2500000000) (-679235403/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (6383549623/2500000000) (13138258393/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (7450041661/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (19512781141/10000000000) := isub (7450041661/10000000000) (19512781141/10000000000) (isub (33726558447/10000000000) (45046979633/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (83/128) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (44050863/2500000000) (48660181/2500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (524713991/250000000) (21608918037/10000000000) hT hi17 (by norm_num)
  have hY := iadd (5291190773/2500000000) (21803558761/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1892953763/2500000000) (-280143911/400000000) hT hr17 (by norm_num)
  have v2 := imul_py (-555477837/10000000000) (-528050979/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-7043764073/10000000000) (-3224059969/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1165161133/5000000000) (-450439453/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-61149910111/312500000) (-39097526741/200000000) hm hsq (by norm_num)
  have hwi := imul_nn (7860168457/2000000000) (4150379181/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (97978584011/10000000000) (105981887459/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (2951516199/5000000000) (6415147543/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (103881616409/10000000000) (56198517501/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1123941297/5000000000) (-984880937/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-37807215047/1250000000) (-146812354169/5000000000) hw hi17 (by norm_num)
  have hZI := isub (18211051609/625000000) (150243979251/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1566212643/2500000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (18470865693/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (12102419403/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (24507643367/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1566212643/2500000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (12102419403/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (41/64) (83/128) (57263/4096) (2731895/16777216) (1566212643/2500000000) (12102419403/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (83/128)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-45/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (19845843500175409341/2048000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3572673/1048576) (3577919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6983/2048) (2623/1048576) (by norm_num) hx2
  have hc2r : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636168837/10000000000) := cos_encl2 _ (6983/2048) (isub (-964945069/1000000000) (-9636168837/10000000000) (imul_py (-9642824849/10000000000) (-4821397339/5000000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-6625841/10000000000) (6625841/10000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-656157547/2500000000) := sin_encl2 _ (6983/2048) (iadd (-534576259/2000000000) (-656157547/2500000000) (imul_py (-1324379943/5000000000) (-2648751597/10000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-24121409/10000000000) (24121409/10000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9636168837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-656157547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-386843551/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6147593817/10000000000) := imul_px (-386843551/625000000) (-6147593817/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-342896001/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1674437277/10000000000) := imul_px (-342896001/2000000000) (-1674437277/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (238156449/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3852406183/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-342896001/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1674437277/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (31454917742974306907/2048000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (365963/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2863/1024) (501/131072) (by norm_num) hx3
  have hc3r : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9395383761/10000000000) := cos_encl2 _ (2863/1024) (isub (-4710678197/5000000000) (-9395383761/10000000000) (imul_py (-9408404443/10000000000) (-294010491/312500000) pt49.1 hd3.1 (by norm_num)) (imul_px (-12951951/10000000000) (12951951/10000000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3424461051/10000000000) := sin_encl2 _ (2863/1024) (iadd (209532019/625000000) (3424461051/10000000000) (imul_nn (33884743/100000000) (677699811/2000000000) pt49.2 hd3.1 (by norm_num)) (imul_nx (-8990499/2500000000) (8990499/2500000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9395383761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3424461051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2330385489/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-115204937/250000000) := imul_px (-2330385489/5000000000) (-115204937/250000000) hp3 hc3 (by norm_num)
  have hi3 : (1644322269/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (847045161/5000000000) := imul_nn (1644322269/10000000000) (847045161/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-425133897/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-755791297/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-8769717/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3930609/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (39691687000377445977/2048000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278395/524288) (283269/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1097/2048) (2437/524288) (by norm_num) hx4
  have hc4r : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4311561333/5000000000) := cos_encl2 _ (1097/2048) (isub (4287790639/5000000000) (4311561333/5000000000) (imul_nn (4299652761/5000000000) (4299699211/5000000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-5931061/2500000000) (5931061/2500000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2571962917/5000000000) := sin_encl2 _ (1097/2048) (iadd (5063927099/10000000000) (2571962917/5000000000) (imul_nn (5103898897/10000000000) (1275988509/2500000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-19985899/5000000000) (19985899/5000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4311561333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2571962917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3490318873/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3547888981/10000000000) := imul_nn (3490318873/10000000000) (3547888981/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2061052161/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (211641171/1000000000) := imul_nn (2061052161/10000000000) (211641171/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2640051079/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (698024421/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (79635777/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (427212951/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (92161243179660441921/4096000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (957021/262144) (959907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (117/32) (1443/262144) (by norm_num) hx5
  have hc5r : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1084673353/1250000000) := cos_encl2 _ (117/32) (isub (-4365855049/5000000000) (-1084673353/1250000000) (imul_py (-8704614401/10000000000) (-8704482521/10000000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-27095697/10000000000) (27095697/10000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218594011/2500000000) := sin_encl2 _ (117/32) (iadd (-994056321/2000000000) (-1218594011/2500000000) (imul_py (-4922366113/10000000000) (-307643221/625000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-11978873/2500000000) (11978873/2500000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1084673353/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218594011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-77850583/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-305597937/1000000000) := imul_px (-77850583/250000000) (-305597937/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2836113/16000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1716644991/10000000000) := imul_px (-2836113/16000000) (-1716644991/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-473972241/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-131940843/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1091619/50000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (104854941/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (102601522486352629823/4096000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6513221/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12709/2048) (6213/1048576) (by norm_num) hx6
  have hc6r : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987243047/5000000000) := cos_encl2 _ (12709/2048) (isub (4982561099/5000000000) (4987243047/5000000000) (imul_nn (62310729/62500000) (2492472913/2500000000) pt52.1 hd6.1 (by norm_num)) (imul_nx (-2297221/5000000000) (2297221/5000000000) pt52.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35816143/500000000) := sin_encl2 _ (12709/2048) (iadd (-834483249/10000000000) (-35816143/500000000) (imul_py (-775409861/10000000000) (-96924531/1250000000) pt52.2 hd6.1 (by norm_num)) (imul_px (-14768347/2500000000) (14768347/2500000000) pt52.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987243047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-35816143/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1559085573/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (197818803/625000000) := imul_nn (1559085573/5000000000) (197818803/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-264797967/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-22414349/1000000000) := imul_px (-264797967/10000000000) (-22414349/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (528839781/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1450609581/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-46474167/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (97638137/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (111428652865300904677/4096000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1086071/524288) (1093001/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (3465/524288) (by norm_num) hx7
  have hc7r : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200142443/2500000000) := cos_encl2 _ (133/64) (isub (-1229051641/2500000000) (-1200142443/2500000000) (imul_py (-4858441221/10000000000) (-971667023/2000000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-57765343/10000000000) (57765343/10000000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772563991/10000000000) := sin_encl2 _ (133/64) (iadd (8708154587/10000000000) (8772563991/10000000000) (imul_nn (4370131923/5000000000) (2185113683/2500000000) pt53.2 hd7.1 (by norm_num)) (imul_nx (-32109259/10000000000) (32109259/10000000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1200142443/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772563991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-706658161/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-679624969/5000000000) := imul_px (-706658161/5000000000) (-679624969/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1232828513/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2521946079/10000000000) := imul_nn (1232828513/5000000000) (2521946079/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1230882583/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (192746153/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2419182859/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2717222353/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (119075061001158907963/4096000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4144297/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (505/128) (7337/1048576) (by norm_num) hx8
  have hc8r : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722447333/2500000000) := cos_encl2 _ (505/128) (isub (-1398141917/2000000000) (-1722447333/2500000000) (imul_py (-867541801/1250000000) (-6940164509/10000000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-50375177/10000000000) (50375177/10000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7150689123/10000000000) := sin_encl2 _ (505/128) (iadd (-7247989911/10000000000) (-7150689123/10000000000) (imul_py (-3599713819/5000000000) (-1799812849/2500000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-48562273/10000000000) (48562273/10000000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722447333/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7150689123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-230616017/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-55905989/312500000) := imul_px (-230616017/1250000000) (-55905989/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-956413677/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1856736469/10000000000) := imul_px (-956413677/5000000000) (-1856736469/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-614045553/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-30877803/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (101271101/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (215121471/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (31454917742987591923/1024000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5856243/1048576) (5871629/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11453/2048) (7693/1048576) (by norm_num) hx9
  have hc9r : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876739219/5000000000) := cos_encl2 _ (11453/2048) (isub (1914942153/2500000000) (3876739219/5000000000) (imul_nn (7706519819/10000000000) (7706727231/10000000000) pt55.1 hd9.1 (by norm_num)) (imul_nx (-46751207/10000000000) (46751207/10000000000) pt55.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6315598819/10000000000) := sin_encl2 _ (11453/2048) (iadd (-1607213231/2500000000) (-6315598819/10000000000) (imul_py (-6372311621/10000000000) (-3186070061/5000000000) pt55.2 hd9.1 (by norm_num)) (imul_px (-56541303/10000000000) (56541303/10000000000) pt55.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3876739219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6315598819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (184267499/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (118594701/625000000) := imul_nn (184267499/1000000000) (118594701/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-786669257/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-15193143/100000000) := imul_px (-786669257/5000000000) (-15193143/100000000) hp9 hs9 (by norm_num)
  have hS9 : (1228629437/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (206311599/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1066983009/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-5147097/78125000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (13185293018006445793/409600000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (406081/524288) (414143/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (801/1024) (4031/524288) (by norm_num) hx10
  have hc10r : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7147652179/10000000000) := cos_encl2 _ (801/1024) (isub (439940987/625000000) (7147652179/10000000000) (imul_nn (1418649831/2000000000) (55417647/78125000) pt56.1 hd10.1 (by norm_num)) (imul_px (-54193363/10000000000) (54193363/10000000000) pt56.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3551571949/5000000000) := sin_encl2 _ (801/1024) (iadd (6993859129/10000000000) (3551571949/5000000000) (imul_nn (3524198673/5000000000) (7048605681/10000000000) pt56.2 hd10.1 (by norm_num)) (imul_px (-54538217/10000000000) (54538217/10000000000) pt56.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7147652179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3551571949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1581527129/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (817539311/5000000000) := imul_nn (1581527129/10000000000) (817539311/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (785686197/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (812448511/5000000000) := imul_nn (785686197/5000000000) (812448511/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1405078283/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1642785707/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (100877877/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (483034303/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (68655338503099731571/2048000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2226425/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1083/512) (8441/1048576) (by norm_num) hx11
  have hc11r : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555172989/5000000000) := cos_encl2 _ (1083/512) (isub (-1312058893/2500000000) (-2555172989/5000000000) (imul_py (-1294843671/2500000000) (-2589603433/5000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-8607611/1250000000) (8607611/1250000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595878603/10000000000) := sin_encl2 _ (1083/512) (iadd (2128053467/2500000000) (8595878603/10000000000) (imul_nn (8553907653/10000000000) (4277092409/5000000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-8338757/2000000000) (8338757/2000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2555172989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595878603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-141182703/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-67460869/625000000) := imul_px (-141182703/1250000000) (-67460869/625000000) hp11 hc11 (by norm_num)
  have hi11 : (112368389/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (924950383/5000000000) := imul_nn (112368389/625000000) (924950383/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (840347471/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (220619751/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2302283609/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (703992343/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (142293209486756588569/4096000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3485071/1048576) (3502705/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (853/256) (8817/1048576) (by norm_num) hx12
  have hc12r : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9802949447/10000000000) := cos_encl2 _ (853/256) (isub (-4917564791/5000000000) (-9802949447/10000000000) (imul_py (-9819213079/10000000000) (-196377319/200000000) pt58.1 hd12.1 (by norm_num)) (imul_nx (-15916503/10000000000) (15916503/10000000000) pt58.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72410543/400000000) := sin_encl2 _ (853/256) (iadd (-987730557/5000000000) (-72410543/400000000) (imul_py (-473223951/2500000000) (-378565777/2000000000) pt58.2 hd12.1 (by norm_num)) (imul_nx (-8256531/1000000000) (8256531/1000000000) pt58.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9802949447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72410543/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2001842543/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-489231989/2500000000) := imul_px (-2001842543/10000000000) (-489231989/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-402085409/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-361376483/10000000000) := imul_px (-402085409/10000000000) (-361376483/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-321147601/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (124634777/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (9500991/50000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2454592889/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (146876695056266280537/4096000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658443/1048576) (4676341/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2279/512) (8949/1048576) (by norm_num) hx13
  have hc13r : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2500022417/10000000000) := cos_encl2 _ (2279/512) (isub (-2665014723/10000000000) (-2500022417/10000000000) (imul_py (-2582565597/10000000000) (-2582471543/10000000000) pt59.1 hd13.1 (by norm_num)) (imul_nx (-41224563/5000000000) (41224563/5000000000) pt59.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409592781/2500000000) := sin_encl2 _ (2279/512) (iadd (-4841402207/5000000000) (-2409592781/2500000000) (imul_py (-2415190921/2500000000) (-4830205927/5000000000) pt59.2 hd13.1 (by norm_num)) (imul_nx (-2204073/1000000000) (2204073/1000000000) pt59.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2500022417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2409592781/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-515323531/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-473828243/10000000000) := imul_px (-515323531/10000000000) (-473828243/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1872326227/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-913378301/5000000000) := imul_px (-1872326227/10000000000) (-913378301/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-209117783/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-224558689/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (27871973/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (627836287/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (1889004248321310077/51200000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5744643/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5619/1024) (9213/1048576) (by norm_num) hx14
  have hc14r : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7059334177/10000000000) := cos_encl2 _ (5619/1024) (isub (693351281/1000000000) (7059334177/10000000000) (imul_nn (437268029/625000000) (6996558523/10000000000) pt60.1 hd14.1 (by norm_num)) (imul_nx (-31387827/5000000000) (31387827/5000000000) pt60.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083051173/10000000000) := sin_encl2 _ (5619/1024) (iadd (-72062733/100000000) (-7083051173/10000000000) (imul_py (-7144800127/10000000000) (-3572262173/5000000000) pt60.2 hd14.1 (by norm_num)) (imul_px (-61473173/10000000000) (61473173/10000000000) pt60.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7059334177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083051173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (62622531/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (162718093/1250000000) := imul_nn (62622531/500000000) (162718093/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-166105049/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1279462817/10000000000) := imul_px (-166105049/1250000000) (-1279462817/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (12999359/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (215437211/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1300968419/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-65162653/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (155071078665662081273/4096000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167765/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (173/1024) (9387/1048576) (by norm_num) hx15
  have hc15r : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9872678911/10000000000) := cos_encl2 _ (173/1024) (isub (4921089577/5000000000) (9872678911/10000000000) (imul_nn (2464307883/2500000000) (9857626533/10000000000) pt61.1 hd15.1 (by norm_num)) (imul_px (-7526189/5000000000) (7526189/5000000000) pt61.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (884837287/5000000000) := sin_encl2 _ (173/1024) (iadd (63724539/400000000) (884837287/5000000000) (imul_nn (105085021/625000000) (1681427713/10000000000) pt61.2 hd15.1 (by norm_num)) (imul_px (-88246861/10000000000) (88246861/10000000000) pt61.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9872678911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (884837287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1700079191/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1741814839/10000000000) := imul_nn (1700079191/10000000000) (1741814839/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (137592449/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (3902747/125000000) := imul_nn (137592449/5000000000) (3902747/125000000) hp15 hs15 (by norm_num)
  have hS15 : (2116058679/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1409500447/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1025783521/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-33940677/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1420041/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (79383374000781404723/2048000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (278395/262144) (283269/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1097/1024) (2437/262144) (by norm_num) hx16
  have hc16r : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (487153633/1000000000) := cos_encl2 _ (1097/1024) (isub (1177029493/2500000000) (487153633/1000000000) (imul_nn (239486183/500000000) (2394965321/5000000000) pt62.1 hd16.1 (by norm_num)) (imul_px (-10200711/1250000000) (10200711/1250000000) pt62.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8822716049/10000000000) := sin_encl2 _ (1097/1024) (iadd (8733278339/10000000000) (8822716049/10000000000) (imul_nn (8777807533/10000000000) (1755637371/2000000000) pt62.2 hd16.1 (by norm_num)) (imul_px (-22264597/5000000000) (22264597/5000000000) pt62.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (487153633/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8822716049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (155984111/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (824663797/10000000000) := imul_nn (155984111/2000000000) (824663797/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (289341233/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1493527713/10000000000) := imul_nn (289341233/2000000000) (1493527713/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1447989617/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3643664691/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (105230661/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1154120943/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2672085/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2731895/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (40559573930159317397/1024000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (500527/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1965/1024) (2513/262144) (by norm_num) hx17
  have hc17r : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3321315429/10000000000) := cos_encl2 _ (1965/1024) (isub (-3501696387/10000000000) (-3321315429/10000000000) (imul_py (-106612009/312500000) (-426428441/1250000000) pt63.1 hd17.1 (by norm_num)) (imul_px (-90112099/10000000000) (90112099/10000000000) pt63.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358190677/2500000000) := sin_encl2 _ (1965/1024) (iadd (1170865201/1250000000) (2358190677/2500000000) (imul_nn (2349906549/2500000000) (235001453/250000000) pt63.2 hd17.1 (by norm_num)) (imul_nx (-8176147/2500000000) (8176147/2500000000) pt63.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3321315429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2358190677/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-285096969/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-105796303/2000000000) := imul_px (-285096969/5000000000) (-105796303/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (745928607/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1535971003/10000000000) := imul_nn (745928607/5000000000) (1535971003/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (145361581/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (389335397/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (956389929/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1345045973/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2574861/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1316835/8388608) := rpow_mid 18 (by norm_num) rp65 rp66 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (20688919746544276489/512000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840097/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5567/2048) (10207/1048576) (by norm_num) hx18
  have hc18r : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9076836723/10000000000) := cos_encl2 _ (5567/2048) (isub (-1144655551/1250000000) (-9076836723/10000000000) (imul_py (-455862827/500000000) (-9116824591/10000000000) pt64.1 hd18.1 (by norm_num)) (imul_px (-9996967/2500000000) (9996967/2500000000) pt64.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4196745029/10000000000) := sin_encl2 _ (5567/2048) (iadd (4019052849/10000000000) (4196745029/10000000000) (imul_nn (2053900813/5000000000) (1026999063/2500000000) pt64.2 hd18.1 (by norm_num)) (imul_nx (-88748777/10000000000) (88748777/10000000000) pt64.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9076836723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4196745029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-359373687/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1393055491/10000000000) := imul_px (-359373687/2500000000) (-1393055491/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (616818811/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (658800691/10000000000) := imul_nn (616818811/10000000000) (658800691/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (222072637/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (344325537/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2529598669/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3348892637/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-12374199/200000000) (-62457929/2000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (8841089391/2500000000) (23420173239/5000000000) hT hI18 (by norm_num)
  have e3 := icmul (-3234363183/1250000000) (-12537499419/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (177414843/200000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (4290611599/2000000000) := iadd (177414843/200000000) (4290611599/2000000000) (iadd (17372823807/5000000000) (46528056833/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12418501379/10000000000) (24080090351/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-300877073/2500000000) (-27791001/312500000) hM hI18 (by norm_num)
  have f3 := icmul (5551369299/5000000000) (5929206219/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (1449400973/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (2836172009/2000000000) := isub (1449400973/10000000000) (2836172009/2000000000) (isub (13307813411/10000000000) (25283598643/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (83/128) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (489746071/10000000000) (129149919/2500000000) hM hr18 (by norm_num)
  have u2 := imul_nn (8623265521/10000000000) (4607262157/5000000000) hT hi18 (by norm_num)
  have hY := iadd (1139126449/1250000000) (973112399/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10052987563/5000000000) (-19475228657/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-236756499/10000000000) (-216850363/10000000000) hM hi18 (by norm_num)
  have hYI := isub (-19889124763/10000000000) (-9619236079/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1165161133/5000000000) (-450439453/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-244830081761/1250000000) (-39134379971/200000000) hm hsq (by norm_num)
  have hwi := imul_nn (39319381713/10000000000) (41523361207/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (272581814527/10000000000) (70388391337/2500000000) hw hr18 (by norm_num)
  have g2 := imul_nn (2425293427/10000000000) (1367780953/5000000000) hwi hi18 (by norm_num)
  have hZ := iadd (137503553977/5000000000) (142144563627/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2984480683/5000000000) (-5477408059/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-64517690817/5000000000) (-60347054307/5000000000) hw hi18 (by norm_num)
  have hZI := isub (7170321703/625000000) (4942318943/400000000) g3 g4 (by norm_num)
  have hPR2 : (527836121/1000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (9106352783/5000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1449971499/1250000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (24697450083/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (527836121/1000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1449971499/1250000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (41/64) (83/128) (28645/2048) (1316835/8388608) (527836121/1000000000) (1449971499/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (83/128) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-45/128) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5351689/8388608) := rpow_mid 2 (by norm_num) rp68 rp69 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (4959121503309465663/512000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1788795/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3489/1024) (2427/524288) (by norm_num) hx2
  have hc2r : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409251741/2500000000) := cos_encl2 _ (3489/1024) (isub (-1207676907/1250000000) (-2409251741/2500000000) (imul_py (-2412315701/2500000000) (-1206144927/1250000000) pt67.1 hd2.1 (by norm_num)) (imul_nx (-3038113/2500000000) (3038113/2500000000) pt67.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645128523/2500000000) := sin_encl2 _ (3489/1024) (iadd (-533975541/2000000000) (-645128523/2500000000) (imul_py (-2625209963/10000000000) (-1312590917/5000000000) pt67.2 hd2.1 (by norm_num)) (imul_nx (-22333871/5000000000) (22333871/5000000000) pt67.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2409251741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-645128523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3081851587/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-61149253/100000000) := imul_px (-3081851587/5000000000) (-61149253/100000000) hp2 hc2 (by norm_num)
  have hi2 : (-851652333/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1637401629/10000000000) := imul_px (-851652333/5000000000) (-1637401629/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1918148413/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (38850747/100000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-851652333/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1637401629/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2057201/4194304) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (7860021619269325001/512000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183483/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5719/2048) (475/65536) (by norm_num) hx3
  have hc3r : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728387/10000000000) := cos_encl2 _ (5719/2048) (isub (-2355390061/2500000000) (-9371728387/10000000000) (imul_py (-375870709/400000000) (-4698260453/5000000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-24792519/10000000000) (24792519/10000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488743897/10000000000) := sin_encl2 _ (5719/2048) (iadd (838109979/2500000000) (3488743897/10000000000) (imul_nn (1710273491/5000000000) (3420636831/10000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-34053533/5000000000) (34053533/5000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488743897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-462103919/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1139327919/2500000000) := imul_px (-462103919/1000000000) (-1139327919/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (815117177/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (427785363/2500000000) := imul_nn (815117177/5000000000) (427785363/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-196185591/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-42014811/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-9133789/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (73739823/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1707111/4194304) := rpow_mid 4 (by norm_num) rp74 rp75 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (9918243006625585011/512000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (566745/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (17/32) (9689/1048576) (by norm_num) hx4
  have hc4r : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8668556461/10000000000) := cos_encl2 _ (17/32) (isub (4287282537/5000000000) (8668556461/10000000000) (imul_nn (1724275347/2000000000) (10777181/12500000) pt73.1 hd4.1 (by norm_num)) (imul_px (-46811661/10000000000) (46811661/10000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145780769/10000000000) := sin_encl2 _ (17/32) (iadd (2493116027/5000000000) (5145780769/10000000000) (imul_nn (2532949137/5000000000) (5066114549/10000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-3983311/500000000) (3983311/500000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8668556461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145780769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1726156247/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1764081489/5000000000) := imul_nn (1726156247/5000000000) (1764081489/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1003784511/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1047184343/5000000000) := imul_nn (1003784511/5000000000) (1047184343/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (266757013/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1427963001/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (193449871/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2168108509/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5908561/16777216) := rpow_mid 5 (by norm_num) rp77 rp78 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (23029447089006186603/1024000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3839489/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7477/2048) (11265/1048576) (by norm_num) hx5
  have hc5r : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8678044727/10000000000) := cos_encl2 _ (7477/2048) (isub (-8783305843/10000000000) (-8678044727/10000000000) (imul_py (-4365463603/5000000000) (-2182605841/2500000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-52378637/10000000000) (52378637/10000000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956292619/2000000000) := sin_encl2 _ (7477/2048) (iadd (-248466981/500000000) (-956292619/2000000000) (imul_py (-1218885509/2500000000) (-4875260679/10000000000) pt76.2 hd5.1 (by norm_num)) (imul_nx (-5862349/625000000) (5862349/625000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8678044727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-956292619/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3093284271/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-754505851/2500000000) := imul_px (-3093284271/10000000000) (-754505851/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1750090497/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1662882363/10000000000) := imul_px (-1750090497/10000000000) (-1662882363/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-425714141/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-81048701/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (184408213/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (252613073/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2624869/8388608) := rpow_mid 6 (by norm_num) rp80 rp81 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (25638286245170874389/1024000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3256659/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12697/2048) (6227/524288) (by norm_num) hx6
  have hc6r : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975080371/10000000000) := cos_encl2 _ (12697/2048) (isub (1990914199/2000000000) (9975080371/10000000000) (imul_nn (9964474249/10000000000) (9965177117/10000000000) pt79.1 hd6.1 (by norm_num)) (imul_nx (-4951627/5000000000) (4951627/5000000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178849433/2500000000) := sin_encl2 _ (12697/2048) (iadd (-238042639/2500000000) (-178849433/2500000000) (imul_py (-16676271/200000000) (-416877369/5000000000) pt79.2 hd6.1 (by norm_num)) (imul_px (-59178503/5000000000) (59178503/5000000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9975080371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178849433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3071571289/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3121290117/10000000000) := imul_nn (3071571289/10000000000) (3121290117/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-297942517/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-220742323/10000000000) := imul_px (-297942517/10000000000) (-220742323/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (661464287/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (591838543/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3547947/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (284483823/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1187591/4194304) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (27844028322819109111/1024000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1079103/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2121/1024) (6849/524288) (by norm_num) hx7
  have hc7r : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2341779001/5000000000) := cos_encl2 _ (2121/1024) (isub (-1228297621/2500000000) (-2341779001/5000000000) (imul_py (-4798578967/10000000000) (-4798169519/10000000000) pt82.1 hd7.1 (by norm_num)) (imul_px (-114611517/10000000000) (114611517/10000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4418074079/5000000000) := sin_encl2 _ (2121/1024) (iadd (8710027737/10000000000) (4418074079/5000000000) (imul_nn (4386356821/5000000000) (8773462253/10000000000) pt82.2 hd7.1 (by norm_num)) (imul_nx (-12537181/2000000000) (12537181/2000000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2341779001/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4418074079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-695569611/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-261222203/2000000000) := imul_px (-695569611/5000000000) (-261222203/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (485795763/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2501900203/10000000000) := imul_nn (485795763/2000000000) (2501900203/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (627358963/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16530817/100000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2315444511/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1393192013/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2178175/8388608) := rpow_mid 8 (by norm_num) rp86 rp87 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (29754729019883394409/1024000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2072167/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4033/1024) (7271/524288) (by norm_num) hx8
  have hc8r : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722382701/2500000000) := cos_encl2 _ (4033/1024) (isub (-3544285231/5000000000) (-1722382701/2500000000) (imul_py (-3494693351/5000000000) (-1747178641/2500000000) pt85.1 hd8.1 (by norm_num)) (imul_nx (-1239797/125000000) (1239797/125000000) pt85.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-881774651/1250000000) := sin_encl2 _ (4033/1024) (iadd (-1812186809/2500000000) (-881774651/1250000000) (imul_py (-7151816101/10000000000) (-7151128343/10000000000) pt85.2 hd8.1 (by norm_num)) (imul_nx (-19386227/2000000000) (19386227/2000000000) pt85.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722382701/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-881774651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1840608951/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1760097027/10000000000) := imul_px (-1840608951/10000000000) (-1760097027/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1882200243/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-450541259/2500000000) := imul_px (-1882200243/10000000000) (-450541259/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-23435641/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-107015327/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (108311067/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (98421899/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2018011/8388608) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (7860021619272644689/256000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (183483/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (5719/1024) (475/32768) (by norm_num) hx9
  have hc9r : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7753036551/10000000000) := cos_encl2 _ (5719/1024) (isub (7565856137/10000000000) (7753036551/10000000000) (imul_nn (7659043953/10000000000) (1531969747/2000000000) pt88.1 hd9.1 (by norm_num)) (imul_nx (-11648477/1250000000) (11648477/1250000000) pt88.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316874519/10000000000) := sin_encl2 _ (5719/1024) (iadd (-6539621971/10000000000) (-6316874519/10000000000) (imul_py (-1285717191/2000000000) (-1285582107/2000000000) pt88.2 hd9.1 (by norm_num)) (imul_px (-6939751/625000000) (6939751/625000000) pt88.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7753036551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316874519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (111819153/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1865114337/10000000000) := imul_nn (111819153/625000000) (1865114337/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1573208461/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-149375837/1000000000) := imul_px (-1573208461/10000000000) (-149375837/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (1203215423/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (175809901/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1139964193/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-25476969/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3769491/16777216) := rpow_mid 10 (by norm_num) rp92 rp93 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (3294769009563841099/102400000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (199111/262144) (207161/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1587/2048) (4025/262144) (by norm_num) hx10
  have hc10r : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1813079603/2500000000) := cos_encl2 _ (1587/2048) (isub (1759156657/2500000000) (1813079603/2500000000) (imul_nn (7144051417/10000000000) (7144893623/10000000000) pt91.1 hd10.1 (by norm_num)) (imul_px (-107424789/10000000000) (107424789/10000000000) pt91.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7106166859/10000000000) := sin_encl2 _ (1587/2048) (iadd (6885934519/10000000000) (7106166859/10000000000) (imul_nn (3497819167/5000000000) (1749115761/2500000000) pt91.2 hd10.1 (by norm_num)) (imul_px (-21940763/2000000000) (21940763/2000000000) pt91.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1813079603/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7106166859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1552795359/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1629444897/10000000000) := imul_nn (1552795359/10000000000) (1629444897/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1519541639/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1596607687/10000000000) := imul_nn (1519541639/10000000000) (1596607687/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1378005391/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3387543907/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (189788723/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1087068307/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3543579/16777216) := rpow_mid 11 (by norm_num) rp95 rp96 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (17155741729229241553/512000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (274121/131072) (278327/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1079/512) (2103/131072) (by norm_num) hx11
  have hc11r : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973836043/10000000000) := cos_encl2 _ (1079/512) (isub (-5250281383/10000000000) (-4973836043/10000000000) (imul_py (-2556193867/5000000000) (-1277932423/2500000000) pt94.1 hd11.1 (by norm_num)) (imul_px (-137893649/10000000000) (137893649/10000000000) pt94.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676413521/10000000000) := sin_encl2 _ (1079/512) (iadd (851125469/1000000000) (8676413521/10000000000) (imul_nn (268540031/312500000) (8594387219/10000000000) pt94.2 hd11.1 (by norm_num)) (imul_nx (-41013151/5000000000) (41013151/5000000000) pt94.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4973836043/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676413521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-8663529/78125000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1031043933/10000000000) := imul_px (-8663529/78125000) (-1031043933/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (882163931/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1832577989/10000000000) := imul_nn (882163931/5000000000) (1832577989/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (164707907/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1178249987/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (535976327/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (364955787/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3349181/16777216) := rpow_mid 12 (by norm_num) rp98 rp99 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (35556529251803084467/1024000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3502473/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6807/2048) (17289/1048576) (by norm_num) hx12
  have hc12r : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392135403/400000000) := cos_encl2 _ (6807/2048) (isub (-9864452381/10000000000) (-392135403/400000000) (imul_py (-1229323391/1250000000) (-1229156291/1250000000) pt97.1 hd12.1 (by norm_num)) (imul_nx (-29865253/10000000000) (29865253/10000000000) pt97.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824462381/5000000000) := sin_encl2 _ (6807/2048) (iadd (-9867389/50000000) (-824462381/5000000000) (imul_py (-1811324387/10000000000) (-72443127/400000000) pt97.2 hd12.1 (by norm_num)) (imul_nx (-162153413/10000000000) (162153413/10000000000) pt97.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-392135403/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824462381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1969208509/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-479847229/2500000000) := imul_px (-1969208509/10000000000) (-479847229/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-98489737/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-322840313/10000000000) := imul_px (-98489737/2500000000) (-322840313/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-322129439/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (218555529/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (43748659/250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2596805983/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (397473/2097152) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (36701860355903711091/1024000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2338331/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9099/2048) (8987/524288) (by norm_num) hx13
  have hc13r : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2497051117/10000000000) := cos_encl2 _ (9099/2048) (isub (-35348661/125000000) (-2497051117/10000000000) (imul_py (-2662667589/10000000000) (-332784551/1250000000) pt100.1 hd13.1 (by norm_num)) (imul_nx (-165225291/10000000000) (165225291/10000000000) pt100.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4795968001/5000000000) := sin_encl2 _ (9099/2048) (iadd (-9684635489/10000000000) (-4795968001/5000000000) (imul_py (-75304639/78125000) (-9637577699/10000000000) pt100.2 hd13.1 (by norm_num)) (imul_nx (-45641697/10000000000) (45641697/10000000000) pt100.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2497051117/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4795968001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-535970243/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-57984473/1250000000) := imul_px (-535970243/10000000000) (-57984473/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-367105591/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1781888567/10000000000) := imul_px (-367105591/2000000000) (-1781888567/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-429049841/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-13382363/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-17116319/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (101864677/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3030595/16777216) := rpow_mid 14 (by norm_num) rp104 rp105 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (472028391618141311/12800000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726211/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2805/512) (18429/1048576) (by norm_num) hx14
  have hc14r : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7060140649/10000000000) := cos_encl2 _ (2805/512) (isub (6805774517/10000000000) (7060140649/10000000000) (imul_nn (6932422161/10000000000) (1386698601/2000000000) pt103.1 hd14.1 (by norm_num)) (imul_nx (-31661911/2500000000) (31661911/2500000000) pt103.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083045663/10000000000) := sin_encl2 _ (2805/512) (iadd (-7327874537/10000000000) (-7083045663/10000000000) (imul_py (-7206016567/10000000000) (-7204903633/10000000000) pt103.2 hd14.1 (by norm_num)) (imul_px (-12185797/1000000000) (12185797/1000000000) pt103.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7060140649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083045663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (150536119/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (318831607/2500000000) := imul_nn (150536119/1250000000) (318831607/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1323689219/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-313338093/2500000000) := imul_px (-1323689219/10000000000) (-313338093/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (34618927/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (624280851/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-704635407/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-109608739/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2898001/16777216) := rpow_mid 15 (by norm_num) rp107 rp108 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (38749490327558086739/1024000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (149089/1048576) (186783/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (41/256) (18847/1048576) (by norm_num) hx15
  have hc15r : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (12375859/12500000) := cos_encl2 _ (41/256) (isub (9841765723/10000000000) (12375859/12500000) (imul_nn (1233803643/1250000000) (9872023779/10000000000) pt106.1 hd15.1 (by norm_num)) (imul_px (-28663421/10000000000) (28663421/10000000000) pt106.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1772163357/10000000000) := sin_encl2 _ (41/256) (iadd (56681129/400000000) (1772163357/10000000000) (imul_nn (99654187/625000000) (159472459/1000000000) pt106.2 hd15.1 (by norm_num)) (imul_px (-177438767/10000000000) (177438767/10000000000) pt106.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (12375859/12500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1772163357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1664419609/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1710188473/10000000000) := imul_nn (1664419609/10000000000) (1710188473/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (239644961/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (306113433/10000000000) := imul_nn (239644961/10000000000) (306113433/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2010608879/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (118350007/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1169625853/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-132321523/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2779225/16777216) := rpow_mid 16 (by norm_num) rp110 rp111 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (19836486013257795089/512000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1133489/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (17/16) (19377/1048576) (by norm_num) hx16
  have hc16r : (4704634741/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (628540953/1250000000) := cos_encl2 _ (17/16) (isub (4704634741/10000000000) (628540953/1250000000) (imul_nn (4866065687/10000000000) (2433448339/5000000000) pt109.1 hd16.1 (by norm_num)) (imul_px (-80715473/5000000000) (80715473/5000000000) pt109.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644320707/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4412843213/5000000000) := sin_encl2 _ (17/16) (iadd (8644320707/10000000000) (4412843213/5000000000) (imul_nn (8734257781/10000000000) (1091968669/1250000000) pt109.2 hd16.1 (by norm_num)) (imul_px (-44968537/5000000000) (44968537/5000000000) pt109.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4704634741/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (628540953/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644320707/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4412843213/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (152528761/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (832966199/10000000000) := imul_nn (152528761/2000000000) (832966199/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1401285753/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (365504151/2500000000) := imul_nn (1401285753/10000000000) (365504151/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (693313171/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1895858187/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (2316599/100000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1329695081/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1336045/8388608) := rpow_mid 17 (by norm_num) rp113 rp114 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (10135112435021736071/256000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (495663/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3911/2048) (4945/262144) (by norm_num) hx17
  have hc17r : (-3502140227/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3145730633/10000000000) := cos_encl2 _ (3911/2048) (isub (-3502140227/10000000000) (-3145730633/10000000000) (imul_py (-3324231153/10000000000) (-3323639707/10000000000) pt112.1 hd17.1 (by norm_num)) (imul_px (-88954537/5000000000) (88954537/5000000000) pt112.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1873383669/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186751351/1250000000) := sin_encl2 _ (3911/2048) (iadd (1873383669/2000000000) (1186751351/1250000000) (imul_nn (9429625571/10000000000) (4715651791/5000000000) pt112.2 hd17.1 (by norm_num)) (imul_nx (-31353613/5000000000) (31353613/5000000000) pt112.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3502140227/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3145730633/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1873383669/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1186751351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-278891143/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-490048347/10000000000) := imul_px (-278891143/5000000000) (-490048347/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (291839537/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1512101373/10000000000) := imul_nn (291839537/2000000000) (1512101373/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1107735199/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3301668027/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (338171517/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1420898227/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2517369/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1287433/8388608) := rpow_mid 18 (by norm_num) rp116 rp117 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (5169791185465345027/128000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2860611/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1387/512) (20035/1048576) (by norm_num) hx18
  have hc18r : (-4579428551/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4498496287/5000000000) := cos_encl2 _ (1387/512) (isub (-4579428551/5000000000) (-4498496287/5000000000) (imul_py (-9078753439/10000000000) (-9077096237/10000000000) pt115.1 hd18.1 (by norm_num)) (imul_px (-80103663/10000000000) (80103663/10000000000) pt115.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (803634079/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365868693/10000000000) := sin_encl2 _ (1387/512) (iadd (803634079/2000000000) (4365868693/10000000000) (imul_nn (4191636911/10000000000) (4192402177/10000000000) pt115.2 hd18.1 (by norm_num)) (imul_nx (-43366629/2500000000) (43366629/2500000000) pt115.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4579428551/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4498496287/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (803634079/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365868693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1405646191/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-134997071/1000000000) := imul_px (-1405646191/10000000000) (-134997071/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (602913951/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (41877951/625000000) := imul_nn (602913951/10000000000) (41877951/625000000) hp18 hs18 (by norm_num)
  have hS18 : (809824207/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1951697317/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (143360721/625000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (351184367/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2429615/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2486157/16777216) := rpow_mid 19 (by norm_num) rp119 rp120 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (42131977352879125191/1024000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (903189/262144) (913387/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (887/256) (5099/262144) (by norm_num) hx19
  have hc19r : (-2385965977/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9418496677/10000000000) := cos_encl2 _ (887/256) (isub (-2385965977/2500000000) (-9418496677/10000000000) (imul_py (-2370519293/2500000000) (-9480283413/10000000000) pt118.1 hd19.1 (by norm_num)) (imul_nx (-3861671/625000000) (3861671/625000000) pt118.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3360946711/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-59829427/200000000) := sin_encl2 _ (887/256) (iadd (-3360946711/10000000000) (-59829427/200000000) (imul_py (-3176509487/10000000000) (-1587954287/5000000000) pt118.2 hd19.1 (by norm_num)) (imul_nx (-23054653/1250000000) (23054653/1250000000) pt118.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2385965977/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9418496677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3360946711/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-59829427/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-353567959/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1363952207/10000000000) := imul_px (-353567959/2500000000) (-1363952207/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-498046947/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-433213929/10000000000) := imul_px (-498046947/10000000000) (-433213929/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-604447629/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (58774511/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1795724589/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3078629741/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (293649/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1202413/8388608) := rpow_mid 20 (by norm_num) rp122 rp123 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (42865933102270578141/1024000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4364327/1048576) (4406233/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8565/2048) (20953/1048576) (by norm_num) hx20
  have hc20r : (-5229959927/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2442092351/5000000000) := cos_encl2 _ (8565/2048) (isub (-5229959927/10000000000) (-2442092351/5000000000) (imul_py (-252878859/500000000) (-5056567449/10000000000) pt121.1 hd20.1 (by norm_num)) (imul_nx (-172382747/10000000000) (172382747/10000000000) pt121.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8727817869/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1065496391/1250000000) := sin_encl2 _ (8565/2048) (iadd (-8727817869/10000000000) (-1065496391/1250000000) (imul_py (-2156688913/2500000000) (-1725006669/2000000000) pt121.2 hd20.1 (by norm_num)) (imul_nx (-101062217/10000000000) (101062217/10000000000) pt121.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5229959927/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2442092351/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8727817869/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1065496391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-374828089/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-170974249/2500000000) := imul_px (-374828089/5000000000) (-170974249/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-156379367/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-596774959/5000000000) := imul_px (-156379367/1250000000) (-596774959/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1354103807/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-48075943/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (544689653/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1885079823/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1137583/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2329935/16777216) := rpow_mid 21 (by norm_num) rp125 rp126 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (43564071561370980629/1024000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2539371/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9961/2048) (10645/524288) (by norm_num) hx21
  have hc21r : (326751063/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (854372839/5000000000) := cos_encl2 _ (9961/2048) (isub (326751063/2500000000) (854372839/5000000000) (imul_nn (753859773/5000000000) (94251899/625000000) pt124.1 hd21.1 (by norm_num)) (imul_nx (-100357647/5000000000) (100357647/5000000000) pt124.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-396650277/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1970596403/2000000000) := sin_encl2 _ (9961/2048) (iadd (-396650277/400000000) (-1970596403/2000000000) (imul_py (-617852393/625000000) (-2470900163/2500000000) pt124.2 hd21.1 (by norm_num)) (imul_px (-30618637/10000000000) (30618637/10000000000) pt124.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (326751063/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (854372839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-396650277/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1970596403/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (177243449/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (14831373/625000000) := imul_nn (177243449/10000000000) (14831373/625000000) hp21 hc21 (by norm_num)
  have hi21 : (-688559833/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-267233487/2000000000) := imul_px (-688559833/5000000000) (-267233487/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-588430179/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (70575041/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-832430013/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (137228097/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2206757/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2260701/16777216) := rpow_mid 22 (by norm_num) rp128 rp129 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (44229726465090650257/1024000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760437/1048576) (5803595/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11293/2048) (21579/1048576) (by norm_num) hx22
  have hc22r : (3520625987/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329005483/10000000000) := cos_encl2 _ (11293/2048) (isub (3520625987/5000000000) (7329005483/10000000000) (imul_nn (1436873581/2000000000) (449118097/625000000) pt127.1 hd22.1 (by norm_num)) (imul_nx (-143115931/10000000000) (143115931/10000000000) pt127.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3551115693/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6804997067/10000000000) := sin_encl2 _ (11293/2048) (iadd (-3551115693/5000000000) (-6804997067/10000000000) (imul_py (-1390870107/2000000000) (-3476438959/5000000000) pt127.2 hd22.1 (by norm_num)) (imul_px (-147880851/10000000000) (147880851/10000000000) pt127.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3520625987/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329005483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3551115693/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6804997067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (231539191/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (246892721/2500000000) := imul_nn (231539191/2500000000) (246892721/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-119626683/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-179016291/2000000000) := imul_px (-119626683/1250000000) (-179016291/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-125351797/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (564360483/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1789443477/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-346169067/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2143313/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2196469/16777216) := rpow_mid 23 (by norm_num) rp131 rp132 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (22432893367858349827/512000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (400753/65536) (403471/65536) hx23r (by norm_num)
  have hd23 := dtrig _ (6283/1024) (1359/65536) (by norm_num) hx23
  have hc23r : (9858908513/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9921963579/10000000000) := cos_encl2 _ (6283/1024) (isub (9858908513/10000000000) (9921963579/10000000000) (imul_nn (9889372683/10000000000) (9891499409/10000000000) pt130.1 hd23.1 (by norm_num)) (imul_nx (-3046417/1000000000) (3046417/1000000000) pt130.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-66968471/400000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-126366191/1000000000) := sin_encl2 _ (6283/1024) (iadd (-66968471/400000000) (-126366191/1000000000) (imul_py (-58763791/400000000) (-146877891/1000000000) pt130.2 hd23.1 (by norm_num)) (imul_px (-205117/10000000) (205117/10000000) pt130.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9858908513/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9921963579/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-66968471/400000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-126366191/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1259489463/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (324745259/2500000000) := imul_nn (1259489463/10000000000) (324745259/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-43837479/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-16143459/1000000000) := imul_px (-43837479/2000000000) (-16143459/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (1008785869/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1213851001/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-251078859/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-507603657/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1042139/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2136681/16777216) := rpow_mid 24 (by norm_num) rp134 rp135 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (45474772258435237309/1024000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (111845/262144) (122907/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (917/2048) (5531/262144) (by norm_num) hx24
  have hc24r : (4460432391/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9105564851/10000000000) := cos_encl2 _ (917/2048) (isub (4460432391/5000000000) (9105564851/10000000000) (imul_nn (9012211597/10000000000) (2253554509/2500000000) pt133.1 hd24.1 (by norm_num)) (imul_px (-18269363/2000000000) (18269363/2000000000) pt133.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4138264029/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (564951413/1250000000) := sin_encl2 _ (917/2048) (iadd (4138264029/10000000000) (564951413/1250000000) (imul_nn (541056979/1250000000) (4329419501/10000000000) pt133.2 hd24.1 (by norm_num)) (imul_px (-190191803/10000000000) (190191803/10000000000) pt133.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4460432391/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9105564851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4138264029/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (564951413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (110826267/1000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (579824669/5000000000) := imul_nn (110826267/1000000000) (579824669/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (102821501/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (143900031/2500000000) := imul_nn (102821501/2000000000) (143900031/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (2117048539/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (179367567/500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1494523367/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (67996467/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2029183/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (65027/524288) := rpow_mid 25 (by norm_num) rp137 rp138 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (5757361772253195763/128000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1090543/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1043/1024) (22511/1048576) (by norm_num) hx25
  have hc25r : (4943351/9765625) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (271436951/500000000) := cos_encl2 _ (1043/1024) (isub (4943351/9765625) (271436951/500000000) (imul_nn (2622380389/5000000000) (2622984833/5000000000) pt136.1 hd25.1 (by norm_num)) (imul_px (-91384677/5000000000) (91384677/5000000000) pt136.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (524932741/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8626128379/10000000000) := sin_encl2 _ (1043/1024) (iadd (524932741/625000000) (8626128379/10000000000) (imul_nn (4255772593/5000000000) (8513507049/10000000000) pt136.2 hd25.1 (by norm_num)) (imul_px (-11262133/1000000000) (11262133/1000000000) pt136.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4943351/9765625) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (271436951/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (524932741/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8626128379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (612241443/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (673321939/10000000000) := imul_nn (612241443/10000000000) (673321939/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1015839189/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1069891453/10000000000) := imul_nn (1015839189/10000000000) (1069891453/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (1364644991/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4260673279/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-239342089/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (14223599/125000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-29957859/200000000) (-938193431/10000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-1339053543/2000000000) (3978857357/2500000000) hT hI25 (by norm_num)
  have e3 := icmul (612241443/400000000) (673321939/400000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (711287541/1000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (3976285559/1250000000) := iadd (711287541/1000000000) (3976285559/1250000000) (iadd (-1638632133/2000000000) (14977235997/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38138096047/10000000000) (59593254921/10000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-200019361/5000000000) (168287407/10000000000) hM hI25 (by norm_num)
  have f3 := icmul (1015839189/400000000) (1069891453/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (2244504463/2000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (17298656959/5000000000) := isub (2244504463/2000000000) (17298656959/5000000000) (isub (29663913/7812500) (59993293643/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (83/128) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (19/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-47342949/2000000000) (-52614499/2500000000) hM hr25 (by norm_num)
  have u2 := imul_nn (14194963823/10000000000) (467636729/312500000) hT hi25 (by norm_num)
  have hY := iadd (6979124539/5000000000) (3688479333/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8555237117/10000000000) (1177203793/1250000000) hT hr25 (by norm_num)
  have v2 := imul_py (-188066857/5000000000) (-349194721/10000000000) hM hi25 (by norm_num)
  have hYI := isub (4452215919/5000000000) (4896882029/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2307128907/10000000000) (-1114501953/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1958617460729/10000000000) (-1954853143691/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10371055603/2500000000) (4370880127/1000000000) hT h2s (by norm_num)
  have g1 := imul_py (-65939005321/5000000000) (-59842105477/5000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (842825977/2000000000) (467636729/1000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-127663880757/10000000000) (-7187990229/625000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2539836019/10000000000) (2943009483/10000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-104775404047/5000000000) (-19858164321/1000000000) hw hi25 (by norm_num)
  have hZI := isub (201121479229/10000000000) (212493817577/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-344814763/5000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (4889560091/2000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (218626413/312500000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (1234136429/400000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_zero
  have hdI : (218626413/312500000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (83/128) (21/32) (28645/2048) (65027/524288) (0) (218626413/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (83/128)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-45/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (1985520098711295603/204800000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447793/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (437/128) (305/131072) (by norm_num) hx2
  have hc2r : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9624803521/10000000000) := cos_encl2 _ (437/128) (isub (-4818676919/5000000000) (-9624803521/10000000000) (imul_py (-4815545859/5000000000) (-9631065641/10000000000) pt139.1 hd2.1 (by norm_num)) (imul_nx (-156553/250000000) (156553/250000000) pt139.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533738273/2000000000) := sin_encl2 _ (437/128) (iadd (-1356760543/5000000000) (-533738273/2000000000) (imul_py (-2691109869/10000000000) (-1345551291/5000000000) pt139.2 hd2.1 (by norm_num)) (imul_nx (-22411217/10000000000) (22411217/10000000000) pt139.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9624803521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-533738273/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-618173747/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3070171539/5000000000) := imul_px (-618173747/1000000000) (-3070171539/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-348109559/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1702547019/10000000000) := imul_px (-348109559/2000000000) (-1702547019/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (381826253/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1929828461/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-348109559/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1702547019/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (3146974900887131381/204800000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1467735/524288) (1471657/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5741/2048) (1961/524288) (by norm_num) hx3
  have hc3r : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420488033/10000000000) := cos_encl2 _ (5741/2048) (isub (-4722692969/5000000000) (-9420488033/10000000000) (imul_py (-4716484989/5000000000) (-9432903993/10000000000) pt140.1 hd3.1 (by norm_num)) (imul_px (-310399/250000000) (310399/250000000) pt140.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3354781811/10000000000) := sin_encl2 _ (5741/2048) (iadd (51315533/156250000) (3354781811/10000000000) (imul_nn (3319476351/10000000000) (829874893/2500000000) pt140.2 hd3.1 (by norm_num)) (imul_nx (-35282239/10000000000) (35282239/10000000000) pt140.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9420488033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3354781811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4672658459/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4620510489/10000000000) := imul_px (-4672658459/10000000000) (-4620510489/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1610813929/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (165961981/1000000000) := imul_nn (1610813929/10000000000) (165961981/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-854395929/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-760853567/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-64866933/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-42927209/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (3971040197425255191/204800000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566531/1048576) (576253/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (279/512) (4861/1048576) (by norm_num) hx4
  have hc4r : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8575707681/10000000000) := cos_encl2 _ (279/512) (isub (8527556219/10000000000) (8575707681/10000000000) (imul_nn (2137896501/2500000000) (1068959737/1250000000) pt141.1 hd4.1 (by norm_num)) (imul_px (-4805957/2000000000) (4805957/2000000000) pt141.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (326447299/625000000) := sin_encl2 _ (279/512) (iadd (128595329/250000000) (326447299/625000000) (imul_nn (2591728561/5000000000) (2591756411/5000000000) pt141.2 hd4.1 (by norm_num)) (imul_px (-19821981/5000000000) (19821981/5000000000) pt141.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8575707681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (326447299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3470772353/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1764190303/5000000000) := imul_nn (3470772353/10000000000) (1764190303/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2093566321/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2149010413/10000000000) := imul_nn (2093566321/10000000000) (2149010413/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (327047053/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2767527039/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (392766491/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (526520801/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (9220469800329613743/409600000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (959719/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7509/2048) (1433/262144) (by norm_num) hx5
  have hc5r : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4313080241/5000000000) := cos_encl2 _ (7509/2048) (isub (-8681078613/10000000000) (-4313080241/5000000000) (imul_py (-2163421049/2500000000) (-8653554899/10000000000) pt142.1 hd5.1 (by norm_num)) (imul_nx (-27394417/10000000000) (27394417/10000000000) pt142.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496398217/1000000000) := sin_encl2 _ (7509/2048) (iadd (-1011733421/2000000000) (-496398217/1000000000) (imul_py (-1252840519/2500000000) (-5011287199/10000000000) pt142.2 hd5.1 (by norm_num)) (imul_nx (-47305029/10000000000) (47305029/10000000000) pt142.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4313080241/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-496398217/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3095966419/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3037938611/10000000000) := imul_px (-3095966419/10000000000) (-3037938611/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-902045943/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-874101121/5000000000) := imul_px (-902045943/5000000000) (-874101121/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-95917999/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-67602893/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (159740569/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (178940481/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (10264989999202176209/409600000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628255/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12733/2048) (1569/262144) (by norm_num) hx6
  have hc6r : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (199644703/200000000) := cos_encl2 _ (12733/2048) (isub (9974173537/10000000000) (199644703/200000000) (imul_nn (9978114979/10000000000) (2494573427/2500000000) pt143.1 hd6.1 (by norm_num)) (imul_nx (-1970721/5000000000) (1970721/5000000000) pt143.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119758029/2000000000) := sin_encl2 _ (12733/2048) (iadd (-179561827/2500000000) (-119758029/2000000000) (imul_py (-5268197/80000000) (-164628207/2500000000) pt143.2 hd6.1 (by norm_num)) (imul_px (-59722683/10000000000) (59722683/10000000000) pt143.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (199644703/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-119758029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3121003387/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (98986243/312500000) := imul_nn (3121003387/10000000000) (98986243/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-113957007/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-46841627/2500000000) := imul_px (-113957007/5000000000) (-46841627/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (165088337/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (724287051/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-13634689/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (85257227/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (11148119243932537291/409600000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185593/1048576) (2199175/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2141/1024) (6791/1048576) (by norm_num) hx7
  have hc7r : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912702629/10000000000) := cos_encl2 _ (2141/1024) (isub (-251260611/500000000) (-4912702629/10000000000) (imul_py (-496900953/1000000000) (-4968905319/10000000000) pt144.1 hd7.1 (by norm_num)) (imul_px (-5620269/1000000000) (5620269/1000000000) pt144.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (54439087/62500000) := sin_encl2 _ (2141/1024) (iadd (8645709313/10000000000) (54439087/62500000) (imul_nn (4338945309/5000000000) (1735614523/2000000000) pt144.2 hd7.1 (by norm_num)) (imul_nx (-6436261/2000000000) (6436261/2000000000) pt144.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4912702629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (54439087/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-180581673/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-173874953/1250000000) := imul_px (-180581673/1250000000) (-173874953/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (489595211/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1252016557/5000000000) := imul_nn (489595211/2000000000) (1252016557/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (149595001/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (75307429/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (237980261/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (167159223/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (11913120592278423829/409600000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1039649/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (2027/512) (1825/262144) (by norm_num) hx8
  have hc8r : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1358063271/2000000000) := cos_encl2 _ (2027/512) (isub (-1723009047/2500000000) (-1358063271/2000000000) (imul_py (-3420629583/5000000000) (-6841093377/10000000000) pt145.1 hd8.1 (by norm_num)) (imul_nx (-25388511/5000000000) (25388511/5000000000) pt145.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7245834833/10000000000) := sin_encl2 _ (2027/512) (iadd (-7341266851/10000000000) (-7245834833/10000000000) (imul_py (-3646819609/5000000000) (-3646731233/5000000000) pt145.2 hd8.1 (by norm_num)) (imul_nx (-47627633/10000000000) (47627633/10000000000) pt145.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1358063271/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7245834833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1818887099/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-881581327/5000000000) := imul_px (-1818887099/10000000000) (-881581327/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-484361051/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-470360463/2500000000) := imul_px (-484361051/2500000000) (-470360463/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-622127091/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-128507037/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (221179203/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (198276429/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (3146974900888460509/102400000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5870941/1048576) (5886627/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5741/1024) (7843/1048576) (by norm_num) hx9
  have hc9r : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7843026297/10000000000) := cos_encl2 _ (5741/1024) (isub (7749124659/10000000000) (7843026297/10000000000) (imul_nn (7795966437/10000000000) (7796184519/10000000000) pt146.1 hd9.1 (by norm_num)) (imul_nx (-23420889/5000000000) (23420889/5000000000) pt146.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6204059909/10000000000) := sin_encl2 _ (5741/1024) (iadd (-6320860831/10000000000) (-6204059909/10000000000) (imul_py (-6262547961/10000000000) (-6262372779/10000000000) pt146.2 hd9.1 (by norm_num)) (imul_px (-5831287/1000000000) (5831287/1000000000) pt146.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7843026297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6204059909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (23302137/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1919430337/10000000000) := imul_nn (23302137/125000000) (1919430337/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1546909519/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-746240951/5000000000) := imul_px (-1546909519/10000000000) (-746240951/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1242043869/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1662416263/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1104551113/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-349688093/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (1319150999775752719/40960000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (413995/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1633/2048) (4053/524288) (by norm_num) hx10
  have hc10r : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7041270411/10000000000) := cos_encl2 _ (1633/2048) (isub (3465217939/5000000000) (7041270411/10000000000) (imul_nn (6985748773/10000000000) (1746489379/2500000000) pt147.1 hd10.1 (by norm_num)) (imul_px (-11062579/2000000000) (11062579/2000000000) pt147.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7209170631/10000000000) := sin_encl2 _ (1633/2048) (iadd (3550473583/5000000000) (7209170631/10000000000) (imul_nn (7154951999/10000000000) (3577582899/5000000000) pt147.2 hd10.1 (by norm_num)) (imul_px (-54004833/10000000000) (54004833/10000000000) pt147.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7041270411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7209170631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1557122529/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1610743001/10000000000) := imul_nn (1557122529/10000000000) (1610743001/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1595432813/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (824575713/5000000000) := imul_nn (1595432813/10000000000) (824575713/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1399583199/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (102286227/312500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (4908817/100000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (23744381/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (6868771008928249693/204800000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226033/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1091/512) (8335/1048576) (by norm_num) hx11
  have hc11r : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1311220931/2500000000) := cos_encl2 _ (1091/512) (isub (-268987037/500000000) (-1311220931/2500000000) (imul_py (-1328099037/2500000000) (-1328057079/2500000000) pt148.1 hd11.1 (by norm_num)) (imul_px (-4209037/625000000) (4209037/625000000) pt148.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257221883/5000000000) := sin_encl2 _ (1091/512) (iadd (2107430239/2500000000) (4257221883/5000000000) (imul_nn (2117987133/2500000000) (847221619/1000000000) pt148.2 hd11.1 (by norm_num)) (imul_nx (-5278447/1250000000) (5278447/1250000000) pt148.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1311220931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4257221883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-289440643/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-138473761/1250000000) := imul_px (-289440643/2500000000) (-138473761/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (178047061/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (458093837/2500000000) := imul_nn (178047061/1000000000) (458093837/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (820701913/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (270671147/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (227135231/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (695537647/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (14236030196630083927/409600000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1751067/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6857/2048) (4325/524288) (by norm_num) hx12
  have hc12r : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9770187773/10000000000) := cos_encl2 _ (6857/2048) (isub (-9804357093/10000000000) (-9770187773/10000000000) (imul_py (-305857467/312500000) (-4893552961/5000000000) pt149.1 hd12.1 (by norm_num)) (imul_nx (-16918149/10000000000) (16918149/10000000000) pt149.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-394010767/2000000000) := sin_encl2 _ (6857/2048) (iadd (-532900581/2500000000) (-394010767/2000000000) (imul_py (-2050862971/10000000000) (-512698297/2500000000) pt149.2 hd12.1 (by norm_num)) (imul_nx (-80739353/10000000000) (80739353/10000000000) pt149.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9770187773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-394010767/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1995579109/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1950387859/10000000000) := imul_px (-1995579109/10000000000) (-1950387859/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-86773279/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-78654969/2000000000) := imul_px (-86773279/2000000000) (-78654969/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-354175283/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (214981317/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (367497183/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2388875743/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (14694594868891771671/409600000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4675687/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4575/1024) (9113/1048576) (by norm_num) hx13
  have hc13r : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29217759/125000000) := cos_encl2 _ (4575/1024) (isub (-2506154431/10000000000) (-29217759/125000000) (imul_py (-2421833307/10000000000) (-605435461/2500000000) pt150.1 hd13.1 (by norm_num)) (imul_nx (-21080281/2500000000) (21080281/2500000000) pt150.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4840445447/5000000000) := sin_encl2 _ (4575/1024) (iadd (-972335281/1000000000) (-4840445447/5000000000) (imul_py (-4851152529/5000000000) (-4850969323/5000000000) pt150.2 hd13.1 (by norm_num)) (imul_nx (-2630969/1250000000) (2630969/1250000000) pt150.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-29217759/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4840445447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-96921067/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-55376301/1250000000) := imul_px (-96921067/2000000000) (-55376301/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1880166913/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1834815357/10000000000) := imul_px (-1880166913/10000000000) (-1834815357/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-419390309/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-228029091/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-21340499/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (277030193/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (188989493017005491/5120000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5781519/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5637/1024) (9231/1048576) (by norm_num) hx14
  have hc14r : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436573857/2000000000) := cos_encl2 _ (5637/1024) (isub (7058981451/10000000000) (1436573857/2000000000) (imul_nn (3560393699/5000000000) (3560531669/5000000000) pt151.1 hd14.1 (by norm_num)) (imul_nx (-61805947/10000000000) (61805947/10000000000) pt151.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2717873/3906250) := sin_encl2 _ (5637/1024) (iadd (-708340561/1000000000) (-2717873/3906250) (imul_py (-7020716271/10000000000) (-7020444219/10000000000) pt151.2 hd14.1 (by norm_num)) (imul_px (-62689339/10000000000) (62689339/10000000000) pt151.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436573857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2717873/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1275114929/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (33113117/250000000) := imul_nn (1275114929/10000000000) (33113117/250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1306183529/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-31420741/250000000) := imul_px (-1306183529/10000000000) (-31420741/250000000) hp14 hs14 (by norm_num)
  have hS14 : (436334311/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1096495589/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1348864527/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-351384627/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (15514419602109181559/409600000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (205667/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (383/2048) (9571/1048576) (by norm_num) hx15
  have hc15r : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842612523/10000000000) := cos_encl2 _ (383/2048) (isub (4904131219/5000000000) (9842612523/10000000000) (imul_nn (2456308207/2500000000) (9825642133/10000000000) pt152.1 hd15.1 (by norm_num)) (imul_px (-1697039/1000000000) (1697039/1000000000) pt152.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948920211/10000000000) := sin_encl2 _ (383/2048) (iadd (442368341/2500000000) (1948920211/10000000000) (imul_nn (929579031/5000000000) (1859235513/10000000000) pt152.2 hd15.1 (by norm_num)) (imul_px (-44842349/5000000000) (44842349/5000000000) pt152.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9842612523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1948920211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1694220621/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1736510293/10000000000) := imul_nn (1694220621/10000000000) (1736510293/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (305648251/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (34384367/1000000000) := imul_nn (305648251/10000000000) (34384367/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (532638733/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1416502941/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-260804069/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-22432849/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1420041/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (7942080394853162909/204800000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1133063/1048576) (1152505/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (279/256) (9721/1048576) (by norm_num) hx16
  have hc16r : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (941685701/2000000000) := cos_encl2 _ (279/256) (isub (2271925313/5000000000) (941685701/2000000000) (imul_nn (1156510041/2500000000) (4626238967/10000000000) pt153.1 hd16.1 (by norm_num)) (imul_px (-41094769/5000000000) (41094769/5000000000) pt153.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8908434729/10000000000) := sin_encl2 _ (279/256) (iadd (88222771/100000000) (8908434729/10000000000) (imul_nn (4432582713/5000000000) (8865546403/10000000000) pt153.2 hd16.1 (by norm_num)) (imul_px (-21444163/5000000000) (21444163/5000000000) pt153.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (941685701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8908434729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (752708943/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (159410513/2000000000) := imul_nn (752708943/10000000000) (159410513/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1461449203/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (30160767/200000000) := imul_nn (1461449203/10000000000) (30160767/200000000) hp16 hs16 (by norm_num)
  have hS16 : (23066111/80000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3630058447/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (418232927/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (574556383/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2672085/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2731895/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (4057869812023169051/102400000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1021029/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3969/2048) (4965/524288) (by norm_num) hx17
  have hc17r : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3501411863/10000000000) := cos_encl2 _ (3969/2048) (isub (-3678347003/10000000000) (-3501411863/10000000000) (imul_py (-3589959921/10000000000) (-717959789/2000000000) pt154.1 hd17.1 (by norm_num)) (imul_px (-44193541/5000000000) (44193541/5000000000) pt154.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367387883/10000000000) := sin_encl2 _ (3969/2048) (iadd (9298975627/10000000000) (9367387883/10000000000) (imul_nn (4666486249/5000000000) (2333347753/2500000000) pt154.2 hd17.1 (by norm_num)) (imul_nx (-33996871/10000000000) (33996871/10000000000) pt154.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3501411863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9367387883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-598958599/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-111533047/2000000000) := imul_px (-598958599/10000000000) (-111533047/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1481035547/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1525325783/10000000000) := imul_nn (1481035547/10000000000) (1525325783/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (571076319/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (768098303/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (949634237/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2674438549/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2574861/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1316835/8388608) := rpow_mid 18 (by norm_num) rp65 rp66 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (2069867475122717287/51200000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860055/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2803/1024) (10217/1048576) (by norm_num) hx18
  have hc18r : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577531283/5000000000) := cos_encl2 _ (2803/1024) (isub (-4616077691/5000000000) (-4577531283/5000000000) (imul_py (-9193827189/10000000000) (-9193390759/10000000000) pt155.1 hd18.1 (by norm_num)) (imul_px (-38328193/10000000000) (38328193/10000000000) pt155.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005806023/2500000000) := sin_encl2 _ (2803/1024) (iadd (3843873747/10000000000) (1005806023/2500000000) (imul_nn (1966727777/5000000000) (786728457/2000000000) pt155.2 hd18.1 (by norm_num)) (imul_nx (-89581807/10000000000) (89581807/10000000000) pt155.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4577531283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1005806023/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-289850839/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1405061099/10000000000) := imul_px (-289850839/2000000000) (-1405061099/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (589933431/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (315780777/5000000000) := imul_nn (589933431/10000000000) (315780777/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (835051081/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1667332113/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (497840381/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3306000103/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-599197479/10000000000) (-58714529/2000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (34816010043/10000000000) (46262208961/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-2608657551/1000000000) (-12645549891/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (4065118527/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (10338768267/5000000000) := iadd (4065118527/5000000000) (10338768267/5000000000) (iadd (8554203141/2500000000) (11492159079/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11679706159/10000000000) (5832914717/2500000000) hT hS18 (by norm_num)
  have f2 := imul_py (-297023447/2500000000) (-218777511/2500000000) hM hI18 (by norm_num)
  have f3 := icmul (5309400879/5000000000) (2842026993/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (1186708231/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (6950475449/5000000000) := isub (1186708231/10000000000) (6950475449/5000000000) (isub (12554816203/10000000000) (1532484541/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (83/128) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (61745849/1250000000) (520825727/10000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (8251290591/10000000000) (8837698631/10000000000) hT hi18 (by norm_num)
  have hY := iadd (8745257383/10000000000) (4679262179/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20280005541/10000000000) (-19652331631/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-113483717/5000000000) (-207398471/10000000000) hM hi18 (by norm_num)
  have hYI := isub (-2007260707/1000000000) (-19425364197/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1165161133/5000000000) (-450439453/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1960485053659/10000000000) (-979281264543/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (19668960571/5000000000) (10385732651/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (275190001957/10000000000) (142062059413/5000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (1160337739/5000000000) (2623691781/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (55502135487/2000000000) (286747810607/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3010313323/5000000000) (-5527218271/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-123816698709/10000000000) (-115542151261/10000000000) hw hi18 (by norm_num)
  have hZI := isub (21904304923/2000000000) (59144740219/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4735746529/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (4408111001/2500000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1425804303/1250000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (24484890917/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4735746529/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1425804303/1250000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (41/64) (83/128) (57317/4096) (1316835/8388608) (4735746529/10000000000) (1425804303/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (83/128)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-45/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (19864558474050502719/2048000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790987/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (7001/2048) (1269/524288) (by norm_num) hx2
  have hc2r : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505681/2000000000) := cos_encl2 _ (7001/2048) (isub (-9625788603/10000000000) (-1922505681/2000000000) (imul_py (-9619172593/10000000000) (-1923828883/2000000000) pt156.1 hd2.1 (by norm_num)) (imul_nx (-661601/1000000000) (661601/1000000000) pt156.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2710117383/10000000000) := sin_encl2 _ (7001/2048) (iadd (-2756690371/10000000000) (-2710117383/10000000000) (imul_py (-2733407881/10000000000) (-2733399873/10000000000) pt156.2 hd2.1 (by norm_num)) (imul_nx (-2328249/1000000000) (2328249/1000000000) pt156.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2710117383/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3087159561/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6132511913/10000000000) := imul_px (-3087159561/5000000000) (-6132511913/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-442059523/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1728975607/10000000000) := imul_px (-442059523/2500000000) (-1728975607/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1912840439/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3867488087/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-442059523/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1728975607/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (31484580274768320713/2048000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943237/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1439/512) (3835/1048576) (by norm_num) hx3
  have hc3r : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590317419/625000000) := cos_encl2 _ (1439/512) (isub (-9468917027/10000000000) (-590317419/625000000) (imul_py (-9457029491/10000000000) (-59106039/62500000) pt157.1 hd3.1 (by norm_num)) (imul_px (-742971/625000000) (742971/625000000) pt157.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3284909601/10000000000) := sin_encl2 _ (1439/512) (iadd (3215712697/10000000000) (3284909601/10000000000) (imul_nn (3250300279/10000000000) (3250322019/10000000000) pt157.2 hd3.1 (by norm_num)) (imul_nx (-17293791/5000000000) (17293791/5000000000) pt157.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-590317419/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3284909601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2342149677/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4632571589/10000000000) := imul_px (-2342149677/5000000000) (-4632571589/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1577225531/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (325010767/2000000000) := imul_nn (1577225531/10000000000) (325010767/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-214654619/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-382541751/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-191012561/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-25980443/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (39729116948127657843/2048000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (586127/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1135/2048) (5007/1048576) (by norm_num) hx4
  have hc4r : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528350627/10000000000) := cos_encl2 _ (1135/2048) (isub (1059749389/1250000000) (8528350627/10000000000) (imul_nn (4251562199/5000000000) (8503221341/10000000000) pt158.1 hd4.1 (by norm_num)) (imul_px (-12564643/5000000000) (12564643/5000000000) pt158.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060645751/2000000000) := sin_encl2 _ (1135/2048) (iadd (5221962187/10000000000) (1060645751/2000000000) (imul_nn (164455171/312500000) (526262547/1000000000) pt158.2 hd4.1 (by norm_num)) (imul_px (-8120657/2000000000) (8120657/2000000000) pt158.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528350627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1060645751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3450600651/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3508896067/10000000000) := imul_nn (3450600651/10000000000) (3508896067/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2125373497/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (436391029/2000000000) := imul_nn (2125373497/10000000000) (436391029/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (103679287/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (548762513/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (241795117/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2078033373/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (92248152826931832939/4096000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481285/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7531/2048) (699/131072) (by norm_num) hx5
  have hc5r : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572011141/10000000000) := cos_encl2 _ (7531/2048) (isub (-345062899/400000000) (-8572011141/10000000000) (imul_py (-8599352951/10000000000) (-1719846133/2000000000) pt159.1 hd5.1 (by norm_num)) (imul_nx (-6804881/2500000000) (6804881/2500000000) pt159.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5058098173/10000000000) := sin_encl2 _ (7531/2048) (iadd (-5149890539/10000000000) (-5058098173/10000000000) (imul_py (-5104030647/10000000000) (-1020791613/2000000000) pt159.2 hd5.1 (by norm_num)) (imul_nx (-11464973/2500000000) (11464973/2500000000) pt159.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572011141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5058098173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-615305537/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3018868437/10000000000) := imul_px (-615305537/2000000000) (-3018868437/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1836625249/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-178134777/1000000000) := imul_px (-1836625249/10000000000) (-178134777/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-48454551/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1074437/39062500) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (97735687/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (296685603/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (102698277497690894357/4096000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631303/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12757/2048) (1593/262144) (by norm_num) hx6
  have hc6r : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994308181/5000000000) := cos_encl2 _ (12757/2048) (isub (9981850209/10000000000) (4994308181/5000000000) (imul_nn (9985141101/10000000000) (998532547/1000000000) pt160.1 hd6.1 (by norm_num)) (imul_nx (-822723/2500000000) (822723/2500000000) pt160.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24043/500000) := sin_encl2 _ (12757/2048) (iadd (-602227909/10000000000) (-24043/500000) (imul_py (-108309791/2000000000) (-270769477/5000000000) pt160.2 hd6.1 (by norm_num)) (imul_px (-30339477/5000000000) (30339477/5000000000) pt160.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994308181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-24043/500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1561702741/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (158479233/500000000) := imul_nn (1561702741/5000000000) (158479233/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-7643951/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-150465167/10000000000) := imul_px (-7643951/400000000) (-150465167/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (659714993/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (723632197/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5835193/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (36555109/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (111533732013349841143/4096000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1099445/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/512) (3403/524288) (by norm_num) hx7
  have hc7r : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2511378579/5000000000) := cos_encl2 _ (1077/512) (isub (-2567344919/5000000000) (-2511378579/5000000000) (imul_py (-507877699/1000000000) (-2539335003/5000000000) pt161.1 hd7.1 (by norm_num)) (imul_px (-3494553/625000000) (3494553/625000000) pt161.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647256719/10000000000) := sin_encl2 _ (1077/512) (iadd (8581145549/10000000000) (8647256719/10000000000) (imul_nn (1722822081/2000000000) (8614291863/10000000000) pt161.2 hd7.1 (by norm_num)) (imul_nx (-4120607/1250000000) (4120607/1250000000) pt161.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2511378579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647256719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1476126127/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-355540211/2500000000) := imul_px (-1476126127/10000000000) (-355540211/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2429695247/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2485922611/10000000000) := imul_nn (2429695247/10000000000) (2485922611/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (232546769/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (184045993/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2336332159/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2632143047/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (119187350844409568617/4096000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4172895/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1017/256) (7263/1048576) (by norm_num) hx8
  have hc8r : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689580693/10000000000) := cos_encl2 _ (1017/256) (isub (-135841359/200000000) (-6689580693/10000000000) (imul_py (-3370452587/5000000000) (-6740743469/10000000000) pt162.1 hd8.1 (by norm_num)) (imul_nx (-6395347/1250000000) (6395347/1250000000) pt162.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1834904793/2500000000) := sin_encl2 _ (1017/256) (iadd (-3716589309/5000000000) (-1834904793/2500000000) (imul_py (-7386487491/10000000000) (-7386310299/10000000000) pt162.2 hd8.1 (by norm_num)) (imul_nx (-46691127/10000000000) (46691127/10000000000) pt162.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689580693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1834904793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1792504339/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-868502897/5000000000) := imul_px (-1792504339/10000000000) (-868502897/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-196170077/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1905793743/10000000000) := imul_px (-196170077/1000000000) (-1905793743/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-314885247/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-5292757/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (374631389/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (90793663/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (31484580274781618257/1024000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943237/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1439/256) (3835/524288) (by norm_num) hx9
  have hc9r : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1983012417/2500000000) := cos_encl2 _ (1439/256) (isub (1568380409/2000000000) (1983012417/2500000000) (imul_nn (7886870357/10000000000) (1971770339/2500000000) pt163.1 hd9.1 (by norm_num)) (imul_nx (-5621039/1250000000) (5621039/1250000000) pt163.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044911139/5000000000) := sin_encl2 _ (1439/256) (iadd (-620536973/1000000000) (-3044911139/5000000000) (imul_py (-6147678237/10000000000) (-6147513771/10000000000) pt163.2 hd9.1 (by norm_num)) (imul_px (-57691493/10000000000) (57691493/10000000000) pt163.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1983012417/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044911139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (377297997/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1941217101/10000000000) := imul_nn (377297997/2000000000) (1941217101/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-759322643/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-732500143/5000000000) := imul_px (-759322643/5000000000) (-732500143/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1256719491/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1676579251/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1144013897/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-369325491/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (13197726977508608587/409600000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (843819/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (13/16) (8149/1048576) (by norm_num) hx10
  have hc10r : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (433329833/625000000) := cos_encl2 _ (13/16) (isub (6820226249/10000000000) (433329833/625000000) (imul_nn (3438323977/5000000000) (6876855623/10000000000) pt164.1 hd10.1 (by norm_num)) (imul_px (-11284341/2000000000) (11284341/2000000000) pt164.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656764991/5000000000) := sin_encl2 _ (13/16) (iadd (3603211941/5000000000) (3656764991/5000000000) (imul_nn (7259867311/10000000000) (7260086553/10000000000) pt164.2 hd10.1 (by norm_num)) (imul_px (-53443429/10000000000) (53443429/10000000000) pt164.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (433329833/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656764991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (766180377/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (79301939/500000000) := imul_nn (766180377/5000000000) (79301939/500000000) hp10 hc10 (by norm_num)
  have hi10 : (1619131203/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (418256101/2500000000) := imul_nn (1619131203/10000000000) (418256101/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (557816049/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3262618031/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (237558653/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (467186711/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (68720081675465262289/2048000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2242227/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1099/512) (8525/1048576) (by norm_num) hx11
  have hc11r : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343936057/2500000000) := cos_encl2 _ (1099/512) (isub (-5512317181/10000000000) (-1343936057/2500000000) (imul_py (-5444120667/10000000000) (-2721970371/5000000000) pt165.1 hd11.1 (by norm_num)) (imul_px (-34098257/5000000000) (34098257/5000000000) pt165.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686488059/2000000000) := sin_encl2 _ (1099/512) (iadd (2085910217/2500000000) (1686488059/2000000000) (imul_nn (838790197/1000000000) (8388179193/10000000000) pt165.2 hd11.1 (by norm_num)) (imul_nx (-22130551/5000000000) (22130551/5000000000) pt165.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1343936057/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1686488059/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-593147033/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1135429589/10000000000) := imul_px (-593147033/5000000000) (-1135429589/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (220286167/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (453681889/2500000000) := imul_nn (220286167/1250000000) (453681889/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1602786179/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1063594221/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1118703321/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1374550489/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (142427394445845089971/4096000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759711/524288) (1768481/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6891/2048) (4385/524288) (by norm_num) hx12
  have hc12r : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866596867/5000000000) := cos_encl2 _ (6891/2048) (isub (-4885276831/5000000000) (-4866596867/5000000000) (imul_py (-4876022121/5000000000) (-4875851577/5000000000) pt166.1 hd12.1 (by norm_num)) (imul_nx (-925471/500000000) (925471/500000000) pt166.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1065709431/5000000000) := sin_encl2 _ (6891/2048) (iadd (-2294623077/10000000000) (-1065709431/5000000000) (imul_py (-276632459/1250000000) (-2212982267/10000000000) pt166.2 hd12.1 (by norm_num)) (imul_nx (-16312681/2000000000) (16312681/2000000000) pt166.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866596867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1065709431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-994349379/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1943002871/10000000000) := imul_px (-994349379/5000000000) (-1943002871/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-116761911/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-425487571/10000000000) := imul_px (-116761911/2500000000) (-425487571/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-385912579/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (184185571/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (885179499/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2323613407/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (147015202321569152883/4096000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693799/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9185/2048) (8921/1048576) (by norm_num) hx13
  have hc13r : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355289/5000000000) := cos_encl2 _ (9185/2048) (isub (-1169280739/5000000000) (-1086355289/5000000000) (imul_py (-1127838423/5000000000) (-225559521/1000000000) pt167.1 hd13.1 (by norm_num)) (imul_nx (-10360579/1250000000) (10360579/1250000000) pt167.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861365861/5000000000) := sin_encl2 _ (9185/2048) (iadd (-9761465677/10000000000) (-4861365861/5000000000) (imul_py (-974227499/1000000000) (-9741922409/10000000000) pt167.2 hd13.1 (by norm_num)) (imul_nx (-19190687/10000000000) (19190687/10000000000) pt167.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4861365861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-452198537/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-411792961/10000000000) := imul_px (-452198537/10000000000) (-411792961/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-37750733/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-230343179/1250000000) := imul_px (-37750733/200000000) (-230343179/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-209527779/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-22760739/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-29294413/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (19234719/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (1890785612018799743/51200000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5780865/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11309/2048) (9343/1048576) (by norm_num) hx14
  have hc14r : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (114085359/156250000) := cos_encl2 _ (11309/2048) (isub (3589125381/5000000000) (114085359/156250000) (imul_nn (723971317/1000000000) (905000071/1250000000) pt168.1 hd14.1 (by norm_num)) (imul_nx (-7682801/1250000000) (7682801/1250000000) pt168.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-683321559/1000000000) := sin_encl2 _ (11309/2048) (iadd (-3481254409/5000000000) (-683321559/1000000000) (imul_py (-1379599823/2000000000) (-6897725293/10000000000) pt168.2 hd14.1 (by norm_num)) (imul_px (-64509703/10000000000) (64509703/10000000000) pt168.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (114085359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-683321559/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (81041213/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (168299177/1250000000) := imul_nn (81041213/625000000) (168299177/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-12838901/100000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1234333207/10000000000) := imul_px (-12838901/100000000) (-1234333207/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (114637073/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (559393013/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-175133469/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-47091577/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (155217313376521549907/4096000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (205081/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (419/2048) (9447/1048576) (by norm_num) hx15
  have hc15r : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809747887/10000000000) := cos_encl2 _ (419/2048) (isub (1954548533/2000000000) (9809747887/10000000000) (imul_nn (4895523293/5000000000) (4895721983/5000000000) pt169.1 hd15.1 (by norm_num)) (imul_px (-18303921/10000000000) (18303921/10000000000) pt169.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1059935203/5000000000) := sin_encl2 _ (419/2048) (iadd (1943358637/10000000000) (1059935203/5000000000) (imul_nn (1015786647/5000000000) (2031655749/10000000000) pt169.2 hd15.1 (by norm_num)) (imul_px (-88214657/10000000000) (88214657/10000000000) pt169.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9809747887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1059935203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1688085147/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (865356029/5000000000) := imul_nn (1688085147/10000000000) (865356029/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (335684153/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (374004033/10000000000) := imul_nn (335684153/10000000000) (374004033/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2146633439/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (712374521/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1065383599/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-379461199/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1420041/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (79458233896281853457/2048000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152051/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2269/2048) (9677/1048576) (by norm_num) hx16
  have hc16r : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4547899609/10000000000) := cos_encl2 _ (2269/2048) (isub (438255853/1000000000) (4547899609/10000000000) (imul_nn (558141749/1250000000) (4465324147/10000000000) pt170.1 hd16.1 (by norm_num)) (imul_px (-41287731/5000000000) (41287731/5000000000) pt170.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449444187/500000000) := sin_encl2 _ (2269/2048) (iadd (4453042187/5000000000) (449444187/500000000) (imul_nn (447364677/500000000) (4473837287/5000000000) pt170.2 hd16.1 (by norm_num)) (imul_px (-20604583/5000000000) (20604583/5000000000) pt170.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4547899609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (449444187/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (145198039/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (7698779/100000000) := imul_nn (145198039/2000000000) (7698779/100000000) hp16 hc16 (by norm_num)
  have hi16 : (1475332249/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (760828463/5000000000) := imul_nn (1475332249/10000000000) (760828463/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1436311817/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (226210999/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8198973/200000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1142195727/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2672085/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2731895/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (40597822310304063623/1024000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2061387/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4007/2048) (9803/1048576) (by norm_num) hx17
  have hc17r : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459465853/1250000000) := cos_encl2 _ (4007/2048) (isub (-1924564561/5000000000) (-459465853/1250000000) (imul_py (-1881255093/5000000000) (-23514661/62500000) pt171.1 hd17.1 (by norm_num)) (imul_px (-10827367/1250000000) (10827367/1250000000) pt171.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9300352879/10000000000) := sin_encl2 _ (4007/2048) (iadd (9229597549/10000000000) (9300352879/10000000000) (imul_nn (4632386383/5000000000) (4632588831/5000000000) pt171.2 hd17.1 (by norm_num)) (imul_nx (-35175217/10000000000) (35175217/10000000000) pt171.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-459465853/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9300352879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-78345959/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-585428149/10000000000) := imul_px (-78345959/1250000000) (-585428149/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1469985793/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (151441023/1000000000) := imul_nn (1469985793/10000000000) (151441023/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (1122927981/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (606789567/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1879934443/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2656605957/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2574861/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1316835/8388608) := rpow_mid 18 (by norm_num) rp65 rp66 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (20708429755910069251/512000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880013/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5645/2048) (10227/1048576) (by norm_num) hx18
  have hc18r : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922997189/1000000000) := cos_encl2 _ (5645/2048) (isub (-465185761/500000000) (-922997189/1000000000) (imul_py (-9267063939/10000000000) (-9266623171/10000000000) pt172.1 hd18.1 (by norm_num)) (imul_px (-36651281/10000000000) (36651281/10000000000) pt172.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (962061417/2500000000) := sin_encl2 _ (5645/2048) (iadd (366729937/1000000000) (962061417/2500000000) (imul_nn (3757683151/10000000000) (3757861887/10000000000) pt172.2 hd18.1 (by norm_num)) (imul_nx (-90383781/10000000000) (90383781/10000000000) pt172.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-922997189/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (962061417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-292097517/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-354139427/2500000000) := imul_px (-292097517/2000000000) (-354139427/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (70354239/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (302046811/5000000000) := imul_nn (70354239/1250000000) (302046811/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (785368377/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1617390127/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (488553671/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3260699579/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (310769/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1272005/8388608) := rpow_mid 19 (by norm_num) rp174 rp175 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (168766408968828906183/4096000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3673503/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7195/2048) (10337/1048576) (by norm_num) hx19
  have hc19r : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29003941/31250000) := cos_encl2 _ (7195/2048) (isub (-4676651639/5000000000) (-29003941/31250000) (imul_py (-372700343/400000000) (-9317055823/10000000000) pt173.1 hd19.1 (by norm_num)) (imul_nx (-35794703/10000000000) (35794703/10000000000) pt173.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221184553/625000000) := sin_encl2 _ (7195/2048) (iadd (-930708933/2500000000) (-221184553/625000000) (imul_py (-907745627/2500000000) (-453850759/1250000000) pt173.2 hd19.1 (by norm_num)) (imul_nx (-11481653/1250000000) (11481653/1250000000) pt173.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-29003941/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-221184553/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-354571597/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1375354879/10000000000) := imul_px (-354571597/2500000000) (-1375354879/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-282255749/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-262211999/5000000000) := imul_px (-282255749/5000000000) (-262211999/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-632918011/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (15127203/625000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1878256857/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2736275581/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-43490709/5000000000) (227454911/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (2628321491/1000000000) (19153929067/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-6736860343/2500000000) (-26131742701/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (-18780197/250000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (1550446293/1250000000) := iadd (-18780197/250000000) (1550446293/1250000000) (iadd (6549058373/2500000000) (7707062609/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4430426077/5000000000) (105890421/312500000) hT hS19 (by norm_num)
  have f2 := imul_py (-983349037/10000000000) (-165081169/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (-5362859231/5000000000) (-4982027981/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (440882121/2500000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (15097560971/10000000000) := isub (440882121/2500000000) (15097560971/10000000000) (isub (-4100263739/5000000000) (4371842509/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (83/128) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (483523199/10000000000) (509696671/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1975790243/2500000000) (-293539163/400000000) hT hi19 (by norm_num)
  have hY := iadd (-7419637773/10000000000) (-1707195601/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2482001179/1250000000) (-9622951123/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (184367811/10000000000) (5071783/250000000) hM hi19 (by norm_num)
  have hYI := isub (-1253680047/625000000) (-19430270057/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1165161133/5000000000) (-450439453/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-981165161133/5000000000) (-1960406928657/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (39356460571/10000000000) (133/32) hT h2s (by norm_num)
  have g1 := imul_nx (53925104683/2000000000) (278314638483/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-1173125457/5000000000) (-2063947239/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (267279272501/10000000000) (69062672811/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5894752801/10000000000) (-2706455003/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (102808443923/10000000000) (5538790149/500000000) hw hi19 (by norm_num)
  have hZI := isub (-116670555781/10000000000) (-108221353929/10000000000) g3 g4 (by norm_num)
  have hPR2 : (119858151/312500000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (1732501507/1000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2741737637/2500000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (12326173143/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (119858151/312500000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2741737637/2500000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (41/64) (83/128) (14) (1272005/8388608) (119858151/312500000) (2741737637/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (83/128) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-45/128) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5351689/8388608) := rpow_mid 2 (by norm_num) rp68 rp69 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (1985520098711295603/204800000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (448433/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6997/2048) (625/131072) (by norm_num) hx2
  have hc2r : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-600714951/625000000) := cos_encl2 _ (6997/2048) (isub (-385497489/400000000) (-600714951/625000000) (imul_py (-962449293/1000000000) (-9624383511/10000000000) pt176.1 hd2.1 (by norm_num)) (imul_nx (-2588859/2000000000) (2588859/2000000000) pt176.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2668691211/10000000000) := sin_encl2 _ (6997/2048) (iadd (-345063549/1250000000) (-2668691211/10000000000) (imul_py (-2714615233/10000000000) (-271458437/1000000000) pt176.2 hd2.1 (by norm_num)) (imul_nx (-45893159/10000000000) (45893159/10000000000) pt176.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-600714951/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2668691211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1537101471/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1219740383/2000000000) := imul_px (-1537101471/2500000000) (-1219740383/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-88056221/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1693352247/10000000000) := imul_px (-88056221/500000000) (-1693352247/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (962898529/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (780259617/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-88056221/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1693352247/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2057201/4194304) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (3146974900887131381/204800000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2951261/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5749/2048) (7773/1048576) (by norm_num) hx3
  have hc3r : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271421/10000000000) := cos_encl2 _ (5749/2048) (isub (-9470198591/10000000000) (-9421271421/10000000000) (imul_py (-2361466193/2500000000) (-236140131/250000000) pt177.1 hd3.1 (by norm_num)) (imul_px (-24333819/10000000000) (24333819/10000000000) pt177.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3352648151/10000000000) := sin_encl2 _ (5749/2048) (iadd (3212515257/10000000000) (3352648151/10000000000) (imul_nn (3282536607/10000000000) (3282626801/10000000000) pt177.2 hd3.1 (by norm_num)) (imul_nx (-1400427/200000000) (1400427/200000000) pt177.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3352648151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-116122377/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4581403609/10000000000) := imul_px (-116122377/250000000) (-4581403609/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1562191379/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1644389899/10000000000) := imul_nn (1562191379/10000000000) (1644389899/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-198325241/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-170026381/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-198933041/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-12240587/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1707111/4194304) := rpow_mid 4 (by norm_num) rp74 rp75 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (3971040197425255191/204800000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566297/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1125/2048) (9703/1048576) (by norm_num) hx4
  have hc4r : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (428856461/500000000) := cos_encl2 _ (1125/2048) (isub (8480138201/10000000000) (428856461/500000000) (imul_nn (1705690227/2000000000) (4264408143/5000000000) pt178.1 hd4.1 (by norm_num)) (imul_px (-24156467/5000000000) (24156467/5000000000) pt178.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299964683/10000000000) := sin_encl2 _ (1125/2048) (iadd (2570949157/5000000000) (5299964683/10000000000) (imul_nn (1305204933/2500000000) (1044208653/2000000000) pt178.2 hd4.1 (by norm_num)) (imul_px (-39460709/5000000000) (39460709/5000000000) pt178.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (428856461/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299964683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1707147057/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3490951453/10000000000) := imul_nn (1707147057/5000000000) (3490951453/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (414048751/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (431424523/2000000000) := imul_nn (414048751/2000000000) (431424523/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (52419863/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2810845929/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (935655357/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2108160267/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5908561/16777216) := rpow_mid 5 (by norm_num) rp77 rp78 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (9220469800329613743/409600000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479877/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (235/64) (1403/131072) (by norm_num) hx5
  have hc5r : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1071501279/1250000000) := cos_encl2 _ (235/64) (isub (-347231263/400000000) (-1071501279/1250000000) (imul_py (-8626643007/10000000000) (-5391343/6250000) pt179.1 hd5.1 (by norm_num)) (imul_nx (-6767321/1250000000) (6767321/1250000000) pt179.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4965139627/10000000000) := sin_encl2 _ (235/64) (iadd (-5150109253/10000000000) (-4965139627/10000000000) (imul_py (-1264442329/2500000000) (-1264369891/2500000000) pt179.2 hd5.1 (by norm_num)) (imul_nx (-92339937/10000000000) (92339937/10000000000) pt179.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1071501279/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4965139627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-382147189/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2981147057/10000000000) := imul_px (-382147189/1250000000) (-2981147057/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1813753527/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-107922551/625000000) := imul_px (-1813753527/10000000000) (-107922551/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-218092181/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-21287641/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (57557187/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (381399451/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2624869/8388608) := rpow_mid 6 (by norm_num) rp80 rp81 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (10264989999202176209/409600000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628231/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12745/2048) (3129/262144) (by norm_num) hx6
  have hc6r : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (624321451/625000000) := cos_encl2 _ (12745/2048) (isub (1994821517/2000000000) (624321451/625000000) (imul_nn (499063493/500000000) (9981980941/10000000000) pt180.1 hd6.1 (by norm_num)) (imul_nx (-286491/400000000) (286491/400000000) pt180.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60107193/1250000000) := sin_encl2 _ (12745/2048) (iadd (-719193889/10000000000) (-60107193/1250000000) (imul_py (-60004709/1000000000) (-600004343/10000000000) pt180.2 hd6.1 (by norm_num)) (imul_px (-119146799/10000000000) (119146799/10000000000) pt180.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (624321451/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-60107193/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1538799739/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (390711313/1250000000) := imul_nn (1538799739/5000000000) (390711313/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-9001683/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-29674573/2000000000) := imul_px (-9001683/400000000) (-29674573/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (660353779/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (46177959/156250000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-20935611/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (116513293/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1187591/4194304) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (11148119243932537291/409600000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1092789/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4295/2048) (6731/524288) (by norm_num) hx7
  have hc7r : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-614071921/1250000000) := cos_encl2 _ (4295/2048) (isub (-641874943/1250000000) (-614071921/1250000000) (imul_py (-200959779/400000000) (-5023580437/10000000000) pt181.1 hd7.1 (by norm_num)) (imul_px (-111005069/10000000000) (111005069/10000000000) pt181.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (87108563/100000000) := sin_encl2 _ (4295/2048) (iadd (8581143999/10000000000) (87108563/100000000) (imul_nn (2161410967/2500000000) (8646356431/10000000000) pt181.2 hd7.1 (by norm_num)) (imul_nx (-64499869/10000000000) (64499869/10000000000) pt181.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-614071921/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (87108563/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1453943073/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1369977439/10000000000) := imul_px (-1453943073/10000000000) (-1369977439/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2393036809/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (493284919/2000000000) := imul_nn (2393036809/10000000000) (493284919/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1187472043/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1585411937/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2225551921/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2699451181/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2178175/8388608) := rpow_mid 8 (by norm_num) rp86 rp87 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (11913120592278423829/409600000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1043233/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4061/1024) (3617/262144) (by norm_num) hx8
  have hc8r : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3344657797/5000000000) := cos_encl2 _ (4061/1024) (isub (-3446259823/5000000000) (-3344657797/5000000000) (imul_py (-6791240847/10000000000) (-6790594393/10000000000) pt182.1 hd8.1 (by norm_num)) (imul_nx (-101278799/10000000000) (101278799/10000000000) pt182.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3622916117/5000000000) := sin_encl2 _ (4061/1024) (iadd (-743393877/1000000000) (-3622916117/5000000000) (imul_py (-3670117429/5000000000) (-3669768073/5000000000) pt182.2 hd8.1 (by norm_num)) (imul_nx (-11712989/1250000000) (11712989/1250000000) pt182.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3344657797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3622916117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-447425663/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-106809201/625000000) := imul_px (-447425663/2500000000) (-106809201/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-386057367/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-115695177/625000000) := imul_px (-386057367/2000000000) (-115695177/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-602230609/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-123535279/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (147632543/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (848328349/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2018011/8388608) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (3146974900888460509/102400000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2935557/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11497/2048) (7675/524288) (by norm_num) hx9
  have hc9r : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932681743/10000000000) := cos_encl2 _ (11497/2048) (isub (3875082277/5000000000) (7932681743/10000000000) (imul_nn (3920501513/5000000000) (7841843271/10000000000) pt183.1 hd9.1 (by norm_num)) (imul_nx (-11354809/1250000000) (11354809/1250000000) pt183.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044909341/5000000000) := sin_encl2 _ (11497/2048) (iadd (-6320075503/10000000000) (-3044909341/5000000000) (imul_py (-6205279537/10000000000) (-775576831/1250000000) pt183.2 hd9.1 (by norm_num)) (imul_px (-57397983/5000000000) (57397983/5000000000) pt183.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7932681743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044909341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (366538013/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1908330801/10000000000) := imul_nn (366538013/2000000000) (1908330801/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-9502457/62500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1440066223/10000000000) := imul_px (-9502457/62500000) (-1440066223/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (19225929/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (892397761/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-612564017/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-295868937/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3769491/16777216) := rpow_mid 10 (by norm_num) rp92 rp93 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (1319150999775752719/40960000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (860301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1649/2048) (16013/1048576) (by norm_num) hx10
  have hc10r : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3519971579/5000000000) := cos_encl2 _ (1649/2048) (isub (6818939107/10000000000) (3519971579/5000000000) (imul_nn (3464518553/5000000000) (6929845159/10000000000) pt184.1 hd10.1 (by norm_num)) (imul_px (-110097999/10000000000) (110097999/10000000000) pt184.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (182883791/250000000) := sin_encl2 _ (1649/2048) (iadd (7102857053/10000000000) (182883791/250000000) (imul_nn (3604342007/5000000000) (7209524679/10000000000) pt184.2 hd10.1 (by norm_num)) (imul_px (-105826961/10000000000) (105826961/10000000000) pt184.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3519971579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (182883791/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1504757543/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (7908643/50000000) := imul_nn (1504757543/10000000000) (7908643/50000000) hp10 hc10 (by norm_num)
  have hi10 : (1567410643/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (32872143/200000000) := imul_nn (1567410643/10000000000) (32872143/200000000) hp10 hs10 (by norm_num)
  have hS10 : (2735216999/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1683262061/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (342282609/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (262967319/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3543579/16777216) := rpow_mid 11 (by norm_num) rp95 rp96 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (6868771008928249693/204800000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2225843/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1095/512) (16717/1048576) (by norm_num) hx11
  have hc11r : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5243335887/10000000000) := cos_encl2 _ (1095/512) (isub (-1378206423/2500000000) (-5243335887/10000000000) (imul_py (-5378422543/10000000000) (-1344434759/2500000000) pt185.1 hd11.1 (by norm_num)) (imul_px (-134403149/10000000000) (134403149/10000000000) pt185.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1703240173/2000000000) := sin_encl2 _ (1095/512) (iadd (8343637703/10000000000) (1703240173/2000000000) (imul_nn (21073459/25000000) (1053806871/1250000000) pt185.2 hd11.1 (by norm_num)) (imul_nx (-85745897/10000000000) (85745897/10000000000) pt185.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5243335887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1703240173/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-232876937/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-543454751/5000000000) := imul_px (-232876937/2000000000) (-543454751/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1729581949/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (179873887/1000000000) := imul_nn (1729581949/10000000000) (179873887/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (785416157/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (113980731/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1035932279/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1425304073/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3349181/16777216) := rpow_mid 12 (by norm_num) rp98 rp99 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (14236030196630083927/409600000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3536729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3437/1024) (17241/1048576) (by norm_num) hx12
  have hc12r : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2433425491/2500000000) := cos_encl2 _ (3437/1024) (isub (-4902566869/5000000000) (-2433425491/2500000000) (imul_py (-1954015637/2000000000) (-9768757517/10000000000) pt186.1 hd12.1 (by norm_num)) (imul_nx (-35055553/10000000000) (35055553/10000000000) pt186.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971104029/10000000000) := sin_encl2 _ (3437/1024) (iadd (-2292677319/10000000000) (-1971104029/10000000000) (imul_py (-2132034773/10000000000) (-85269863/400000000) pt186.2 hd12.1 (by norm_num)) (imul_nx (-80321273/5000000000) (80321273/5000000000) pt186.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2433425491/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971104029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1957366921/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-476436443/2500000000) := imul_px (-1957366921/10000000000) (-476436443/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-114419927/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-385919271/10000000000) := imul_px (-114419927/2500000000) (-385919271/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-386534607/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (23366803/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32283697/200000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (19717511/80000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (397473/2097152) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (14694594868891771671/409600000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1177965/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (573/128) (4461/262144) (by norm_num) hx13
  have hc13r : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2170664883/10000000000) := cos_encl2 _ (573/128) (isub (-1250965103/5000000000) (-2170664883/10000000000) (imul_py (-23364667/100000000) (-2336128389/10000000000) pt187.1 hd13.1 (by norm_num)) (imul_nx (-82731753/5000000000) (82731753/5000000000) pt187.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9682047307/10000000000) := sin_encl2 _ (573/128) (iadd (-9762976197/10000000000) (-9682047307/10000000000) (imul_py (-9723215691/10000000000) (-9721807813/10000000000) pt187.2 hd13.1 (by norm_num)) (imul_nx (-19880253/5000000000) (19880253/5000000000) pt187.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2170664883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9682047307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-118547643/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-403243197/10000000000) := imul_px (-118547643/2500000000) (-403243197/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-925187931/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-899314247/5000000000) := imul_px (-925187931/5000000000) (-899314247/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-860725179/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-29374349/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-59047753/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (666060381/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3030595/16777216) := rpow_mid 14 (by norm_num) rp104 rp105 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (188989493017005491/5120000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5799951/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2823/512) (18447/1048576) (by norm_num) hx14
  have hc14r : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228278083/312500000) := cos_encl2 _ (2823/512) (isub (7058975909/10000000000) (228278083/312500000) (imul_nn (1795345387/2500000000) (7182493017/10000000000) pt188.1 hd14.1 (by norm_num)) (imul_nx (-122405639/10000000000) (122405639/10000000000) pt188.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3415212113/5000000000) := sin_encl2 _ (2823/512) (iadd (-1771053987/2500000000) (-3415212113/5000000000) (imul_py (-6957858441/10000000000) (-6956781733/10000000000) pt188.2 hd14.1 (by norm_num)) (imul_px (-126357507/10000000000) (126357507/10000000000) pt188.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (228278083/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3415212113/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (312273301/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (41235591/312500000) := imul_nn (312273301/2500000000) (41235591/312500000) hp14 hc14 (by norm_num)
  have hi14 : (-1279675331/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1208650743/10000000000) := imul_px (-1279675331/10000000000) (-1208650743/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (15534721/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1290164563/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1515866343/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-271295181/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2898001/16777216) := rpow_mid 15 (by norm_num) rp107 rp108 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (15514419602109181559/409600000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (224099/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (401/2048) (18787/1048576) (by norm_num) hx15
  have hc15r : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843779177/10000000000) := cos_encl2 _ (401/2048) (isub (9772490263/10000000000) (9843779177/10000000000) (imul_nn (1961469507/2000000000) (1961784381/2000000000) pt189.1 hd15.1 (by norm_num)) (imul_px (-4357159/1250000000) (4357159/1250000000) pt189.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2121264083/10000000000) := sin_encl2 _ (401/2048) (iadd (4423663/25000000) (2121264083/10000000000) (imul_nn (1945208509/10000000000) (972760387/5000000000) pt189.2 hd15.1 (by norm_num)) (imul_px (-175743309/10000000000) (175743309/10000000000) pt189.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843779177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2121264083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (826351941/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (212544813/1250000000) := imul_nn (826351941/5000000000) (212544813/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (37406049/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (36641511/1000000000) := imul_nn (37406049/1250000000) (36641511/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (2041071907/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2990523067/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1216617951/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-44043813/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2779225/16777216) := rpow_mid 16 (by norm_num) rp110 rp111 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (7942080394853162909/204800000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132595/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1125/1024) (19405/1048576) (by norm_num) hx16
  have hc16r : (2191275137/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4712953809/10000000000) := cos_encl2 _ (1125/1024) (isub (2191275137/5000000000) (4712953809/10000000000) (imul_nn (1136840659/2500000000) (4548141447/10000000000) pt190.1 hd16.1 (by norm_num)) (imul_px (-82406181/5000000000) (82406181/5000000000) pt190.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1102521327/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4495015949/5000000000) := sin_encl2 _ (1125/1024) (iadd (1102521327/1250000000) (4495015949/5000000000) (imul_nn (7123471/8000000) (2226465941/2500000000) pt190.2 hd16.1 (by norm_num)) (imul_px (-42084067/5000000000) (42084067/5000000000) pt190.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2191275137/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4712953809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1102521327/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4495015949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (710432371/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (780723039/10000000000) := imul_nn (710432371/10000000000) (780723039/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (285958373/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1489241207/10000000000) := imul_nn (285958373/2000000000) (1489241207/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1375752139/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1885623053/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (106586957/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (262613191/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1336045/8388608) := rpow_mid 17 (by norm_num) rp113 rp114 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (4057869812023169051/102400000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1030757/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (997/512) (9829/524288) (by norm_num) hx17
  have hc17r : (-1925368759/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750701477/5000000000) := cos_encl2 _ (997/512) (isub (-1925368759/5000000000) (-1750701477/5000000000) (imul_py (-735278653/2000000000) (-3675747207/10000000000) pt191.1 hd17.1 (by norm_num)) (imul_px (-174344253/10000000000) (174344253/10000000000) pt191.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229127739/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368607099/10000000000) := sin_encl2 _ (997/512) (iadd (9229127739/10000000000) (9368607099/10000000000) (imul_nn (1162256287/1250000000) (4649842271/5000000000) pt191.2 hd17.1 (by norm_num)) (imul_nx (-68922557/10000000000) (68922557/10000000000) pt191.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1925368759/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1750701477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229127739/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9368607099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-613303019/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-136363927/2500000000) := imul_px (-613303019/10000000000) (-136363927/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (718866191/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1492128453/10000000000) := imul_nn (718866191/5000000000) (1492128453/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2138201259/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1612895199/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (206363287/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (350649301/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2517369/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1287433/8388608) := rpow_mid 18 (by norm_num) rp116 rp117 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (2069867475122717287/51200000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2900527/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2813/1024) (20015/1048576) (by norm_num) hx18
  have hc18r : (-1861033977/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156753663/10000000000) := cos_encl2 _ (2813/1024) (isub (-1861033977/2000000000) (-9156753663/10000000000) (imul_py (-4615901331/5000000000) (-4615060443/5000000000) pt192.1 hd18.1 (by norm_num)) (imul_px (-73367223/10000000000) (73367223/10000000000) pt192.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3666757739/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2009943699/5000000000) := sin_encl2 _ (2813/1024) (iadd (3666757739/10000000000) (2009943699/5000000000) (imul_nn (3842972463/10000000000) (1921836337/5000000000) pt192.2 hd18.1 (by norm_num)) (imul_nx (-44053681/2500000000) (44053681/2500000000) pt192.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1861033977/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156753663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3666757739/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2009943699/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-285620279/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1373942363/10000000000) := imul_px (-285620279/2000000000) (-1373942363/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (68773197/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (154237023/2500000000) := imul_nn (68773197/1250000000) (154237023/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (88762483/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (370369607/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (68784121/312500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1368857/4000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2429615/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2486157/16777216) := rpow_mid 19 (by norm_num) rp119 rp120 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (16868690911639143771/409600000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3653023/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7175/2048) (20577/1048576) (by norm_num) hx19
  have hc19r : (-2355496773/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9281257187/10000000000) := cos_encl2 _ (7175/2048) (isub (-2355496773/2500000000) (-9281257187/10000000000) (imul_py (-1870504507/2000000000) (-584420109/625000000) pt193.1 hd19.1 (by norm_num)) (imul_nx (-69464557/10000000000) (69464557/10000000000) pt193.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3723351147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1677803159/5000000000) := sin_encl2 _ (7175/2048) (iadd (-3723351147/10000000000) (-1677803159/5000000000) (imul_py (-1769909761/5000000000) (-3539137943/10000000000) pt193.2 hd19.1 (by norm_num)) (imul_nx (-1468253/80000000) (1468253/80000000) pt193.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2355496773/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9281257187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3723351147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1677803159/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-174526417/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1344077687/10000000000) := imul_px (-174526417/1250000000) (-1344077687/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-551750393/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-242973311/5000000000) := imul_px (-551750393/10000000000) (-242973311/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-42881967/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (126942587/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1649341479/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1468097939/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (293649/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1202413/8388608) := rpow_mid 20 (by norm_num) rp122 rp123 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (17162550195185417721/409600000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2202657/524288) (2223583/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8645/2048) (10463/524288) (by norm_num) hx20
  have hc20r : (-611599129/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4539911883/10000000000) := cos_encl2 _ (8645/2048) (isub (-611599129/1250000000) (-4539911883/10000000000) (imul_py (-943364419/2000000000) (-235794141/500000000) pt194.1 hd20.1 (by norm_num)) (imul_nx (-175970937/10000000000) (175970937/10000000000) pt194.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4455908923/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8721798597/10000000000) := sin_encl2 _ (8645/2048) (iadd (-4455908923/5000000000) (-8721798597/10000000000) (imul_py (-8817686167/10000000000) (-2203982569/2500000000) pt194.2 hd20.1 (by norm_num)) (imul_nx (-94131679/10000000000) (94131679/10000000000) pt194.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-611599129/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4539911883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4455908923/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8721798597/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-17533177/250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-635690967/10000000000) := imul_px (-17533177/250000000) (-635690967/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-159676159/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-244250053/2000000000) := imul_px (-159676159/1250000000) (-244250053/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-173429819/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-127920619/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (371932207/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1714945613/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1137583/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2329935/16777216) := rpow_mid 21 (by norm_num) rp125 rp126 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (17442069045712093649/409600000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1290937/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (2511/512) (5305/262144) (by norm_num) hx21
  have hc21r : (53383623/312500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2105975721/10000000000) := cos_encl2 _ (2511/512) (isub (53383623/312500000) (2105975721/10000000000) (imul_nn (1906930549/10000000000) (476830277/2500000000) pt195.1 hd21.1 (by norm_num)) (imul_nx (-198654613/10000000000) (198654613/10000000000) pt195.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9855019651/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305494149/312500000) := sin_encl2 _ (2511/512) (iadd (-9855019651/10000000000) (-305494149/312500000) (imul_py (-2454105313/2500000000) (-9814411167/10000000000) pt195.2 hd21.1 (by norm_num)) (imul_px (-38598399/10000000000) (38598399/10000000000) pt195.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (53383623/312500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2105975721/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9855019651/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-305494149/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (231660087/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (292467269/10000000000) := imul_nn (231660087/10000000000) (292467269/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-684307671/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-662851239/5000000000) := imul_px (-684307671/5000000000) (-662851239/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-231155693/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (3290933/200000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-199336627/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (77848627/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2206757/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2260701/16777216) := rpow_mid 22 (by norm_num) rp128 rp129 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (17708582215284389917/409600000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2923233/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11377/2048) (10721/524288) (by norm_num) hx22
  have hc22r : (1465475977/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1520213123/2000000000) := cos_encl2 _ (11377/2048) (isub (1465475977/2000000000) (1520213123/2000000000) (imul_nn (7463442379/10000000000) (7465003121/10000000000) pt196.1 hd22.1 (by norm_num)) (imul_nx (-68031247/5000000000) (68031247/5000000000) pt196.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3403250071/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6499809999/10000000000) := sin_encl2 _ (11377/2048) (iadd (-3403250071/5000000000) (-6499809999/10000000000) (imul_py (-3326925323/5000000000) (-1330491899/2000000000) pt196.2 hd22.1 (by norm_num)) (imul_px (-19081187/1250000000) (19081187/1250000000) pt196.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1465475977/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1520213123/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3403250071/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6499809999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (963792017/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1024230519/10000000000) := imul_nn (963792017/10000000000) (1024230519/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-229291047/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-427469647/5000000000) := imul_px (-229291047/2500000000) (-427469647/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-11999153/625000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (1188777169/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1913847323/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-465696159/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2143313/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2196469/16777216) := rpow_mid 23 (by norm_num) rp131 rp132 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (8981623181526346087/204800000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3227761/524288) (3249551/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12651/2048) (10895/524288) (by norm_num) hx23
  have hc23r : (9919816213/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965910489/10000000000) := cos_encl2 _ (12651/2048) (isub (9919816213/10000000000) (9965910489/10000000000) (imul_nn (9941789823/10000000000) (9943936879/10000000000) pt197.1 hd23.1 (by norm_num)) (imul_nx (-2197361/1000000000) (2197361/1000000000) pt197.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-316013061/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-850542709/10000000000) := sin_encl2 _ (12651/2048) (iadd (-316013061/2500000000) (-850542709/10000000000) (imul_py (-1057411633/10000000000) (-26429583/250000000) pt197.2 hd23.1 (by norm_num)) (imul_px (-206640611/10000000000) (206640611/10000000000) pt197.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9919816213/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9965910489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-316013061/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-850542709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (316817627/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (260946911/2000000000) := imul_nn (316817627/2500000000) (260946911/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-16548941/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-10865803/1000000000) := imul_px (-16548941/1000000000) (-10865803/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (53764203/500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (623377931/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2079336733/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-574354189/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1042139/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2136681/16777216) := rpow_mid 24 (by norm_num) rp134 rp135 h1 h2
  have hx24r : (18207070394057968729/409600000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (18207070394057968729/409600000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (491313/1048576) (535759/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1003/2048) (22223/1048576) (by norm_num) hx24
  have hc24r : (4361423391/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8924217887/10000000000) := cos_encl2 _ (1003/2048) (isub (4361423391/5000000000) (8924217887/10000000000) (imul_nn (4411270709/5000000000) (8824523251/10000000000) pt198.1 hd24.1 (by norm_num)) (imul_px (-24923659/2500000000) (24923659/2500000000) pt198.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4515939419/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222760251/2500000000) := sin_encl2 _ (1003/2048) (iadd (4515939419/10000000000) (1222760251/2500000000) (imul_nn (4702961991/10000000000) (4593768/9765625) pt198.2 hd24.1 (by norm_num)) (imul_px (-46755643/2500000000) (46755643/2500000000) pt198.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4361423391/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8924217887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4515939419/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1222760251/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1083662369/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1136553693/10000000000) := imul_nn (1083662369/10000000000) (1136553693/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (7012839/125000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (311451983/5000000000) := imul_nn (7012839/125000000) (311451983/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (2158946429/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3630065417/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1518309613/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (48549777/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2029183/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (65027/524288) := rpow_mid 25 (by norm_num) rp137 rp138 h1 h2
  have hx25r : (2305117450083063703/51200000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (2305117450083063703/51200000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (272399/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (543/512) (5617/262144) (by norm_num) hx25
  have hc25r : (469585001/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (507092761/1000000000) := cos_encl2 _ (543/512) (isub (469585001/1000000000) (507092761/1000000000) (imul_nn (2441414113/5000000000) (2441974697/5000000000) pt199.1 hd25.1 (by norm_num)) (imul_px (-23372277/1250000000) (23372277/1250000000) pt199.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8619574693/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4415438089/5000000000) := sin_encl2 _ (543/512) (iadd (8619574693/10000000000) (4415438089/5000000000) (imul_nn (1090527979/1250000000) (8726227039/10000000000) pt199.2 hd25.1 (by norm_num)) (imul_px (-104649139/10000000000) (104649139/10000000000) pt199.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (469585001/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (507092761/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8619574693/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4415438089/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (567957103/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (62894289/1000000000) := imul_nn (567957103/10000000000) (62894289/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (260631657/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1095286151/10000000000) := imul_nn (260631657/2500000000) (1095286151/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (681725883/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4259008307/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-95156597/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (142979491/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1977621/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (1014305/8388608) := rpow_mid 26 (by norm_num) rp201 rp202 h1 h2
  have hx26r : (18665635066319656473/409600000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (18665635066319656473/409600000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1664809/1048576) (1710295/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (103/64) (22743/1048576) (by norm_num) hx26
  have hc26r : (-602423811/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-33773511/2000000000) := cos_encl2 _ (103/64) (isub (-602423811/10000000000) (-33773511/2000000000) (imul_py (-96422761/2500000000) (-192800161/5000000000) pt200.1 hd26.1 (by norm_num)) (imul_px (-216732767/10000000000) (216732767/10000000000) pt200.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4990921767/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000924767/10000000000) := sin_encl2 _ (103/64) (iadd (4990921767/5000000000) (10000924767/10000000000) (imul_nn (2497552237/2500000000) (9992559353/10000000000) pt200.2 hd26.1 (by norm_num)) (imul_nx (-4182707/5000000000) (4182707/5000000000) pt200.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-602423811/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-33773511/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4990921767/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000924767/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-36420911/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1990533/1000000000) := imul_px (-36420911/5000000000) (-1990533/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (1176613771/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1209257603/10000000000) := imul_nn (1176613771/10000000000) (1209257603/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (265406171/1000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4239102977/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (350415393/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2353093531/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1490309641/10000000000) (-57020857/625000000) hM hS26 (by norm_num)
  have e2 := imul_nn (1960478307/2000000000) (16471654717/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (-473471843/2500000000) (-25876929/500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (3209097261/5000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (15756718571/5000000000) := iadd (3209097261/5000000000) (15756718571/5000000000) (iadd (4156040947/5000000000) (16015487861/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9280468467/2500000000) (29673720839/5000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-165451889/2000000000) (-120455291/5000000000) hM hI26 (by norm_num)
  have f3 := icmul (15295979023/5000000000) (15720348839/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (1480521693/2500000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (29582743077/10000000000) := isub (1480521693/2500000000) (29582743077/10000000000) (isub (747255689/200000000) (60174701123/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (83/128) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (19/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (6842457/10000000000) (12804227/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (4114270199/2500000000) (8464803221/5000000000) hT hi26 (by norm_num)
  have hY := iadd (16463923253/10000000000) (1059700931/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-254946377/2500000000) (-69603049/2500000000) hT hr26 (by norm_num)
  have v2 := imul_py (-425129627/10000000000) (-404460983/10000000000) hM hi26 (by norm_num)
  have hYI := isub (-24612981/400000000) (146717431/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2307128907/10000000000) (-1114501953/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962307128907/10000000000) (-1958539335727/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (20761680603/5000000000) (35/8) hT h2s (by norm_num)
  have g1 := imul_nx (3898537179/10000000000) (714690133/500000000) hw hr26 (by norm_num)
  have g2 := imul_nn (4885695861/10000000000) (2645251007/5000000000) hwi hi26 (by norm_num)
  have hZ := iadd (109802913/125000000) (9792152337/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-79670743/2500000000) (-4132681/500000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-118646740753/5000000000) (-115222217673/5000000000) hw hi26 (by norm_num)
  have hZI := isub (115062876187/5000000000) (118605413943/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-2031258333/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (5836061431/2500000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1317262119/2000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (3831337057/1250000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_zero
  have hdI : (1317262119/2000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (83/128) (21/32) (14) (1014305/8388608) (0) (1317262119/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (85/128)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-43/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2647019/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp204 rp205 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (2474882008185959487/256000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3548257/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1735/512) (5023/1048576) (by norm_num) hx2
  have hc2r : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9684481957/10000000000) := cos_encl2 _ (1735/512) (isub (-9708024793/10000000000) (-9684481957/10000000000) (imul_py (-9696309001/10000000000) (-9696197749/10000000000) pt203.1 hd2.1 (by norm_num)) (imul_nx (-732237/625000000) (732237/625000000) pt203.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199626471/5000000000) := sin_encl2 _ (1735/512) (iadd (-2492177583/10000000000) (-1199626471/5000000000) (imul_py (-1222864647/5000000000) (-2445701231/10000000000) pt203.2 hd2.1 (by norm_num)) (imul_nx (-46448289/10000000000) (46448289/10000000000) pt203.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9684481957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1199626471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-769998851/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6111862121/10000000000) := imul_px (-769998851/1250000000) (-6111862121/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-790675309/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-757082477/5000000000) := imul_px (-790675309/5000000000) (-757082477/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (480001149/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3888137879/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-790675309/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-757082477/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4044375/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp207 rp208 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (3922595176686159049/256000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2890153/1048576) (2905687/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1415/512) (7767/1048576) (by norm_num) hx3
  have hc3r : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4633375933/5000000000) := cos_encl2 _ (1415/512) (isub (-9321670229/10000000000) (-4633375933/5000000000) (imul_py (-1858867707/2000000000) (-232352089/250000000) pt206.1 hd3.1 (by norm_num)) (imul_px (-13665847/5000000000) (13665847/5000000000) pt206.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879366307/5000000000) := sin_encl2 _ (1415/512) (iadd (3620941553/10000000000) (1879366307/5000000000) (imul_nn (368978647/1000000000) (3689887697/10000000000) pt206.2 hd3.1 (by norm_num)) (imul_nx (-68844917/10000000000) (68844917/10000000000) pt206.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4633375933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1879366307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4532972027/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4467751929/10000000000) := imul_px (-4532972027/10000000000) (-4467751929/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1745753943/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (456952171/2500000000) := imul_nn (1745753943/10000000000) (456952171/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-138592567/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-11592281/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6576133/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (31364373/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (835265/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp210 rp211 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (4949764016375239539/256000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (528273/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1013/2048) (9617/1048576) (by norm_num) hx4
  have hc4r : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1768997363/2000000000) := cos_encl2 _ (1013/2048) (isub (8757541623/10000000000) (1768997363/2000000000) (imul_nn (2200269783/2500000000) (4400724653/5000000000) pt209.1 hd4.1 (by norm_num)) (imul_px (-43537509/10000000000) (43537509/10000000000) pt209.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2413886523/5000000000) := sin_encl2 _ (1013/2048) (iadd (933225731/2000000000) (2413886523/5000000000) (imul_nn (296678189/625000000) (4747050677/10000000000) pt209.2 hd4.1 (by norm_num)) (imul_px (-80722369/10000000000) (80722369/10000000000) pt209.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1768997363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2413886523/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3488000871/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1780596499/5000000000) := imul_nn (3488000871/10000000000) (1780596499/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (929225433/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (971885653/5000000000) := imul_nn (929225433/5000000000) (971885653/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (698759509/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (745394737/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2022854191/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (564353759/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5761823/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp213 rp214 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (11492996132685245547/512000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3794899/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3695/1024) (11219/1048576) (by norm_num) hx5
  have hc5r : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776288363/2000000000) := cos_encl2 _ (3695/1024) (isub (-8978254131/10000000000) (-1776288363/2000000000) (imul_py (-8930103541/10000000000) (-1785918481/2000000000) pt212.1 hd5.1 (by norm_num)) (imul_nx (-4815059/1000000000) (4815059/1000000000) pt212.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2202278991/5000000000) := sin_encl2 _ (3695/1024) (iadd (-459590679/1000000000) (-2202278991/5000000000) (imul_py (-4500361181/10000000000) (-4500103591/10000000000) pt212.2 hd5.1 (by norm_num)) (imul_nx (-95545609/10000000000) (95545609/10000000000) pt212.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776288363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2202278991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1561215987/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3050166113/10000000000) := imul_px (-1561215987/5000000000) (-3050166113/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1598351539/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-378165893/2500000000) := imul_px (-1598351539/10000000000) (-378165893/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-163696969/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-13717433/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (106125663/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (93093933/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5104799/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp216 rp217 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (12794954369750871061/512000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201211/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (1575/256) (389/32768) (by norm_num) hx6
  have hc6r : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2482503211/2500000000) := cos_encl2 _ (1575/256) (isub (1237292187/1250000000) (2482503211/2500000000) (imul_nn (9913825859/10000000000) (9914524481/10000000000) pt215.1 hd6.1 (by norm_num)) (imul_nx (-15488363/10000000000) (15488363/10000000000) pt215.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186894921/10000000000) := sin_encl2 _ (1575/256) (iadd (-711192099/5000000000) (-1186894921/10000000000) (imul_py (-1304685527/10000000000) (-163074199/1250000000) pt215.2 hd6.1 (by norm_num)) (imul_px (-117698671/10000000000) (117698671/10000000000) pt215.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2482503211/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186894921/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3011764487/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1531998307/5000000000) := imul_nn (3011764487/10000000000) (1531998307/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-438889701/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-180568099/5000000000) := imul_px (-438889701/10000000000) (-180568099/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2684370549/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2995409449/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-14387049/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (191807633/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2304049/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp219 rp220 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (13895744374397320439/512000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104487/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4137/2048) (13657/1048576) (by norm_num) hx7
  have hc7r : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224969891/10000000000) := cos_encl2 _ (4137/2048) (isub (-1114995143/2500000000) (-4224969891/10000000000) (imul_py (-4342659397/10000000000) (-2171145533/5000000000) pt218.1 hd7.1 (by norm_num)) (imul_px (-4692847/400000000) (4692847/400000000) pt218.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (906440733/1000000000) := sin_encl2 _ (4137/2048) (iadd (4475261427/5000000000) (906440733/1000000000) (imul_nn (2251770771/2500000000) (90078471/100000000) pt218.2 hd7.1 (by norm_num)) (imul_nx (-5656023/1000000000) (5656023/1000000000) pt218.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4224969891/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (906440733/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1243762963/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1160447317/10000000000) := imul_px (-1243762963/10000000000) (-1160447317/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1229193403/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2527807899/10000000000) := imul_nn (1229193403/5000000000) (2527807899/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (720303793/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (458740533/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2443999757/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (582284633/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1054269/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp222 rp223 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (14849292049129032041/512000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057359/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7953/2048) (14577/1048576) (by norm_num) hx8
  have hc8r : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-454908243/625000000) := cos_encl2 _ (7953/2048) (isub (-1493413979/2000000000) (-454908243/625000000) (imul_py (-3686578561/5000000000) (-7372444661/10000000000) pt221.1 hd8.1 (by norm_num)) (imul_nx (-93912773/10000000000) (93912773/10000000000) pt221.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1663082747/2500000000) := sin_encl2 _ (7953/2048) (iadd (-1714495689/2500000000) (-1663082747/2500000000) (imul_py (-337774163/500000000) (-1688707621/2500000000) pt221.2 hd8.1 (by norm_num)) (imul_nx (-12812437/1250000000) (12812437/1250000000) pt221.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-454908243/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1663082747/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-953822781/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-914756123/5000000000) := imul_px (-953822781/5000000000) (-914756123/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1752039361/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-418028017/2500000000) := imul_px (-1752039361/10000000000) (-418028017/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-58379747/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2724943/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (172990099/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1239311097/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1949903/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp225 rp226 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (3922595176687815761/128000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5779965/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11319/2048) (15363/1048576) (by norm_num) hx9
  have hc9r : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7374141259/10000000000) := cos_encl2 _ (11319/2048) (isub (1793067397/2500000000) (7374141259/10000000000) (imul_nn (1818203771/2500000000) (7273595763/10000000000) pt224.1 hd9.1 (by norm_num)) (imul_nx (-12568187/1250000000) (12568187/1250000000) pt224.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377630637/5000000000) := sin_encl2 _ (11319/2048) (iadd (-6969133083/10000000000) (-3377630637/5000000000) (imul_py (-343128273/500000000) (-6861828897/10000000000) pt224.2 hd9.1 (by norm_num)) (imul_px (-106567623/10000000000) (106567623/10000000000) pt224.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7374141259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377630637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (166716933/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (348754723/2000000000) := imul_nn (166716933/1000000000) (348754723/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1648000759/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-785118593/5000000000) := imul_px (-1648000759/10000000000) (-785118593/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (600065677/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1749223501/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-956040363/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-330926089/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1818139/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp228 rp229 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (1644276014906379851/51200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (45779/65536) (47789/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (731/1024) (1005/65536) (by norm_num) hx10
  have hc10r : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (47867267/62500000) := cos_encl2 _ (731/1024) (isub (7457057513/10000000000) (47867267/62500000) (imul_nn (7557465751/10000000000) (3779177241/5000000000) pt227.1 hd10.1 (by norm_num)) (imul_px (-50204119/5000000000) (50204119/5000000000) pt227.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3331762083/5000000000) := sin_encl2 _ (731/1024) (iadd (1607734573/2500000000) (3331762083/5000000000) (imul_nn (3273423143/5000000000) (1636904043/2500000000) pt227.2 hd10.1 (by norm_num)) (imul_px (-57953997/5000000000) (57953997/5000000000) pt227.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (47867267/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3331762083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (202029453/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (422521611/2500000000) := imul_nn (202029453/1250000000) (422521611/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (139383551/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (183807951/1250000000) := imul_nn (139383551/1000000000) (183807951/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1408183489/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (687861989/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (437795147/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1139537519/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3413263/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp231 rp232 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (8561685071523238097/256000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126633/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2093/1024) (16599/1048576) (by norm_num) hx11
  have hc11r : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415435591/10000000000) := cos_encl2 _ (2093/1024) (isub (-587228109/1250000000) (-4415435591/10000000000) (imul_py (-4450113/9765625) (-4556344751/10000000000) pt230.1 hd11.1 (by norm_num)) (imul_px (-3522729/250000000) (3522729/250000000) pt230.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1794702707/2000000000) := sin_encl2 _ (2093/1024) (iadd (8828125919/10000000000) (1794702707/2000000000) (imul_nn (8900262077/10000000000) (8901377377/10000000000) pt230.2 hd11.1 (by norm_num)) (imul_nx (-36068079/5000000000) (36068079/5000000000) pt230.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415435591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1794702707/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-97383001/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-5614401/62500000) := imul_px (-97383001/1000000000) (-5614401/62500000) hp11 hc11 (by norm_num)
  have hi11 : (898024903/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (465038449/2500000000) := imul_nn (898024903/5000000000) (465038449/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (230317121/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (508201157/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2233844953/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (599938263/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3221631/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp234 rp235 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (17744718386129416883/512000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3433959/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6673/2048) (17383/1048576) (by norm_num) hx12
  have hc12r : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911304919/10000000000) := cos_encl2 _ (6673/2048) (isub (-9951276989/10000000000) (-9911304919/10000000000) (imul_py (-9931973333/10000000000) (-397224343/400000000) pt233.1 hd12.1 (by norm_num)) (imul_nx (-2412957/1250000000) (2412957/1250000000) pt233.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499812083/5000000000) := sin_encl2 _ (6673/2048) (iadd (-1329083133/10000000000) (-499812083/5000000000) (imul_py (-1164433653/10000000000) (-582136823/5000000000) pt233.2 hd12.1 (by norm_num)) (imul_nx (-4116237/250000000) (4116237/250000000) pt233.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9911304919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-499812083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1948347401/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-951605057/5000000000) := imul_px (-1948347401/10000000000) (-951605057/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-52043887/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-95976001/5000000000) := imul_px (-52043887/2000000000) (-95976001/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-105810433/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (637795671/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (986812759/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2807739313/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1527431/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp237 rp238 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (18316303361626137459/512000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1142443/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (35/8) (4437/262144) (by norm_num) hx13
  have hc13r : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-315005419/1000000000) := cos_encl2 _ (35/8) (isub (-346995979/1000000000) (-315005419/1000000000) (imul_py (-3310244073/10000000000) (-3309769907/10000000000) pt236.1 hd13.1 (by norm_num)) (imul_nx (-159715717/10000000000) (159715717/10000000000) pt236.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4689420847/5000000000) := sin_encl2 _ (35/8) (iadd (-9492250493/10000000000) (-4689420847/5000000000) (imul_py (-2359055481/2500000000) (-9434870263/10000000000) pt236.2 hd13.1 (by norm_num)) (imul_nx (-56028569/10000000000) (56028569/10000000000) pt236.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-315005419/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4689420847/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-644613517/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-286787177/5000000000) := imul_px (-644613517/10000000000) (-286787177/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-440843219/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-426934169/2500000000) := imul_px (-440843219/2500000000) (-426934169/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-15008479/200000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (64221317/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (105126321/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1100002637/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (727041/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2968751/16777216) := rpow_mid 14 (by norm_num) rp240 rp241 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (235568854884698239/6400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2826805/524288) (2845131/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5539/1024) (9163/524288) (by norm_num) hx14
  have hc14r : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65516301/100000000) := cos_encl2 _ (5539/1024) (isub (6282585207/10000000000) (65516301/100000000) (imul_nn (3208308797/5000000000) (6417597713/10000000000) pt239.1 hd14.1 (by norm_num)) (imul_nx (-134032387/10000000000) (134032387/10000000000) pt239.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7555725453/10000000000) := sin_encl2 _ (5539/1024) (iadd (-7781217867/10000000000) (-7555725453/10000000000) (imul_py (-7669057283/10000000000) (-7667886037/10000000000) pt239.2 hd14.1 (by norm_num)) (imul_px (-14020073/1250000000) (14020073/1250000000) pt239.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (65516301/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7555725453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (272255959/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1159319783/10000000000) := imul_nn (272255959/2500000000) (1159319783/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1376896997/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-130971007/1000000000) := imul_px (-1376896997/10000000000) (-130971007/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (169299943/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (12235411/100000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-233328871/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-209707433/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2777931/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1418667/8388608) := rpow_mid 15 (by norm_num) rp243 rp244 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (19338186486064176211/512000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74217/1048576) (112151/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (91/1024) (18967/1048576) (by norm_num) hx15
  have hc15r : (4971428079/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988296273/5000000000) := cos_encl2 _ (91/1024) (isub (4971428079/5000000000) (4988296273/5000000000) (imul_nn (9958909609/10000000000) (1992107819/2000000000) pt242.1 hd15.1 (by norm_num)) (imul_px (-16053451/10000000000) (16053451/10000000000) pt242.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (707187823/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1067672267/10000000000) := sin_encl2 _ (91/1024) (iadd (707187823/10000000000) (1067672267/10000000000) (imul_nn (887357449/10000000000) (887502641/10000000000) pt242.2 hd15.1 (by norm_num)) (imul_px (-90084813/5000000000) (90084813/5000000000) pt242.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4971428079/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4988296273/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (707187823/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1067672267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (411578541/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (52725757/312500000) := imul_nn (411578541/2500000000) (52725757/312500000) hp15 hc15 (by norm_num)
  have hi15 : (23418891/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (180562903/10000000000) := imul_nn (23418891/2000000000) (180562903/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (39698281/200000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (727691331/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-10495499/100000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-2914453/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1330695/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 16 (by norm_num) rp246 rp247 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (9899528032753785361/256000000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (509039/524288) (528273/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1013/1024) (9617/524288) (by norm_num) hx16
  have hc16r : (2669450293/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1129275849/2000000000) := cos_encl2 _ (1013/1024) (isub (2669450293/5000000000) (1129275849/2000000000) (imul_nn (85815279/156250000) (219724079/400000000) pt245.1 hd16.1 (by norm_num)) (imul_px (-15327727/1000000000) (15327727/1000000000) pt245.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (412700979/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264279531/312500000) := sin_encl2 _ (1013/1024) (iadd (412700979/500000000) (264279531/312500000) (imul_nn (1670955879/2000000000) (8356185177/10000000000) pt245.2 hd16.1 (by norm_num)) (imul_px (-20151963/2000000000) (20151963/2000000000) pt245.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2669450293/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1129275849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (412700979/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (264279531/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (211729059/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (915306779/10000000000) := imul_nn (211729059/2500000000) (915306779/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (327336269/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (685456887/5000000000) := imul_nn (327336269/2500000000) (685456887/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1415915143/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3826072103/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (32474397/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (335442311/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2556375/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1306797/8388608) := rpow_mid 17 (by norm_num) rp249 rp250 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (5057994122474681479/128000000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1904313/1048576) (1943879/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1879/1024) (19783/1048576) (by norm_num) hx17
  have hc17r : (-2793150259/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214222013/5000000000) := cos_encl2 _ (1879/1024) (isub (-2793150259/10000000000) (-1214222013/5000000000) (imul_py (-261102949/1000000000) (-522112959/2000000000) pt248.1 hd17.1 (by norm_num)) (imul_px (-182120769/10000000000) (182120769/10000000000) pt248.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9602130517/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9702370693/10000000000) := sin_encl2 _ (1879/1024) (iadd (9602130517/10000000000) (9702370693/10000000000) (imul_nn (9651391607/10000000000) (9653109603/10000000000) pt248.2 hd17.1 (by norm_num)) (imul_nx (-4926109/1000000000) (4926109/1000000000) pt248.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2793150259/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214222013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9602130517/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9702370693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-435123489/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-74005289/2000000000) := imul_px (-435123489/10000000000) (-74005289/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1463094139/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (151145803/1000000000) := imul_nn (1463094139/10000000000) (151145803/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2396706797/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1728022829/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (344577863/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1426613637/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-237603139/2000000000) (-805143689/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (12014797459/5000000000) (39832334469/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-7397099313/10000000000) (-1258089913/2000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1544447991/1000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (6547348243/2000000000) := iadd (1544447991/1000000000) (6547348243/2000000000) (iadd (22841579223/10000000000) (1951359539/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (33427506323/10000000000) (48247949907/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-245199219/2500000000) (-578783129/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (24872600363/10000000000) (2569478651/1000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (4155751471/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (1217807321/500000000) := isub (4155751471/5000000000) (1217807321/500000000) (isub (8501572363/2500000000) (49228746783/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (85/128) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (62152879/5000000000) (1495737/100000000) hM hr17 (by norm_num)
  have u2 := imul_nn (20406162591/10000000000) (844025323/400000000) hT hi17 (by norm_num)
  have hY := iadd (20530468349/10000000000) (850008271/400000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6074519373/10000000000) (-1290214279/2500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-259781849/5000000000) (-491508187/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-2791505593/5000000000) (-2320646709/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-570678711/2500000000) (-2204589843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1951224138737/10000000000) (-973733386993/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21792602539/5000000000) (11451931/2500000) hT h2s (by norm_num)
  have g1 := imul_nx (72061420713/10000000000) (84902345507/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (6376925809/10000000000) (1730911307/2500000000) hwi hi17 (by norm_num)
  have hZ := iadd (39219173261/5000000000) (18365198147/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-199320167/1000000000) (-201595981/1250000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-294919339283/10000000000) (-284932722291/10000000000) hw hi17 (by norm_num)
  have hZI := isub (282939520621/10000000000) (58661314287/2000000000) g3 g4 (by norm_num)
  have hPR2 : (260193911/500000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (22921634447/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2403821617/2000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (7146357331/2500000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (260193911/500000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2403821617/2000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (21/32) (85/128) (28591/2048) (1306797/8388608) (260193911/500000000) (2403821617/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (85/128) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-43/128) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10588081/16777216) := rpow_mid 2 (by norm_num) rp251 rp252 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (2474882008185959487/256000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3548257/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1735/512) (5023/1048576) (by norm_num) hx2
  have hc2r : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9684481957/10000000000) := cos_encl2 _ (1735/512) (isub (-9708024793/10000000000) (-9684481957/10000000000) (imul_py (-9696309001/10000000000) (-9696197749/10000000000) pt203.1 hd2.1 (by norm_num)) (imul_nx (-732237/625000000) (732237/625000000) pt203.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199626471/5000000000) := sin_encl2 _ (1735/512) (iadd (-2492177583/10000000000) (-1199626471/5000000000) (imul_py (-1222864647/5000000000) (-2445701231/10000000000) pt203.2 hd2.1 (by norm_num)) (imul_nx (-46448289/10000000000) (46448289/10000000000) pt203.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9684481957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1199626471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-382920179/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1215770991/2000000000) := imul_px (-382920179/625000000) (-1215770991/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-15728103/100000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-376496923/2500000000) := imul_px (-15728103/100000000) (-376496923/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (242079821/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (784229009/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-15728103/100000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-376496923/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8088755/16777216) := rpow_mid 3 (by norm_num) rp253 rp254 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (3922595176686159049/256000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2890153/1048576) (2905687/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1415/512) (7767/1048576) (by norm_num) hx3
  have hc3r : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4633375933/5000000000) := cos_encl2 _ (1415/512) (isub (-9321670229/10000000000) (-4633375933/5000000000) (imul_py (-1858867707/2000000000) (-232352089/250000000) pt206.1 hd3.1 (by norm_num)) (imul_px (-13665847/5000000000) (13665847/5000000000) pt206.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879366307/5000000000) := sin_encl2 _ (1415/512) (iadd (3620941553/10000000000) (1879366307/5000000000) (imul_nn (368978647/1000000000) (3689887697/10000000000) pt206.2 hd3.1 (by norm_num)) (imul_nx (-68844917/10000000000) (68844917/10000000000) pt206.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4633375933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1879366307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2247116169/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4429569669/10000000000) := imul_px (-2247116169/5000000000) (-4429569669/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1730834397/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (226523483/1250000000) := imul_nn (1730834397/10000000000) (226523483/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-310477601/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-31776539/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (158024097/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (76550043/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6682125/16777216) := rpow_mid 4 (by norm_num) rp255 rp256 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (4949764016375239539/256000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (528273/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1013/2048) (9617/1048576) (by norm_num) hx4
  have hc4r : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1768997363/2000000000) := cos_encl2 _ (1013/2048) (isub (8757541623/10000000000) (1768997363/2000000000) (imul_nn (2200269783/2500000000) (4400724653/5000000000) pt209.1 hd4.1 (by norm_num)) (imul_px (-43537509/10000000000) (43537509/10000000000) pt209.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2413886523/5000000000) := sin_encl2 _ (1013/2048) (iadd (933225731/2000000000) (2413886523/5000000000) (imul_nn (296678189/625000000) (4747050677/10000000000) pt209.2 hd4.1 (by norm_num)) (imul_px (-80722369/10000000000) (80722369/10000000000) pt209.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1768997363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2413886523/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3450428019/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (70456633/200000000) := imul_nn (3450428019/10000000000) (70456633/200000000) hp4 hc4 (by norm_num)
  have hi4 : (229803947/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (384566581/2000000000) := imul_nn (229803947/1250000000) (384566581/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2829472817/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1507203513/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1996455673/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2229033077/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1440457/4194304) := rpow_mid 5 (by norm_num) rp257 rp258 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (11492996132685245547/512000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3794899/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3695/1024) (11219/1048576) (by norm_num) hx5
  have hc5r : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776288363/2000000000) := cos_encl2 _ (3695/1024) (isub (-8978254131/10000000000) (-1776288363/2000000000) (imul_py (-8930103541/10000000000) (-1785918481/2000000000) pt212.1 hd5.1 (by norm_num)) (imul_nx (-4815059/1000000000) (4815059/1000000000) pt212.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2202278991/5000000000) := sin_encl2 _ (3695/1024) (iadd (-459590679/1000000000) (-2202278991/5000000000) (imul_py (-4500361181/10000000000) (-4500103591/10000000000) pt212.2 hd5.1 (by norm_num)) (imul_nx (-95545609/10000000000) (95545609/10000000000) pt212.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776288363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2202278991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-154170859/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-753013569/2500000000) := imul_px (-154170859/500000000) (-753013569/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-789190067/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-298752567/2000000000) := imul_px (-789190067/5000000000) (-298752567/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-253944363/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9411/40000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (418075539/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (367635121/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1276201/4194304) := rpow_mid 6 (by norm_num) rp259 rp260 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (12794954369750871061/512000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201211/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (1575/256) (389/32768) (by norm_num) hx6
  have hc6r : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2482503211/2500000000) := cos_encl2 _ (1575/256) (isub (1237292187/1250000000) (2482503211/2500000000) (imul_nn (9913825859/10000000000) (9914524481/10000000000) pt215.1 hd6.1 (by norm_num)) (imul_nx (-15488363/10000000000) (15488363/10000000000) pt215.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186894921/10000000000) := sin_encl2 _ (1575/256) (iadd (-711192099/5000000000) (-1186894921/10000000000) (imul_py (-1304685527/10000000000) (-163074199/1250000000) pt215.2 hd6.1 (by norm_num)) (imul_px (-117698671/10000000000) (117698671/10000000000) pt215.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2482503211/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186894921/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2969899017/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3021405297/10000000000) := imul_nn (2969899017/10000000000) (3021405297/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-216394441/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-89029043/2500000000) := imul_px (-216394441/5000000000) (-89029043/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1357977327/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3023758047/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-14713343/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (37915407/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4608103/16777216) := rpow_mid 7 (by norm_num) rp261 rp262 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (13895744374397320439/512000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104487/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4137/2048) (13657/1048576) (by norm_num) hx7
  have hc7r : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224969891/10000000000) := cos_encl2 _ (4137/2048) (isub (-1114995143/2500000000) (-4224969891/10000000000) (imul_py (-4342659397/10000000000) (-2171145533/5000000000) pt218.1 hd7.1 (by norm_num)) (imul_px (-4692847/400000000) (4692847/400000000) pt218.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (906440733/1000000000) := sin_encl2 _ (4137/2048) (iadd (4475261427/5000000000) (906440733/1000000000) (imul_nn (2251770771/2500000000) (90078471/100000000) pt218.2 hd7.1 (by norm_num)) (imul_nx (-5656023/1000000000) (5656023/1000000000) pt218.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4224969891/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (906440733/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1224997631/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1142939239/10000000000) := imul_px (-1224997631/10000000000) (-1142939239/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2421296257/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2489669479/10000000000) := imul_nn (2421296257/10000000000) (2489669479/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1490957023/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (235102351/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1203291457/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2868823549/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4217081/16777216) := rpow_mid 8 (by norm_num) rp263 rp264 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (14849292049129032041/512000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057359/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7953/2048) (14577/1048576) (by norm_num) hx8
  have hc8r : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-454908243/625000000) := cos_encl2 _ (7953/2048) (isub (-1493413979/2000000000) (-454908243/625000000) (imul_py (-3686578561/5000000000) (-7372444661/10000000000) pt221.1 hd8.1 (by norm_num)) (imul_nx (-93912773/10000000000) (93912773/10000000000) pt221.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1663082747/2500000000) := sin_encl2 _ (7953/2048) (iadd (-1714495689/2500000000) (-1663082747/2500000000) (imul_py (-337774163/500000000) (-1688707621/2500000000) pt221.2 hd8.1 (by norm_num)) (imul_nx (-12812437/1250000000) (12812437/1250000000) pt221.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-454908243/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1663082747/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-23461311/125000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-450007759/2500000000) := imul_px (-23461311/125000000) (-450007759/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-172380619/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1645167243/10000000000) := imul_px (-172380619/1000000000) (-1645167243/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-385947857/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (20196943/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (170694181/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (611828153/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3899811/16777216) := rpow_mid 9 (by norm_num) rp265 rp266 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (3922595176687815761/128000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5779965/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11319/2048) (15363/1048576) (by norm_num) hx9
  have hc9r : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7374141259/10000000000) := cos_encl2 _ (11319/2048) (isub (1793067397/2500000000) (7374141259/10000000000) (imul_nn (1818203771/2500000000) (7273595763/10000000000) pt224.1 hd9.1 (by norm_num)) (imul_nx (-12568187/1250000000) (12568187/1250000000) pt224.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377630637/5000000000) := sin_encl2 _ (11319/2048) (iadd (-6969133083/10000000000) (-3377630637/5000000000) (imul_py (-343128273/500000000) (-6861828897/10000000000) pt224.2 hd9.1 (by norm_num)) (imul_px (-106567623/10000000000) (106567623/10000000000) pt224.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7374141259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377630637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (819397417/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1714095903/10000000000) := imul_nn (819397417/5000000000) (1714095903/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-404988257/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1543512433/10000000000) := imul_px (-404988257/2500000000) (-1543512433/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1252846977/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (71795347/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-58573519/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-319856127/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3636283/16777216) := rpow_mid 10 (by norm_num) rp267 rp268 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (1644276014906379851/51200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (45779/65536) (47789/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (731/1024) (1005/65536) (by norm_num) hx10
  have hc10r : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (47867267/62500000) := cos_encl2 _ (731/1024) (isub (7457057513/10000000000) (47867267/62500000) (imul_nn (7557465751/10000000000) (3779177241/5000000000) pt227.1 hd10.1 (by norm_num)) (imul_px (-50204119/5000000000) (50204119/5000000000) pt227.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3331762083/5000000000) := sin_encl2 _ (731/1024) (iadd (1607734573/2500000000) (3331762083/5000000000) (imul_nn (3273423143/5000000000) (1636904043/2500000000) pt227.2 hd10.1 (by norm_num)) (imul_px (-57953997/5000000000) (57953997/5000000000) pt227.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (47867267/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3331762083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (793710591/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (207494413/1250000000) := imul_nn (793710591/5000000000) (207494413/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (342246511/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (72212397/500000000) := imul_nn (342246511/2500000000) (72212397/500000000) hp10 hs10 (by norm_num)
  have hS10 : (2840268159/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3454838979/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (21590487/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1124391813/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (853317/4194304) := rpow_mid 11 (by norm_num) rp269 rp270 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (8561685071523238097/256000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126633/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2093/1024) (16599/1048576) (by norm_num) hx11
  have hc11r : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415435591/10000000000) := cos_encl2 _ (2093/1024) (isub (-587228109/1250000000) (-4415435591/10000000000) (imul_py (-4450113/9765625) (-4556344751/10000000000) pt230.1 hd11.1 (by norm_num)) (imul_px (-3522729/250000000) (3522729/250000000) pt230.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1794702707/2000000000) := sin_encl2 _ (2093/1024) (iadd (8828125919/10000000000) (1794702707/2000000000) (imul_nn (8900262077/10000000000) (8901377377/10000000000) pt230.2 hd11.1 (by norm_num)) (imul_nx (-36068079/5000000000) (36068079/5000000000) pt230.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415435591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1794702707/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-955756623/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-881632467/10000000000) := imul_px (-955756623/10000000000) (-881632467/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (881358393/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1825631059/10000000000) := imul_nn (881358393/5000000000) (1825631059/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (117781971/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (160825407/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1097263263/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (368752859/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (805409/4194304) := rpow_mid 12 (by norm_num) rp271 rp272 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (17744718386129416883/512000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3433959/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6673/2048) (17383/1048576) (by norm_num) hx12
  have hc12r : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911304919/10000000000) := cos_encl2 _ (6673/2048) (isub (-9951276989/10000000000) (-9911304919/10000000000) (imul_py (-9931973333/10000000000) (-397224343/400000000) pt233.1 hd12.1 (by norm_num)) (imul_nx (-2412957/1250000000) (2412957/1250000000) pt233.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499812083/5000000000) := sin_encl2 _ (6673/2048) (iadd (-1329083133/10000000000) (-499812083/5000000000) (imul_py (-1164433653/10000000000) (-582136823/5000000000) pt233.2 hd12.1 (by norm_num)) (imul_nx (-4116237/250000000) (4116237/250000000) pt233.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9911304919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-499812083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-477722171/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1866618451/10000000000) := imul_px (-477722171/2500000000) (-1866618451/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-63804121/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-188261477/10000000000) := imul_px (-63804121/2500000000) (-188261477/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-6594287/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (706588061/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (969655021/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (552352279/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3054867/16777216) := rpow_mid 13 (by norm_num) rp273 rp274 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (18316303361626137459/512000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1142443/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (35/8) (4437/262144) (by norm_num) hx13
  have hc13r : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-315005419/1000000000) := cos_encl2 _ (35/8) (isub (-346995979/1000000000) (-315005419/1000000000) (imul_py (-3310244073/10000000000) (-3309769907/10000000000) pt236.1 hd13.1 (by norm_num)) (imul_nx (-159715717/10000000000) (159715717/10000000000) pt236.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4689420847/5000000000) := sin_encl2 _ (35/8) (iadd (-9492250493/10000000000) (-4689420847/5000000000) (imul_py (-2359055481/2500000000) (-9434870263/10000000000) pt236.2 hd13.1 (by norm_num)) (imul_nx (-56028569/10000000000) (56028569/10000000000) pt236.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-315005419/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4689420847/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-631825069/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-281097457/5000000000) := imul_px (-631825069/10000000000) (-281097457/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-172838943/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-836927999/5000000000) := imul_px (-172838943/1000000000) (-836927999/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-658202217/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (144393147/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (52730153/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1087905397/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2908169/16777216) := rpow_mid 14 (by norm_num) rp275 rp276 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (235568854884698239/6400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2826805/524288) (2845131/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5539/1024) (9163/524288) (by norm_num) hx14
  have hc14r : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65516301/100000000) := cos_encl2 _ (5539/1024) (isub (6282585207/10000000000) (65516301/100000000) (imul_nn (3208308797/5000000000) (6417597713/10000000000) pt239.1 hd14.1 (by norm_num)) (imul_nx (-134032387/10000000000) (134032387/10000000000) pt239.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7555725453/10000000000) := sin_encl2 _ (5539/1024) (iadd (-7781217867/10000000000) (-7555725453/10000000000) (imul_py (-7669057283/10000000000) (-7667886037/10000000000) pt239.2 hd14.1 (by norm_num)) (imul_px (-14020073/1250000000) (14020073/1250000000) pt239.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (65516301/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7555725453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (66675029/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1135662053/10000000000) := imul_nn (66675029/625000000) (1135662053/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-42149977/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-160372903/1250000000) := imul_px (-42149977/312500000) (-160372903/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (408598247/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1600069/12500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-284469663/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-195077827/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (173621/1048576) := rpow_mid 15 (by norm_num) rp277 rp278 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (19338186486064176211/512000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74217/1048576) (112151/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (91/1024) (18967/1048576) (by norm_num) hx15
  have hc15r : (4971428079/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988296273/5000000000) := cos_encl2 _ (91/1024) (isub (4971428079/5000000000) (4988296273/5000000000) (imul_nn (9958909609/10000000000) (1992107819/2000000000) pt242.1 hd15.1 (by norm_num)) (imul_px (-16053451/10000000000) (16053451/10000000000) pt242.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (707187823/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1067672267/10000000000) := sin_encl2 _ (91/1024) (iadd (707187823/10000000000) (1067672267/10000000000) (imul_nn (887357449/10000000000) (887502641/10000000000) pt242.2 hd15.1 (by norm_num)) (imul_px (-90084813/5000000000) (90084813/5000000000) pt242.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4971428079/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4988296273/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (707187823/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1067672267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1611849161/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1651903129/10000000000) := imul_nn (1611849161/10000000000) (1651903129/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (28660781/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (4419573/250000000) := imul_nn (28660781/2500000000) (4419573/250000000) hp15 hs15 (by norm_num)
  have hS15 : (126277963/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2931958329/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-127904441/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-18294907/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1302181/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 16 (by norm_num) rp279 rp280 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (9899528032753785361/256000000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (509039/524288) (528273/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1013/1024) (9617/524288) (by norm_num) hx16
  have hc16r : (2669450293/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1129275849/2000000000) := cos_encl2 _ (1013/1024) (isub (2669450293/5000000000) (1129275849/2000000000) (imul_nn (85815279/156250000) (219724079/400000000) pt245.1 hd16.1 (by norm_num)) (imul_px (-15327727/1000000000) (15327727/1000000000) pt245.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (412700979/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264279531/312500000) := sin_encl2 _ (1013/1024) (iadd (412700979/500000000) (264279531/312500000) (imul_nn (1670955879/2000000000) (8356185177/10000000000) pt245.2 hd16.1 (by norm_num)) (imul_px (-20151963/2000000000) (20151963/2000000000) pt245.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2669450293/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1129275849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (412700979/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (264279531/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (828768599/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (89569363/1000000000) := imul_nn (828768599/10000000000) (89569363/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (16016107/125000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (13415379/100000000) := imul_nn (16016107/125000000) (13415379/100000000) hp16 hs16 (by norm_num)
  have hS16 : (2849216007/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3827651959/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (32256629/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1323242993/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-128585183/1000000000) (-467449501/5000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (1799567091/5000000000) (1154566663/625000000) hT hI16 (by norm_num)
  have e3 := icmul (828768599/625000000) (89569363/62500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (486674373/312500000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (15934632843/5000000000) := iadd (486674373/312500000) (15934632843/5000000000) (iadd (144580147/625000000) (8769083803/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4967346559/1250000000) (53435740801/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-444526943/10000000000) (-84673651/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (16016107/7812500) (13415379/6250000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (18358839723/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (1043114087/312500000) := isub (18358839723/10000000000) (1043114087/312500000) (isub (39823446123/10000000000) (1683758367/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (85/128) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (21/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-300897079/10000000000) (-16996231/625000000) hM hr16 (by norm_num)
  have u2 := imul_nn (1116904493/625000000) (1170529483/625000000) hT hi16 (by norm_num)
  have hY := iadd (17569574809/10000000000) (288383313/156250000) u1 u2 (by norm_num)
  have v1 := imul_nn (11559055791/10000000000) (6252142719/5000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-450672889/10000000000) (-52552851/1250000000) hM hi16 (by norm_num)
  have hYI := isub (11979478599/10000000000) (12954958327/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2257080079/10000000000) (-1089477539/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-487799625993/2500000000) (-1947441139221/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11441116333/2500000000) (4798904419/1000000000) hT h2s (by norm_num)
  have g1 := imul_py (-10922975443/625000000) (-80698903229/5000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1465937147/2500000000) (6437912157/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-337807717/20000000) (-154959894301/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3792815181/10000000000) (107458703/250000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-261760674351/10000000000) (-49904681059/2000000000) hw hi16 (by norm_num)
  have hZI := isub (63329055119/2500000000) (266059022471/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5465606323/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (44554791/20000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13200715873/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (28775635561/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5465606323/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13200715873/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (85/128) (43/64) (28591/2048) (2661395/16777216) (5465606323/10000000000) (13200715873/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (85/128)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-43/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2647019/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp204 rp205 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558131/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6959/2048) (4877/1048576) (by norm_num) hx2
  have hc2r : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4830652199/5000000000) := cos_encl2 _ (6959/2048) (isub (-1936999067/2000000000) (-4830652199/5000000000) (imul_py (-9673202181/10000000000) (-604568597/625000000) pt281.1 hd2.1 (by norm_num)) (imul_nx (-5896577/5000000000) (5896577/5000000000) pt281.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490560581/10000000000) := sin_encl2 _ (6959/2048) (iadd (-1290284741/5000000000) (-2490560581/10000000000) (imul_py (-507115749/2000000000) (-1267775659/5000000000) pt281.2 hd2.1 (by norm_num)) (imul_nx (-44990737/10000000000) (44990737/10000000000) pt281.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4830652199/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490560581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3072689013/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3048617399/5000000000) := imul_px (-3072689013/5000000000) (-3048617399/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-818718773/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-392947267/2500000000) := imul_px (-818718773/5000000000) (-392947267/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1927310987/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1951382601/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-818718773/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-392947267/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4044375/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp207 rp208 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2905003/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5689/2048) (7765/1048576) (by norm_num) hx3
  have hc3r : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931905079/1000000000) := cos_encl2 _ (5689/2048) (isub (-9372001731/10000000000) (-931905079/1000000000) (imul_py (-4672827193/5000000000) (-1869079627/2000000000) pt282.1 hd3.1 (by norm_num)) (imul_px (-5269469/2000000000) (5269469/2000000000) pt282.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (906780021/2500000000) := sin_encl2 _ (5689/2048) (iadd (872152033/2500000000) (906780021/2500000000) (imul_nn (355781533/1000000000) (1778956443/5000000000) pt282.2 hd3.1 (by norm_num)) (imul_nx (-34603599/5000000000) (34603599/5000000000) pt282.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-931905079/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (906780021/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4557447393/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-17550651/39062500) := imul_px (-4557447393/10000000000) (-17550651/39062500) hp3 hc3 (by norm_num)
  have hi3 : (840976209/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1763807717/10000000000) := imul_nn (840976209/5000000000) (1763807717/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-702825419/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-295100727/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5564359/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (192018649/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (835265/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp210 rp211 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (19817771039376064089/1024000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (263913/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (525/1024) (4887/524288) (by norm_num) hx4
  have hc4r : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2189994657/2500000000) := cos_encl2 _ (525/1024) (isub (8668153779/10000000000) (2189994657/2500000000) (imul_nn (4356938459/5000000000) (8714255489/10000000000) pt283.1 hd4.1 (by norm_num)) (imul_px (-45723139/10000000000) (45723139/10000000000) pt283.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (498650533/1000000000) := sin_encl2 _ (525/1024) (iadd (4823837371/10000000000) (498650533/1000000000) (imul_nn (4905064801/10000000000) (49052779/100000000) pt283.2 hd4.1 (by norm_num)) (imul_px (-8122743/1000000000) (8122743/1000000000) pt283.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2189994657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (498650533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3452398999/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3526966767/10000000000) := imul_nn (3452398999/10000000000) (3526966767/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1921263943/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (250960067/1250000000) := imul_nn (1921263943/10000000000) (250960067/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (137478679/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2936765313/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (393155763/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (439939837/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5761823/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp213 rp214 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (46015439354376677697/2048000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897213/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7433/2048) (5635/524288) (by norm_num) hx5
  have hc5r : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8782768103/10000000000) := cos_encl2 _ (7433/2048) (isub (-1776805213/2000000000) (-8782768103/10000000000) (imul_py (-1766730439/2000000000) (-8833141973/10000000000) pt284.1 hd5.1 (by norm_num)) (imul_nx (-5037387/1000000000) (5037387/1000000000) pt284.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591638769/10000000000) := sin_encl2 _ (7433/2048) (iadd (-4781796067/10000000000) (-4591638769/10000000000) (imul_py (-1171713193/2500000000) (-292911379/625000000) pt284.2 hd5.1 (by norm_num)) (imul_nx (-18988659/2000000000) (18988659/2000000000) pt284.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8782768103/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4591638769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1544830801/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3016278461/10000000000) := imul_px (-1544830801/5000000000) (-3016278461/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1662999589/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1576912991/10000000000) := imul_px (-1662999589/10000000000) (-1576912991/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-170044011/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-19878287/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (151389613/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (311393097/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5104799/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp216 rp217 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (51228194984672616511/2048000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3231567/524288) (3244209/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1581/256) (6321/524288) (by norm_num) hx6
  have hc6r : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955301397/10000000000) := cos_encl2 _ (1581/256) (isub (9928730547/10000000000) (9955301397/10000000000) (imul_nn (2485413669/2500000000) (2485594317/2500000000) pt285.1 hd6.1 (by norm_num)) (imul_nx (-12924129/10000000000) (12924129/10000000000) pt285.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-952030109/10000000000) := sin_encl2 _ (1581/256) (iadd (-238369119/2000000000) (-952030109/10000000000) (imul_py (-1071976807/10000000000) (-1071898897/10000000000) pt285.2 hd6.1 (by norm_num)) (imul_px (-29967197/2500000000) (29967197/2500000000) pt285.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955301397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-952030109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3021012173/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3071799629/10000000000) := imul_nn (3021012173/10000000000) (3071799629/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-367754899/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-57934789/2000000000) := imul_px (-367754899/10000000000) (-57934789/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2680924151/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2992286481/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-64975673/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (333112249/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2304049/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp219 rp220 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134923/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2095/1024) (843/65536) (by norm_num) hx7
  have hc7r : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229764473/5000000000) := cos_encl2 _ (2095/1024) (isub (-4688677643/10000000000) (-2229764473/5000000000) (imul_py (-142946641/312500000) (-4573914077/10000000000) pt286.1 hd7.1 (by norm_num)) (imul_px (-114385131/10000000000) (114385131/10000000000) pt286.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (139864063/156250000) := sin_encl2 _ (2095/1024) (iadd (8832884647/10000000000) (139864063/156250000) (imul_nn (17783449/20000000) (8892460179/10000000000) pt286.2 hd7.1 (by norm_num)) (imul_nx (-58839853/10000000000) (58839853/10000000000) pt286.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2229764473/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (139864063/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-261508027/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-19138629/156250000) := imul_px (-261508027/2000000000) (-19138629/156250000) hp7 hc7 (by norm_num)
  have hi7 : (121303791/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (124813273/500000000) := imul_nn (121303791/500000000) (124813273/500000000) hp7 hs7 (by norm_num)
  have hS7 : (85836501/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (70696569/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2361100147/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2829377709/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1054269/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp222 rp223 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (510813/131072) (514467/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (4005/1024) (1827/131072) (by norm_num) hx8
  have hc8r : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7084621719/10000000000) := cos_encl2 _ (4005/1024) (isub (-7279294649/10000000000) (-7084621719/10000000000) (imul_py (-7182307053/10000000000) (-1436321863/2000000000) pt287.1 hd8.1 (by norm_num)) (imul_nx (-24246899/2500000000) (24246899/2500000000) pt287.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857260963/10000000000) := sin_encl2 _ (4005/1024) (iadd (-7058163891/10000000000) (-6857260963/10000000000) (imul_py (-6958050403/10000000000) (-6957374451/10000000000) pt287.2 hd8.1 (by norm_num)) (imul_nx (-6257093/625000000) (6257093/625000000) pt287.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7084621719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6857260963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-232459223/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1780771507/10000000000) := imul_px (-232459223/1250000000) (-1780771507/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-901590263/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1723622717/10000000000) := imul_px (-901590263/5000000000) (-1723622717/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-60786221/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-6678641/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (557919621/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (69109687/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1949903/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp225 rp226 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (15705211972648276211/512000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5841415/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11379/2048) (15367/1048576) (by norm_num) hx9
  have hc9r : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7568903513/10000000000) := cos_encl2 _ (11379/2048) (isub (460830567/625000000) (7568903513/10000000000) (imul_nn (1867673781/2500000000) (7471497461/10000000000) pt288.1 hd9.1 (by norm_num)) (imul_nx (-24351513/2500000000) (24351513/2500000000) pt288.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6536348041/10000000000) := sin_encl2 _ (11379/2048) (iadd (-270242123/400000000) (-6536348041/10000000000) (imul_py (-6646557433/10000000000) (-6645843683/10000000000) pt288.2 hd9.1 (by norm_num)) (imul_px (-54747821/5000000000) (54747821/5000000000) pt288.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7568903513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6536348041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (26779619/156250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1789829321/10000000000) := imul_nn (26779619/156250000) (1789829321/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-399403357/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-37983789/250000000) := imul_px (-399403357/2500000000) (-37983789/250000000) hp9 hs9 (by norm_num)
  have hS9 : (153450731/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1776472039/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1039693807/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-51699571/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1818139/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp228 rp229 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (6583321039376600801/204800000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764121/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (381/512) (16167/1048576) (by norm_num) hx10
  have hc10r : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7461135243/10000000000) := cos_encl2 _ (381/512) (isub (7251395609/10000000000) (7461135243/10000000000) (imul_nn (7355828223/10000000000) (7356702629/10000000000) pt289.1 hd10.1 (by norm_num)) (imul_px (-52216307/5000000000) (52216307/5000000000) pt289.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (688682447/1000000000) := sin_encl2 _ (381/512) (iadd (6659167337/10000000000) (688682447/1000000000) (imul_nn (3386296683/5000000000) (6773398441/10000000000) pt289.2 hd10.1 (by norm_num)) (imul_px (-113426029/10000000000) (113426029/10000000000) pt289.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7461135243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (688682447/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1571660657/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (411618821/2500000000) := imul_nn (1571660657/10000000000) (411618821/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (721650829/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1519740081/10000000000) := imul_nn (721650829/5000000000) (1519740081/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (559853301/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3422947323/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (403607851/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1106143513/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3413263/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp231 rp232 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (548301/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4251/2048) (4173/262144) (by norm_num) hx11
  have hc11r : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4697149529/10000000000) := cos_encl2 _ (4251/2048) (isub (-15551291/31250000) (-4697149529/10000000000) (imul_py (-2418543881/5000000000) (-4836474887/10000000000) pt290.1 hd11.1 (by norm_num)) (imul_px (-69662679/5000000000) (69662679/5000000000) pt290.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8829290403/10000000000) := sin_encl2 _ (4251/2048) (iadd (4337090427/5000000000) (8829290403/10000000000) (imul_nn (8751181157/10000000000) (87522901/100000000) pt290.2 hd11.1 (by norm_num)) (imul_nx (-77000303/10000000000) (77000303/10000000000) pt290.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4697149529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8829290403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1031579629/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-477808913/5000000000) := imul_px (-1031579629/10000000000) (-477808913/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (220591281/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (915128617/5000000000) := imul_nn (220591281/1250000000) (915128617/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (441921719/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2467329497/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2168338099/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2936400747/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3221631/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp234 rp235 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (433527/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (1685/512) (2167/131072) (by norm_num) hx12
  have hc12r : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616412991/625000000) := cos_encl2 _ (1685/512) (isub (-2478295889/2500000000) (-616412991/625000000) (imul_py (-4944285717/5000000000) (-4943609989/5000000000) pt291.1 hd12.1 (by norm_num)) (imul_nx (-12306061/5000000000) (12306061/5000000000) pt291.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-662492693/5000000000) := sin_encl2 _ (1685/512) (iadd (-206520291/1250000000) (-662492693/5000000000) (imul_py (-297735117/2000000000) (-1488472129/10000000000) pt291.2 hd12.1 (by norm_num)) (imul_nx (-163486743/10000000000) (163486743/10000000000) pt291.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-616412991/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-662492693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-970444569/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-18938591/100000000) := imul_px (-970444569/5000000000) (-18938591/100000000) hp12 hc12 (by norm_num)
  have hi12 : (-80868671/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-12721461/500000000) := imul_px (-80868671/2500000000) (-12721461/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-86601131/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (573470397/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (368972683/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2681971527/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1527431/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp237 rp238 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (73334467079155986009/2048000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2302485/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9029/2048) (8939/524288) (by norm_num) hx13
  have hc13r : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-176710997/625000000) := cos_encl2 _ (9029/2048) (isub (-3153201503/10000000000) (-176710997/625000000) (imul_py (-149525303/500000000) (-598014279/2000000000) pt292.1 hd13.1 (by norm_num)) (imul_nx (-162695443/10000000000) (162695443/10000000000) pt292.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489998069/10000000000) := sin_encl2 _ (9029/2048) (iadd (-959336003/1000000000) (-9489998069/10000000000) (imul_py (-9542372531/10000000000) (-298155799/312500000) pt292.2 hd13.1 (by norm_num)) (imul_nx (-50987499/10000000000) (50987499/10000000000) pt292.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-176710997/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489998069/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-292884707/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-257409911/5000000000) := imul_px (-292884707/5000000000) (-257409911/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-27846187/156250000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-172797647/1000000000) := imul_px (-27846187/156250000) (-172797647/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-189742919/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2346023/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (62707447/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (953995057/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (727041/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2968751/16777216) := rpow_mid 14 (by norm_num) rp240 rp241 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (943166101387537789/25600000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689989/1048576) (5726587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11149/2048) (18299/1048576) (by norm_num) hx14
  have hc14r : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1361886311/2000000000) := cos_encl2 _ (11149/2048) (isub (25580739/39062500) (1361886311/2000000000) (imul_nn (417408863/625000000) (6679558931/10000000000) pt293.1 hd14.1 (by norm_num)) (imul_nx (-8117039/625000000) (8117039/625000000) pt293.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7324308513/10000000000) := sin_encl2 _ (11149/2048) (iadd (-7558575529/10000000000) (-7324308513/10000000000) (imul_py (-7442008633/10000000000) (-7440875409/10000000000) pt293.2 hd14.1 (by norm_num)) (imul_px (-7285431/625000000) (7285431/625000000) pt293.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1361886311/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7324308513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (567573427/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1204938099/10000000000) := imul_nn (567573427/5000000000) (1204938099/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-267500027/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1269596239/10000000000) := imul_px (-267500027/2000000000) (-1269596239/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (188087589/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (631794337/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-79674543/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-157800591/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2777931/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1418667/8388608) := rpow_mid 15 (by norm_num) rp243 rp244 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111653/1048576) (149467/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (255/2048) (18907/1048576) (by norm_num) hx15
  have hc15r : (9898578337/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4972488573/5000000000) := cos_encl2 _ (255/2048) (isub (9898578337/10000000000) (4972488573/5000000000) (imul_nn (992097123/1000000000) (9922584253/10000000000) pt294.1 hd15.1 (by norm_num)) (imul_px (-22392893/10000000000) (22392893/10000000000) pt294.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (531392637/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (710408891/5000000000) := sin_encl2 _ (255/2048) (iadd (531392637/5000000000) (710408891/5000000000) (imul_nn (248340117/2000000000) (1241902471/10000000000) pt294.2 hd15.1 (by norm_num)) (imul_px (-178915311/10000000000) (178915311/10000000000) pt294.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9898578337/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4972488573/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (531392637/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (710408891/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (6555931/40000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (840938741/5000000000) := imul_nn (6555931/40000000) (840938741/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (10998339/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (240286267/10000000000) := imul_nn (10998339/625000000) (240286267/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (251894741/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (736366539/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-17169051/156250000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-15062983/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1330695/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 16 (by norm_num) rp246 rp247 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (547509/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2101/2048) (9653/524288) (by norm_num) hx16
  have hc16r : (5025145349/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340925537/10000000000) := cos_encl2 _ (2101/2048) (isub (5025145349/10000000000) (5340925537/10000000000) (imul_nn (2591298079/5000000000) (647934341/1250000000) pt295.1 hd16.1 (by norm_num)) (imul_px (-157450809/10000000000) (157450809/10000000000) pt295.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454815269/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4323568619/5000000000) := sin_encl2 _ (2101/2048) (iadd (8454815269/10000000000) (4323568619/5000000000) (imul_nn (8550251521/10000000000) (4275850493/5000000000) pt295.2 hd16.1 (by norm_num)) (imul_px (-23859063/2500000000) (23859063/2500000000) pt295.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025145349/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340925537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454815269/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4323568619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (24910777/312500000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (43289559/500000000) := imul_nn (24910777/312500000) (43289559/500000000) hp16 hc16 (by norm_num)
  have hi16 : (670598769/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (175218113/1250000000) := imul_nn (670598769/5000000000) (175218113/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (351537849/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (476407167/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (121189137/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1326429989/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2556375/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1306797/8388608) := rpow_mid 17 (by norm_num) rp249 rp250 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (20251100679971099029/512000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1983175/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3835/2048) (19655/1048576) (by norm_num) hx17
  have hc17r : (-1575503951/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-111701443/400000000) := cos_encl2 _ (3835/2048) (isub (-1575503951/5000000000) (-111701443/400000000) (imul_py (-2972033049/10000000000) (-185719433/625000000) pt296.1 hd17.1 (by norm_num)) (imul_px (-178974853/10000000000) (178974853/10000000000) pt296.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2372688907/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801925693/5000000000) := sin_encl2 _ (3835/2048) (iadd (2372688907/2500000000) (4801925693/5000000000) (imul_nn (9546464809/10000000000) (1909628441/2000000000) pt296.2 hd17.1 (by norm_num)) (imul_nx (-55709181/10000000000) (55709181/10000000000) pt296.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1575503951/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-111701443/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2372688907/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4801925693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-490871391/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-212751907/5000000000) := imul_px (-490871391/10000000000) (-212751907/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (45191367/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1496110461/10000000000) := imul_nn (45191367/312500000) (1496110461/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2321431401/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1692876761/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (844251009/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (56450809/200000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2461161/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1258687/8388608) := rpow_mid 18 (by norm_num) rp298 rp299 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (10329827366247793673/256000000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (352587/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (2735/1024) (2507/131072) (by norm_num) hx18
  have hc18r : (-112490977/125000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1103020627/1250000000) := cos_encl2 _ (2735/1024) (isub (-112490977/125000000) (-1103020627/1250000000) (imul_py (-356501469/400000000) (-8910906451/10000000000) pt297.1 hd18.1 (by norm_num)) (imul_px (-17348287/2000000000) (17348287/2000000000) pt297.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (872750499/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352760151/5000000000) := sin_encl2 _ (2735/1024) (iadd (872750499/2000000000) (2352760151/5000000000) (imul_nn (566777703/1250000000) (4535051173/10000000000) pt297.2 hd18.1 (by norm_num)) (imul_nx (-170469129/10000000000) (170469129/10000000000) pt297.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-112490977/125000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1103020627/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (872750499/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352760151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-675158169/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-258895049/2000000000) := imul_px (-675158169/5000000000) (-258895049/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (160036943/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (706050067/10000000000) := imul_nn (160036943/2500000000) (706050067/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (971115063/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2091278277/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (232864979/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3528590517/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-179719227/2500000000) (-163116983/5000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (32508997141/10000000000) (49307228231/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-6076423521/2500000000) (-2330055441/1000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (7484426149/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (5136087971/2000000000) := iadd (7484426149/10000000000) (5136087971/2000000000) (iadd (31790120233/10000000000) (9796198853/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6778601261/5000000000) (456605543/156250000) hT hS18 (by norm_num)
  have f2 := imul_py (-1212952991/10000000000) (-195570197/2500000000) hM hI18 (by norm_num)
  have f3 := icmul (1440332487/1250000000) (6354450603/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (203822763/1250000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (18913047847/10000000000) := isub (203822763/1250000000) (18913047847/10000000000) (isub (1433948331/1000000000) (30435707743/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (85/128) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (434862777/10000000000) (232085621/5000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (8936750463/10000000000) (308315137/312500000) hT hi18 (by norm_num)
  have hY := iadd (234290331/250000000) (5165127813/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1179301543/625000000) (-9035727961/5000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-242704711/10000000000) (-107524821/5000000000) hM hi18 (by norm_num)
  have hYI := isub (-9326887523/5000000000) (-17828751211/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-570678711/2500000000) (-2204589843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-195490685463/1000000000) (-390229202747/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1363325119/312500000) (45850982667/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (31571377677/1250000000) (65993566627/2500000000) hw hr18 (by norm_num)
  have g2 := imul_nn (2792734519/10000000000) (3237308939/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (51072751187/2000000000) (267211575447/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6191333101/10000000000) (-225893199/400000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-13802621157/1000000000) (-124902177353/10000000000) hw hi18 (by norm_num)
  have hZI := isub (29677711063/2500000000) (26475776319/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1750768973/5000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (22231723863/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (221890899/200000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (28852800563/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1750768973/5000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (221890899/200000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (21/32) (85/128) (14309/1024) (1258687/8388608) (1750768973/5000000000) (221890899/200000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (85/128) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-43/128) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10588081/16777216) := rpow_mid 2 (by norm_num) rp251 rp252 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558131/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6959/2048) (4877/1048576) (by norm_num) hx2
  have hc2r : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4830652199/5000000000) := cos_encl2 _ (6959/2048) (isub (-1936999067/2000000000) (-4830652199/5000000000) (imul_py (-9673202181/10000000000) (-604568597/625000000) pt281.1 hd2.1 (by norm_num)) (imul_nx (-5896577/5000000000) (5896577/5000000000) pt281.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490560581/10000000000) := sin_encl2 _ (6959/2048) (iadd (-1290284741/5000000000) (-2490560581/10000000000) (imul_py (-507115749/2000000000) (-1267775659/5000000000) pt281.2 hd2.1 (by norm_num)) (imul_nx (-44990737/10000000000) (44990737/10000000000) pt281.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4830652199/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490560581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6112189001/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6064306627/10000000000) := imul_px (-6112189001/10000000000) (-6064306627/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-814297161/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1563300607/10000000000) := imul_px (-814297161/5000000000) (-1563300607/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3887810999/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3935693373/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-814297161/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1563300607/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8088755/16777216) := rpow_mid 3 (by norm_num) rp253 rp254 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2905003/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5689/2048) (7765/1048576) (by norm_num) hx3
  have hc3r : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931905079/1000000000) := cos_encl2 _ (5689/2048) (isub (-9372001731/10000000000) (-931905079/1000000000) (imul_py (-4672827193/5000000000) (-1869079627/2000000000) pt282.1 hd3.1 (by norm_num)) (imul_px (-5269469/2000000000) (5269469/2000000000) pt282.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (906780021/2500000000) := sin_encl2 _ (5689/2048) (iadd (872152033/2500000000) (906780021/2500000000) (imul_nn (355781533/1000000000) (1778956443/5000000000) pt282.2 hd3.1 (by norm_num)) (imul_nx (-34603599/5000000000) (34603599/5000000000) pt282.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-931905079/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (906780021/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1129624633/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2227284453/5000000000) := imul_px (-1129624633/2500000000) (-2227284453/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (416894533/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (874366931/5000000000) := imul_nn (416894533/2500000000) (874366931/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-630687533/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-518875533/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3898381/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (37086651/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6682125/16777216) := rpow_mid 4 (by norm_num) rp255 rp256 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (19817771039376064089/1024000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (263913/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (525/1024) (4887/524288) (by norm_num) hx4
  have hc4r : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2189994657/2500000000) := cos_encl2 _ (525/1024) (isub (8668153779/10000000000) (2189994657/2500000000) (imul_nn (4356938459/5000000000) (8714255489/10000000000) pt283.1 hd4.1 (by norm_num)) (imul_px (-45723139/10000000000) (45723139/10000000000) pt283.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (498650533/1000000000) := sin_encl2 _ (525/1024) (iadd (4823837371/10000000000) (498650533/1000000000) (imul_nn (4905064801/10000000000) (49052779/100000000) pt283.2 hd4.1 (by norm_num)) (imul_px (-8122743/1000000000) (8122743/1000000000) pt283.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2189994657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (498650533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (853802413/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1744487053/5000000000) := imul_nn (853802413/2500000000) (1744487053/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1900568029/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1986053701/10000000000) := imul_nn (1900568029/10000000000) (1986053701/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2784522119/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2970098573/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1939551839/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (542871739/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1440457/4194304) := rpow_mid 5 (by norm_num) rp257 rp258 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (46015439354376677697/2048000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897213/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7433/2048) (5635/524288) (by norm_num) hx5
  have hc5r : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8782768103/10000000000) := cos_encl2 _ (7433/2048) (isub (-1776805213/2000000000) (-8782768103/10000000000) (imul_py (-1766730439/2000000000) (-8833141973/10000000000) pt284.1 hd5.1 (by norm_num)) (imul_nx (-5037387/1000000000) (5037387/1000000000) pt284.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591638769/10000000000) := sin_encl2 _ (7433/2048) (iadd (-4781796067/10000000000) (-4591638769/10000000000) (imul_py (-1171713193/2500000000) (-292911379/625000000) pt284.2 hd5.1 (by norm_num)) (imul_nx (-18988659/2000000000) (18988659/2000000000) pt284.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8782768103/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4591638769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1525528137/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-59571801/200000000) := imul_px (-1525528137/5000000000) (-59571801/200000000) hp5 hc5 (by norm_num)
  have hi5 : (-821110203/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1557209457/10000000000) := imul_px (-821110203/5000000000) (-1557209457/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-53306831/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-8491477/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (297331433/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (614277499/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1276201/4194304) := rpow_mid 6 (by norm_num) rp259 rp260 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (51228194984672616511/2048000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3231567/524288) (3244209/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1581/256) (6321/524288) (by norm_num) hx6
  have hc6r : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955301397/10000000000) := cos_encl2 _ (1581/256) (isub (9928730547/10000000000) (9955301397/10000000000) (imul_nn (2485413669/2500000000) (2485594317/2500000000) pt285.1 hd6.1 (by norm_num)) (imul_nx (-12924129/10000000000) (12924129/10000000000) pt285.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-952030109/10000000000) := sin_encl2 _ (1581/256) (iadd (-238369119/2000000000) (-952030109/10000000000) (imul_py (-1071976807/10000000000) (-1071898897/10000000000) pt285.2 hd6.1 (by norm_num)) (imul_px (-29967197/2500000000) (29967197/2500000000) pt285.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955301397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-952030109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1489509077/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1514549923/5000000000) := imul_nn (1489509077/5000000000) (1514549923/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-181321447/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-28564729/1000000000) := imul_px (-181321447/5000000000) (-28564729/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (2712483999/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3020608369/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-65311461/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (328630209/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4608103/16777216) := rpow_mid 7 (by norm_num) rp261 rp262 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134923/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2095/1024) (843/65536) (by norm_num) hx7
  have hc7r : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229764473/5000000000) := cos_encl2 _ (2095/1024) (isub (-4688677643/10000000000) (-2229764473/5000000000) (imul_py (-142946641/312500000) (-4573914077/10000000000) pt286.1 hd7.1 (by norm_num)) (imul_px (-114385131/10000000000) (114385131/10000000000) pt286.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (139864063/156250000) := sin_encl2 _ (2095/1024) (iadd (8832884647/10000000000) (139864063/156250000) (imul_nn (17783449/20000000) (8892460179/10000000000) pt286.2 hd7.1 (by norm_num)) (imul_nx (-58839853/10000000000) (58839853/10000000000) pt286.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2229764473/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (139864063/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-643906281/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-75399511/625000000) := imul_px (-643906281/5000000000) (-75399511/625000000) hp7 hc7 (by norm_num)
  have hi7 : (2389472759/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2458602937/10000000000) := imul_nn (2389472759/10000000000) (2458602937/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1424671437/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1814216193/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1162080649/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1393616573/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4217081/16777216) := rpow_mid 8 (by norm_num) rp263 rp264 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (510813/131072) (514467/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (4005/1024) (1827/131072) (by norm_num) hx8
  have hc8r : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7084621719/10000000000) := cos_encl2 _ (4005/1024) (isub (-7279294649/10000000000) (-7084621719/10000000000) (imul_py (-7182307053/10000000000) (-1436321863/2000000000) pt287.1 hd8.1 (by norm_num)) (imul_nx (-24246899/2500000000) (24246899/2500000000) pt287.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857260963/10000000000) := sin_encl2 _ (4005/1024) (iadd (-7058163891/10000000000) (-6857260963/10000000000) (imul_py (-6958050403/10000000000) (-6957374451/10000000000) pt287.2 hd8.1 (by norm_num)) (imul_nx (-6257093/625000000) (6257093/625000000) pt287.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7084621719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6857260963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-914853071/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-438018929/2500000000) := imul_px (-914853071/5000000000) (-438018929/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-887061621/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-423961959/2500000000) := imul_px (-887061621/5000000000) (-423961959/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-81006941/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (62140477/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (68754757/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (109138531/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3899811/16777216) := rpow_mid 9 (by norm_num) rp265 rp266 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (15705211972648276211/512000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5841415/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11379/2048) (15367/1048576) (by norm_num) hx9
  have hc9r : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7568903513/10000000000) := cos_encl2 _ (11379/2048) (isub (460830567/625000000) (7568903513/10000000000) (imul_nn (1867673781/2500000000) (7471497461/10000000000) pt288.1 hd9.1 (by norm_num)) (imul_nx (-24351513/2500000000) (24351513/2500000000) pt288.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6536348041/10000000000) := sin_encl2 _ (11379/2048) (iadd (-270242123/400000000) (-6536348041/10000000000) (imul_py (-6646557433/10000000000) (-6645843683/10000000000) pt288.2 hd9.1 (by norm_num)) (imul_px (-54747821/5000000000) (54747821/5000000000) pt288.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7568903513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6536348041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1684725859/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (70374711/400000000) := imul_nn (1684725859/10000000000) (70374711/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-392605813/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-746746429/5000000000) := imul_px (-392605813/2500000000) (-746746429/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (639845577/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (455377063/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-255096299/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-100526887/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3636283/16777216) := rpow_mid 10 (by norm_num) rp267 rp268 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (6583321039376600801/204800000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764121/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (381/512) (16167/1048576) (by norm_num) hx10
  have hc10r : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7461135243/10000000000) := cos_encl2 _ (381/512) (isub (7251395609/10000000000) (7461135243/10000000000) (imul_nn (7355828223/10000000000) (7356702629/10000000000) pt289.1 hd10.1 (by norm_num)) (imul_px (-52216307/5000000000) (52216307/5000000000) pt289.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (688682447/1000000000) := sin_encl2 _ (381/512) (iadd (6659167337/10000000000) (688682447/1000000000) (imul_nn (3386296683/5000000000) (6773398441/10000000000) pt289.2 hd10.1 (by norm_num)) (imul_px (-113426029/10000000000) (113426029/10000000000) pt289.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7461135243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (688682447/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (771820451/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (404280413/2500000000) := imul_nn (771820451/5000000000) (404280413/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1384346/9765625) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (298529181/2000000000) := imul_nn (1384346/9765625) (298529181/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (352916507/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (214914369/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (99296277/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1090538357/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (853317/4194304) := rpow_mid 11 (by norm_num) rp269 rp270 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (548301/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4251/2048) (4173/262144) (by norm_num) hx11
  have hc11r : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4697149529/10000000000) := cos_encl2 _ (4251/2048) (isub (-15551291/31250000) (-4697149529/10000000000) (imul_py (-2418543881/5000000000) (-4836474887/10000000000) pt290.1 hd11.1 (by norm_num)) (imul_px (-69662679/5000000000) (69662679/5000000000) pt290.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8829290403/10000000000) := sin_encl2 _ (4251/2048) (iadd (4337090427/5000000000) (8829290403/10000000000) (imul_nn (8751181157/10000000000) (87522901/100000000) pt290.2 hd11.1 (by norm_num)) (imul_nx (-77000303/10000000000) (77000303/10000000000) pt290.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4697149529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8829290403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1012434463/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-234470611/2500000000) := imul_px (-1012434463/10000000000) (-234470611/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1731978489/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1796289349/10000000000) := imul_nn (1731978489/10000000000) (1796289349/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1810897593/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (125037373/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2129163597/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1443413853/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (805409/4194304) := rpow_mid 12 (by norm_num) rp271 rp272 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (433527/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (1685/512) (2167/131072) (by norm_num) hx12
  have hc12r : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616412991/625000000) := cos_encl2 _ (1685/512) (isub (-2478295889/2500000000) (-616412991/625000000) (imul_py (-4944285717/5000000000) (-4943609989/5000000000) pt291.1 hd12.1 (by norm_num)) (imul_nx (-12306061/5000000000) (12306061/5000000000) pt291.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-662492693/5000000000) := sin_encl2 _ (1685/512) (iadd (-206520291/1250000000) (-662492693/5000000000) (imul_py (-297735117/2000000000) (-1488472129/10000000000) pt291.2 hd12.1 (by norm_num)) (imul_nx (-163486743/10000000000) (163486743/10000000000) pt291.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-616412991/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-662492693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1903573813/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1857447223/10000000000) := imul_px (-1903573813/10000000000) (-1857447223/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-63451119/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-249537491/10000000000) := imul_px (-63451119/2000000000) (-249537491/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-4633811/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (643300237/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (905954001/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (527458043/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3054867/16777216) := rpow_mid 13 (by norm_num) rp273 rp274 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (73334467079155986009/2048000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2302485/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9029/2048) (8939/524288) (by norm_num) hx13
  have hc13r : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-176710997/625000000) := cos_encl2 _ (9029/2048) (isub (-3153201503/10000000000) (-176710997/625000000) (imul_py (-149525303/500000000) (-598014279/2000000000) pt292.1 hd13.1 (by norm_num)) (imul_nx (-162695443/10000000000) (162695443/10000000000) pt292.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489998069/10000000000) := sin_encl2 _ (9029/2048) (iadd (-959336003/1000000000) (-9489998069/10000000000) (imul_py (-9542372531/10000000000) (-298155799/312500000) pt292.2 hd13.1 (by norm_num)) (imul_nx (-50987499/10000000000) (50987499/10000000000) pt292.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-176710997/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489998069/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-57414837/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-504606043/10000000000) := imul_px (-57414837/1000000000) (-504606043/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-349359977/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1693694243/10000000000) := imul_px (-349359977/2000000000) (-1693694243/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-66682459/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (69347097/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (65108117/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (235898993/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2908169/16777216) := rpow_mid 14 (by norm_num) rp275 rp276 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (943166101387537789/25600000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689989/1048576) (5726587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11149/2048) (18299/1048576) (by norm_num) hx14
  have hc14r : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1361886311/2000000000) := cos_encl2 _ (11149/2048) (isub (25580739/39062500) (1361886311/2000000000) (imul_nn (417408863/625000000) (6679558931/10000000000) pt293.1 hd14.1 (by norm_num)) (imul_nx (-8117039/625000000) (8117039/625000000) pt293.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7324308513/10000000000) := sin_encl2 _ (11149/2048) (iadd (-7558575529/10000000000) (-7324308513/10000000000) (imul_py (-7442008633/10000000000) (-7440875409/10000000000) pt293.2 hd14.1 (by norm_num)) (imul_px (-7285431/625000000) (7285431/625000000) pt293.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1361886311/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7324308513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (138997783/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (236069891/2000000000) := imul_nn (138997783/1250000000) (236069891/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-327551589/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1243687983/10000000000) := imul_px (-327551589/2500000000) (-1243687983/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (222578837/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1319043649/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1245098239/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-300092011/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (173621/1048576) := rpow_mid 15 (by norm_num) rp277 rp278 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111653/1048576) (149467/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (255/2048) (18907/1048576) (by norm_num) hx15
  have hc15r : (9898578337/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4972488573/5000000000) := cos_encl2 _ (255/2048) (isub (9898578337/10000000000) (4972488573/5000000000) (imul_nn (992097123/1000000000) (9922584253/10000000000) pt294.1 hd15.1 (by norm_num)) (imul_px (-22392893/10000000000) (22392893/10000000000) pt294.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (531392637/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (710408891/5000000000) := sin_encl2 _ (255/2048) (iadd (531392637/5000000000) (710408891/5000000000) (imul_nn (248340117/2000000000) (1241902471/10000000000) pt294.2 hd15.1 (by norm_num)) (imul_px (-178915311/10000000000) (178915311/10000000000) pt294.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9898578337/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4972488573/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (531392637/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (710408891/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1604671227/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1646668317/10000000000) := imul_nn (1604671227/10000000000) (1646668317/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (172289483/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (235256009/10000000000) := imul_nn (172289483/10000000000) (235256009/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2049828901/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1482855983/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-268202189/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-32418001/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1302181/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 16 (by norm_num) rp279 rp280 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (547509/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2101/2048) (9653/524288) (by norm_num) hx16
  have hc16r : (5025145349/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340925537/10000000000) := cos_encl2 _ (2101/2048) (isub (5025145349/10000000000) (5340925537/10000000000) (imul_nn (2591298079/5000000000) (647934341/1250000000) pt295.1 hd16.1 (by norm_num)) (imul_px (-157450809/10000000000) (157450809/10000000000) pt295.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454815269/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4323568619/5000000000) := sin_encl2 _ (2101/2048) (iadd (8454815269/10000000000) (4323568619/5000000000) (imul_nn (8550251521/10000000000) (4275850493/5000000000) pt295.2 hd16.1 (by norm_num)) (imul_px (-23859063/2500000000) (23859063/2500000000) pt295.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025145349/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340925537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454815269/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4323568619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (195015931/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (847239049/10000000000) := imul_nn (195015931/2500000000) (847239049/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1312458491/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (685854191/5000000000) := imul_nn (1312458491/10000000000) (685854191/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (22639141/80000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (762590203/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (47929947/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (65343619/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (625103/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (639095/4194304) := rpow_mid 17 (by norm_num) rp300 rp301 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (20251100679971099029/512000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1983175/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3835/2048) (19655/1048576) (by norm_num) hx17
  have hc17r : (-1575503951/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-111701443/400000000) := cos_encl2 _ (3835/2048) (isub (-1575503951/5000000000) (-111701443/400000000) (imul_py (-2972033049/10000000000) (-185719433/625000000) pt296.1 hd17.1 (by norm_num)) (imul_px (-178974853/10000000000) (178974853/10000000000) pt296.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2372688907/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801925693/5000000000) := sin_encl2 _ (3835/2048) (iadd (2372688907/2500000000) (4801925693/5000000000) (imul_nn (9546464809/10000000000) (1909628441/2000000000) pt296.2 hd17.1 (by norm_num)) (imul_nx (-55709181/10000000000) (55709181/10000000000) pt296.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1575503951/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-111701443/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2372688907/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4801925693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-1500393/31250000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-208094439/5000000000) := imul_px (-1500393/31250000) (-208094439/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (70723293/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (731679607/5000000000) := imul_nn (70723293/500000000) (731679607/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (469953373/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3396762137/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (330823119/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1385115797/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1141099781/10000000000) (-192754313/2500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (4618439353/2000000000) (38710199101/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-25506681/31250000) (-3537605463/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1723619883/1250000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (30863970923/10000000000) := iadd (1723619883/1250000000) (30863970923/10000000000) (iadd (2743887123/1250000000) (37939181849/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16401900497/5000000000) (23732553427/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-930624677/10000000000) (-542756679/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (1202295981/500000000) (12438553319/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1693890207/2000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (24349811911/10000000000) := isub (1693890207/2000000000) (24349811911/10000000000) (isub (33346557673/10000000000) (48395731531/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (85/128) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (21/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (5462479/400000000) (20161531/1250000000) hM hr17 (by norm_num)
  have u2 := imul_nn (1974657881/1000000000) (2044844433/1000000000) hT hi17 (by norm_num)
  have hY := iadd (3976628157/2000000000) (10304868289/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-268364043/400000000) (-363136481/625000000) hT hr17 (by norm_num)
  have v2 := imul_py (-122899309/2500000000) (-46412161/1000000000) hM hi17 (by norm_num)
  have hYI := isub (-1248995893/2000000000) (-265929323/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2257080079/10000000000) (-1089477539/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-390976243973/2000000000) (-195112037897/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (45807723999/10000000000) (48034362793/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (10150432517/1250000000) (4692944157/500000000) hw hr17 (by norm_num)
  have g2 := imul_nn (1619836543/2500000000) (7029152739/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (21920701577/2500000000) (100888035879/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-461250699/2000000000) (-76258661/400000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-286069344537/10000000000) (-215608841/7812500) hw hi17 (by norm_num)
  have hZI := isub (54734612597/2000000000) (71040719503/2500000000) g3 g4 (by norm_num)
  have hPR2 : (978477113/2500000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (21416949727/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (12470278887/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (28865256929/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (978477113/2500000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (12470278887/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (85/128) (43/64) (14309/1024) (639095/4194304) (978477113/2500000000) (12470278887/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

end RB2_H_c101
end EM

#print axioms EM.RB2_H_c101.tile0
#print axioms EM.RB2_H_c101.tile1
#print axioms EM.RB2_H_c101.tile2
#print axioms EM.RB2_H_c101.tile3
#print axioms EM.RB2_H_c101.tile4
#print axioms EM.RB2_H_c101.tile5
#print axioms EM.RB2_H_c101.tile6
#print axioms EM.RB2_H_c101.tile7
#print axioms EM.RB2_H_c101.tile8
#print axioms EM.RB2_H_c101.tile9
