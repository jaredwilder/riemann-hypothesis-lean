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
namespace RB2_H_c102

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

theorem pt0 : ((-9696309001/10000000000) ≤ Real.cos (1735/512) ∧ Real.cos (1735/512) ≤ (-9696309/10000000)) ∧ ((-1222864647/5000000000) ≤ Real.sin (1735/512) ∧ Real.sin (1735/512) ≤ (-2445729293/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 44 64 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2632725/4194304) :=
  rpow_hi 2 (by norm_num) (43/64) 43 64 (2632725/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1858867707/2000000000) ≤ Real.cos (1415/512) ∧ Real.cos (1415/512) ≤ (-4647169267/5000000000)) ∧ ((230617981/625000000) ≤ Real.sin (1415/512) ∧ Real.sin (1415/512) ≤ (3689887697/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 44 64 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (8019627/16777216) :=
  rpow_hi 3 (by norm_num) (43/64) 43 64 (8019627/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1760289861/2000000000) ≤ Real.cos (1013/2048) ∧ Real.cos (1013/2048) ≤ (4400724653/5000000000)) ∧ ((1186762669/2500000000) ≤ Real.sin (1013/2048) ∧ Real.sin (1013/2048) ≤ (4747050677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 44 64 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (6610145/16777216) :=
  rpow_hi 4 (by norm_num) (43/64) 43 64 (6610145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8930103541/10000000000) ≤ Real.cos (3695/1024) ∧ Real.cos (3695/1024) ≤ (-446505177/500000000)) ∧ ((-4500361181/10000000000) ≤ Real.sin (3695/1024) ∧ Real.sin (3695/1024) ≤ (-225018059/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 44 64 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2844917/8388608) :=
  rpow_hi 5 (by norm_num) (43/64) 43 64 (2844917/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((30982889/31250000) ≤ Real.cos (1575/256) ∧ Real.cos (1575/256) ≤ (9914524481/10000000000)) ∧ ((-1304685527/10000000000) ≤ Real.sin (1575/256) ∧ Real.sin (1575/256) ≤ (-652342763/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 44 64 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1258461/4194304) :=
  rpow_hi 6 (by norm_num) (43/64) 43 64 (1258461/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4342659397/10000000000) ≤ Real.cos (4137/2048) ∧ Real.cos (4137/2048) ≤ (-1085664849/2500000000)) ∧ ((9007847099/10000000000) ≤ Real.sin (4137/2048) ∧ Real.sin (4137/2048) ≤ (90078471/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 44 64 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (4538579/16777216) :=
  rpow_hi 7 (by norm_num) (43/64) 43 64 (4538579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3686578561/5000000000) ≤ Real.cos (7953/2048) ∧ Real.cos (7953/2048) ≤ (-7373157121/10000000000)) ∧ ((-337774163/500000000) ≤ Real.sin (7953/2048) ∧ Real.sin (7953/2048) ≤ (-6755483259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 44 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 8 (by norm_num) (43/64) 43 64 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3636797881/5000000000) ≤ Real.cos (11319/2048) ∧ Real.cos (11319/2048) ≤ (7273595763/10000000000)) ∧ ((-343128273/500000000) ≤ Real.sin (11319/2048) ∧ Real.sin (11319/2048) ≤ (-6862565459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 44 64 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1916719/8388608) :=
  rpow_hi 9 (by norm_num) (43/64) 43 64 (1916719/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((7558354481/10000000000) ≤ Real.cos (731/1024) ∧ Real.cos (731/1024) ≤ (3779177241/5000000000)) ∧ ((6547616171/10000000000) ≤ Real.sin (731/1024) ∧ Real.sin (731/1024) ≤ (1636904043/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 44 64 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3571455/16777216) :=
  rpow_hi 10 (by norm_num) (43/64) 43 64 (3571455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4450113/9765625) ≤ Real.cos (2093/1024) ∧ Real.cos (2093/1024) ≤ (-4556915711/10000000000)) ∧ ((278168043/312500000) ≤ Real.sin (2093/1024) ∧ Real.sin (2093/1024) ≤ (8901377377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 44 64 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3349921/16777216) :=
  rpow_hi 11 (by norm_num) (43/64) 43 64 (3349921/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9931973333/10000000000) ≤ Real.cos (6673/2048) ∧ Real.cos (6673/2048) ≤ (-2482993333/2500000000)) ∧ ((-1164433653/10000000000) ≤ Real.sin (6673/2048) ∧ Real.sin (6673/2048) ≤ (-291108413/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 44 64 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (197481/1048576) :=
  rpow_hi 12 (by norm_num) (43/64) 43 64 (197481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3310244073/10000000000) ≤ Real.cos (35/8) ∧ Real.cos (35/8) ≤ (-413780509/1250000000)) ∧ ((-2359055481/2500000000) ≤ Real.sin (35/8) ∧ Real.sin (35/8) ≤ (-9436221923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (11/16) 44 64 (1438313/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (748565/4194304) :=
  rpow_hi 13 (by norm_num) (43/64) 43 64 (748565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((401099857/625000000) ≤ Real.cos (5539/1024) ∧ Real.cos (5539/1024) ≤ (6417597713/10000000000)) ∧ ((-7669057283/10000000000) ≤ Real.sin (5539/1024) ∧ Real.sin (5539/1024) ≤ (-3834528641/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (11/16) 44 64 (2733735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2848823/16777216) :=
  rpow_hi 14 (by norm_num) (43/64) 43 64 (2848823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4980269547/5000000000) ≤ Real.cos (91/1024) ∧ Real.cos (91/1024) ≤ (1992107819/2000000000)) ∧ ((11093783/125000000) ≤ Real.sin (91/1024) ∧ Real.sin (91/1024) ≤ (887502641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (11/16) 44 64 (1303547/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2719781/16777216) :=
  rpow_hi 15 (by norm_num) (43/64) 43 64 (2719781/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2746550987/5000000000) ≤ Real.cos (1013/1024) ∧ Real.cos (1013/1024) ≤ (219724079/400000000)) ∧ ((1044523147/1250000000) ≤ Real.sin (1013/1024) ∧ Real.sin (1013/1024) ≤ (8356185177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (1246973/8388608) ≤ (((16:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (11/16) 44 64 (1246973/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2604367/16777216) :=
  rpow_hi 16 (by norm_num) (43/64) 43 64 (2604367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-261102949/1000000000) ≤ Real.cos (1879/1024) ∧ Real.cos (1879/1024) ≤ (-2611029489/10000000000)) ∧ ((4826554801/5000000000) ≤ Real.sin (1879/1024) ∧ Real.sin (1879/1024) ≤ (9653109603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (299017/2097152) ≤ (((17:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (11/16) 44 64 (299017/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2500417/16777216) :=
  rpow_hi 17 (by norm_num) (43/64) 43 64 (2500417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-1746678719/2000000000) ≤ Real.cos (337/128) ∧ Real.cos (337/128) ≤ (-4366696797/5000000000)) ∧ ((608890337/1250000000) ≤ Real.sin (337/128) ∧ Real.sin (337/128) ≤ (4871122697/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (574989/4194304) ≤ (((18:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (11/16) 44 64 (574989/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2406213/16777216) :=
  rpow_hi 18 (by norm_num) (43/64) 43 64 (2406213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-1212485151/1250000000) ≤ Real.cos (6937/2048) ∧ Real.cos (6937/2048) ≤ (-9699881207/10000000000)) ∧ ((-2431523097/10000000000) ≤ Real.sin (6937/2048) ∧ Real.sin (6937/2048) ≤ (-303940387/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2216033/16777216) ≤ (((19:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (11/16) 44 64 (2216033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2320373/16777216) :=
  rpow_hi 19 (by norm_num) (43/64) 43 64 (2320373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2861720551/5000000000) ≤ Real.cos (8403/2048) ∧ Real.cos (8403/2048) ≤ (-5723441101/10000000000)) ∧ ((-1640027097/2000000000) ≤ Real.sin (8403/2048) ∧ Real.sin (8403/2048) ≤ (-2050033871/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2139249/16777216) ≤ (((20:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 20 (by norm_num) (11/16) 44 64 (2139249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2241769/16777216) :=
  rpow_hi 20 (by norm_num) (43/64) 43 64 (2241769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((356210119/5000000000) ≤ Real.cos (9797/2048) ∧ Real.cos (9797/2048) ≤ (712420239/10000000000)) ∧ ((-9974590589/10000000000) ≤ Real.sin (9797/2048) ∧ Real.sin (9797/2048) ≤ (-2493647647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2068681/16777216) ≤ (((21:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 21 (by norm_num) (11/16) 44 64 (2068681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2169473/16777216) :=
  rpow_hi 21 (by norm_num) (43/64) 43 64 (2169473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-9673202181/10000000000) ≤ Real.cos (6959/2048) ∧ Real.cos (6959/2048) ≤ (-483660109/500000000)) ∧ ((-507115749/2000000000) ≤ Real.sin (6959/2048) ∧ Real.sin (6959/2048) ≤ (-316947343/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (5237011/8388608) ≤ (((2:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (87/128) 87 128 (5237011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((2:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2632725/4194304) :=
  rpow_hi 2 (by norm_num) (43/64) 86 128 (2632725/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-4672827193/5000000000) ≤ Real.cos (5689/2048) ∧ Real.cos (5689/2048) ≤ (-1869130877/2000000000)) ∧ ((711582577/2000000000) ≤ Real.sin (5689/2048) ∧ Real.sin (5689/2048) ≤ (1778956443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (7951085/16777216) ≤ (((3:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (87/128) 87 128 (7951085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((3:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (8019627/16777216) :=
  rpow_hi 3 (by norm_num) (43/64) 86 128 (8019627/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((68080121/78125000) ≤ Real.cos (525/1024) ∧ Real.cos (525/1024) ≤ (8714255489/10000000000)) ∧ ((4905277899/10000000000) ≤ Real.sin (525/1024) ∧ Real.sin (525/1024) ≤ (49052779/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (817367/2097152) ≤ (((4:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (87/128) 87 128 (817367/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((4:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (6610145/16777216) :=
  rpow_hi 4 (by norm_num) (43/64) 86 128 (6610145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-1766730439/2000000000) ≤ Real.cos (7433/2048) ∧ Real.cos (7433/2048) ≤ (-4416826097/5000000000)) ∧ ((-1171713193/2500000000) ≤ Real.sin (7433/2048) ∧ Real.sin (7433/2048) ≤ (-4686852771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (5618735/16777216) ≤ (((5:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (87/128) 87 128 (5618735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((5:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2844917/8388608) :=
  rpow_hi 5 (by norm_num) (43/64) 86 128 (2844917/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((9942377267/10000000000) ≤ Real.cos (1581/256) ∧ Real.cos (1581/256) ≤ (2485594317/2500000000)) ∧ ((-1071976807/10000000000) ≤ Real.sin (1581/256) ∧ Real.sin (1581/256) ≤ (-535988403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (4963865/16777216) ≤ (((6:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (87/128) 87 128 (4963865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((6:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1258461/4194304) :=
  rpow_hi 6 (by norm_num) (43/64) 86 128 (1258461/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-142946641/312500000) ≤ Real.cos (2095/1024) ∧ Real.cos (2095/1024) ≤ (-4574292511/10000000000)) ∧ ((4446230089/5000000000) ≤ Real.sin (2095/1024) ∧ Real.sin (2095/1024) ≤ (8892460179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2235049/8388608) ≤ (((7:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (87/128) 87 128 (2235049/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((7:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (4538579/16777216) :=
  rpow_hi 7 (by norm_num) (43/64) 86 128 (4538579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-7182307053/10000000000) ≤ Real.cos (4005/1024) ∧ Real.cos (4005/1024) ≤ (-1795576763/2500000000)) ∧ ((-6958050403/10000000000) ≤ Real.sin (4005/1024) ∧ Real.sin (4005/1024) ≤ (-3479025201/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1020565/4194304) ≤ (((8:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (87/128) 87 128 (1020565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((8:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 8 (by norm_num) (43/64) 86 128 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((373574873/500000000) ≤ Real.cos (11379/2048) ∧ Real.cos (11379/2048) ≤ (7471497461/10000000000)) ∧ ((-6646557433/10000000000) ≤ Real.sin (11379/2048) ∧ Real.sin (11379/2048) ≤ (-830819679/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (3768191/16777216) ≤ (((9:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (87/128) 87 128 (3768191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((9:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1916719/8388608) :=
  rpow_hi 9 (by norm_num) (43/64) 86 128 (1916719/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((1839175657/2500000000) ≤ Real.cos (381/512) ∧ Real.cos (381/512) ≤ (7356702629/10000000000)) ∧ ((169334961/250000000) ≤ Real.sin (381/512) ∧ Real.sin (381/512) ≤ (6773398441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (1753889/8388608) ≤ (((10:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (87/128) 87 128 (1753889/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((10:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3571455/16777216) :=
  rpow_hi 10 (by norm_num) (43/64) 86 128 (3571455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-2418543881/5000000000) ≤ Real.cos (4251/2048) ∧ Real.cos (4251/2048) ≤ (-4837087761/10000000000)) ∧ ((8752290099/10000000000) ≤ Real.sin (4251/2048) ∧ Real.sin (4251/2048) ≤ (87522901/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (51371/262144) ≤ (((11:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (87/128) 87 128 (51371/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((11:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3349921/16777216) :=
  rpow_hi 11 (by norm_num) (43/64) 86 128 (3349921/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-4944285717/5000000000) ≤ Real.cos (1685/512) ∧ Real.cos (1685/512) ≤ (-9888571433/10000000000)) ∧ ((-297735117/2000000000) ≤ Real.sin (1685/512) ∧ Real.sin (1685/512) ≤ (-5815139/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (3098943/16777216) ≤ (((12:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (87/128) 87 128 (3098943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((12:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (197481/1048576) :=
  rpow_hi 12 (by norm_num) (43/64) 86 128 (197481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-149525303/500000000) ≤ Real.cos (9029/2048) ∧ Real.cos (9029/2048) ≤ (-2990506059/10000000000)) ∧ ((-9542372531/10000000000) ≤ Real.sin (9029/2048) ∧ Real.sin (9029/2048) ≤ (-954237253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (733713/4194304) ≤ (((13:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (87/128) 87 128 (733713/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((13:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (748565/4194304) :=
  rpow_hi 13 (by norm_num) (43/64) 86 128 (748565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((667955893/1000000000) ≤ Real.cos (11149/2048) ∧ Real.cos (11149/2048) ≤ (6679558931/10000000000)) ∧ ((-7442008633/10000000000) ≤ Real.sin (11149/2048) ∧ Real.sin (11149/2048) ≤ (-930251079/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (697671/4194304) ≤ (((14:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (87/128) 87 128 (697671/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((14:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2848823/16777216) :=
  rpow_hi 14 (by norm_num) (43/64) 86 128 (2848823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((2480646063/2500000000) ≤ Real.cos (255/2048) ∧ Real.cos (255/2048) ≤ (9922584253/10000000000)) ∧ ((124190247/1000000000) ≤ Real.sin (255/2048) ∧ Real.sin (255/2048) ≤ (1241902471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (2662839/16777216) ≤ (((15:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (87/128) 87 128 (2662839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((15:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2719781/16777216) :=
  rpow_hi 15 (by norm_num) (43/64) 86 128 (2719781/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 88 128 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((2:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (10474027/16777216) :=
  rpow_hi 2 (by norm_num) (87/128) 87 128 (10474027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 88 128 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((3:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (3975545/8388608) :=
  rpow_hi 3 (by norm_num) (87/128) 87 128 (3975545/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 88 128 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((4:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (6538941/16777216) :=
  rpow_hi 4 (by norm_num) (87/128) 87 128 (6538941/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 88 128 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((5:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (1404685/4194304) :=
  rpow_hi 5 (by norm_num) (87/128) 87 128 (1404685/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 88 128 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((6:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (2481935/8388608) :=
  rpow_hi 6 (by norm_num) (87/128) 87 128 (2481935/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 88 128 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((7:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (4470103/16777216) :=
  rpow_hi 7 (by norm_num) (87/128) 87 128 (4470103/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 88 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((8:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (4082265/16777216) :=
  rpow_hi 8 (by norm_num) (87/128) 87 128 (4082265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 88 128 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((9:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (942049/4194304) :=
  rpow_hi 9 (by norm_num) (87/128) 87 128 (942049/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 88 128 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((10:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (3507783/16777216) :=
  rpow_hi 10 (by norm_num) (87/128) 87 128 (3507783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 88 128 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((11:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (3287749/16777216) :=
  rpow_hi 11 (by norm_num) (87/128) 87 128 (3287749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 88 128 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((12:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (774737/4194304) :=
  rpow_hi 12 (by norm_num) (87/128) 87 128 (774737/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (11/16) 88 128 (1438313/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((13:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (2934857/16777216) :=
  rpow_hi 13 (by norm_num) (87/128) 87 128 (2934857/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (11/16) 88 128 (2733735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((14:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (2790689/16777216) :=
  rpow_hi 14 (by norm_num) (87/128) 87 128 (2790689/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (11/16) 88 128 (1303547/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((15:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (665711/4194304) :=
  rpow_hi 15 (by norm_num) (87/128) 87 128 (665711/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((-2412315701/2500000000) ≤ Real.cos (3489/1024) ∧ Real.cos (3489/1024) ≤ (-9649262803/10000000000)) ∧ ((-2625209963/10000000000) ≤ Real.sin (3489/1024) ∧ Real.sin (3489/1024) ≤ (-1312604981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (2647019/4194304) ≤ (((2:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (85/128) 85 128 (2647019/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 84 128 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-375870709/400000000) ≤ Real.cos (5719/2048) ∧ Real.cos (5719/2048) ≤ (-2349191931/2500000000)) ∧ ((342063683/1000000000) ≤ Real.sin (5719/2048) ∧ Real.sin (5719/2048) ≤ (3420636831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (4044375/8388608) ≤ (((3:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (85/128) 85 128 (4044375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 84 128 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((8621744799/10000000000) ≤ Real.cos (17/32) ∧ Real.cos (17/32) ≤ (10777181/12500000)) ∧ ((1266528637/2500000000) ≤ Real.sin (17/32) ∧ Real.sin (17/32) ≤ (5066114549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (835265/2097152) ≤ (((4:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (85/128) 85 128 (835265/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 84 128 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((-4365463603/5000000000) ≤ Real.cos (7477/2048) ∧ Real.cos (7477/2048) ≤ (-1746185441/2000000000)) ∧ ((-1218885509/2500000000) ≤ Real.sin (7477/2048) ∧ Real.sin (7477/2048) ≤ (-975108407/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (5761823/16777216) ≤ (((5:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (85/128) 85 128 (5761823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 84 128 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt142 : ((2491294279/2500000000) ≤ Real.cos (12697/2048) ∧ Real.cos (12697/2048) ≤ (9965177117/10000000000)) ∧ ((-16676271/200000000) ≤ Real.sin (12697/2048) ∧ Real.sin (12697/2048) ≤ (-833813549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp143 : (5104799/16777216) ≤ (((6:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (85/128) 85 128 (5104799/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 84 128 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt145 : ((-4798578967/10000000000) ≤ Real.cos (2121/1024) ∧ Real.cos (2121/1024) ≤ (-2399289483/5000000000)) ∧ ((2193365563/2500000000) ≤ Real.sin (2121/1024) ∧ Real.sin (2121/1024) ≤ (8773462253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (2304049/8388608) ≤ (((7:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (85/128) 85 128 (2304049/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 84 128 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt148 : ((-3494693351/5000000000) ≤ Real.cos (4033/1024) ∧ Real.cos (4033/1024) ≤ (-6989386701/10000000000)) ∧ ((-7151816101/10000000000) ≤ Real.sin (4033/1024) ∧ Real.sin (4033/1024) ≤ (-71518161/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (1054269/4194304) ≤ (((8:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (85/128) 85 128 (1054269/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 84 128 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((3829924367/5000000000) ≤ Real.cos (5719/1024) ∧ Real.cos (5719/1024) ≤ (1531969747/2000000000)) ∧ ((-1285717191/2000000000) ≤ Real.sin (5719/1024) ∧ Real.sin (5719/1024) ≤ (-3214292977/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (1949903/8388608) ≤ (((9:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (85/128) 85 128 (1949903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 84 128 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt154 : ((3572446811/5000000000) ≤ Real.cos (1587/2048) ∧ Real.cos (1587/2048) ≤ (7144893623/10000000000)) ∧ ((6996463043/10000000000) ≤ Real.sin (1587/2048) ∧ Real.sin (1587/2048) ≤ (1749115761/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp155 : (1818139/8388608) ≤ (((10:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (85/128) 85 128 (1818139/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 84 128 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt157 : ((-2556193867/5000000000) ≤ Real.cos (1079/512) ∧ Real.cos (1079/512) ≤ (-5112387733/10000000000)) ∧ ((4297193609/5000000000) ≤ Real.sin (1079/512) ∧ Real.sin (1079/512) ≤ (8594387219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp158 : (3413263/16777216) ≤ (((11:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (85/128) 85 128 (3413263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((11:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3477813/16777216) :=
  rpow_hi 11 (by norm_num) (21/32) 84 128 (3477813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt160 : ((-1229323391/1250000000) ≤ Real.cos (6807/2048) ∧ Real.cos (6807/2048) ≤ (-9834587127/10000000000)) ∧ ((-1811324387/10000000000) ≤ Real.sin (6807/2048) ∧ Real.sin (6807/2048) ≤ (-905662193/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp161 : (3221631/16777216) ≤ (((12:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (85/128) 85 128 (3221631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((12:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3284789/16777216) :=
  rpow_hi 12 (by norm_num) (21/32) 84 128 (3284789/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt163 : ((-2662667589/10000000000) ≤ Real.cos (9099/2048) ∧ Real.cos (9099/2048) ≤ (-665666897/2500000000)) ∧ ((-75304639/78125000) ≤ Real.sin (9099/2048) ∧ Real.sin (9099/2048) ≤ (-9638993791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp164 : (1527431/8388608) ≤ (((13:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (85/128) 85 128 (1527431/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((13:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3116699/16777216) :=
  rpow_hi 13 (by norm_num) (21/32) 84 128 (3116699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt166 : ((1733373251/2500000000) ≤ Real.cos (2805/512) ∧ Real.cos (2805/512) ≤ (1386698601/2000000000)) ∧ ((-7206016567/10000000000) ≤ Real.sin (2805/512) ∧ Real.sin (2805/512) ≤ (-3603008283/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp167 : (727041/4194304) ≤ (((14:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (85/128) 85 128 (727041/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((14:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2968751/16777216) :=
  rpow_hi 14 (by norm_num) (21/32) 84 128 (2968751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt169 : ((4936011889/5000000000) ≤ Real.cos (41/256) ∧ Real.cos (41/256) ≤ (9872023779/10000000000)) ∧ ((1594724589/10000000000) ≤ Real.sin (41/256) ∧ Real.sin (41/256) ≤ (159472459/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp170 : (2777931/16777216) ≤ (((15:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (85/128) 85 128 (2777931/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((15:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1418667/8388608) :=
  rpow_hi 15 (by norm_num) (21/32) 84 128 (1418667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt172 : ((4866896677/10000000000) ≤ Real.cos (17/16) ∧ Real.cos (17/16) ≤ (2433448339/5000000000)) ∧ ((8735749351/10000000000) ≤ Real.sin (17/16) ∧ Real.sin (17/16) ≤ (1091968669/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp173 : (1330695/8388608) ≤ (((16:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (85/128) 85 128 (1330695/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((16:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 16 (by norm_num) (21/32) 84 128 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt175 : ((-3324231153/10000000000) ≤ Real.cos (3911/2048) ∧ Real.cos (3911/2048) ≤ (-207764447/625000000)) ∧ ((9431303581/10000000000) ≤ Real.sin (3911/2048) ∧ Real.sin (3911/2048) ≤ (4715651791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp176 : (2556375/16777216) ≤ (((17:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (85/128) 85 128 (2556375/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((17:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1306797/8388608) :=
  rpow_hi 17 (by norm_num) (21/32) 84 128 (1306797/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt178 : ((-9078753439/10000000000) ≤ Real.cos (1387/512) ∧ Real.cos (1387/512) ≤ (-4539376719/5000000000)) ∧ ((16376571/39062500) ≤ Real.sin (1387/512) ∧ Real.sin (1387/512) ≤ (4192402177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (2461161/16777216) ≤ (((18:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (85/128) 85 128 (2461161/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((18:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1258687/8388608) :=
  rpow_hi 18 (by norm_num) (21/32) 84 128 (1258687/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt181 : ((-2370519293/2500000000) ≤ Real.cos (887/256) ∧ Real.cos (887/256) ≤ (-9482077171/10000000000)) ∧ ((-3176509487/10000000000) ≤ Real.sin (887/256) ∧ Real.sin (887/256) ≤ (-1588254743/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp182 : (2374363/16777216) ≤ (((19:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (85/128) 85 128 (2374363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((19:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (607405/4194304) :=
  rpow_hi 19 (by norm_num) (21/32) 84 128 (607405/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (43/64) 86 128 (10530895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((2:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (10588081/16777216) :=
  rpow_hi 2 (by norm_num) (85/128) 85 128 (10588081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (43/64) 86 128 (4009811/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((3:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (8088755/16777216) :=
  rpow_hi 3 (by norm_num) (85/128) 85 128 (8088755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (43/64) 86 128 (1652535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((4:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (6682125/16777216) :=
  rpow_hi 4 (by norm_num) (85/128) 85 128 (6682125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (43/64) 86 128 (5689829/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((5:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (1440457/4194304) :=
  rpow_hi 5 (by norm_num) (85/128) 85 128 (1440457/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (43/64) 86 128 (5033839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((6:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (1276201/4194304) :=
  rpow_hi 6 (by norm_num) (85/128) 85 128 (1276201/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (43/64) 86 128 (2269287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((7:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (4608103/16777216) :=
  rpow_hi 7 (by norm_num) (85/128) 85 128 (4608103/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (43/64) 86 128 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((8:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (4217081/16777216) :=
  rpow_hi 8 (by norm_num) (85/128) 85 128 (4217081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (43/64) 86 128 (3833433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((9:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (3899811/16777216) :=
  rpow_hi 9 (by norm_num) (85/128) 85 128 (3899811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (43/64) 86 128 (1785725/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((10:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (3636283/16777216) :=
  rpow_hi 10 (by norm_num) (85/128) 85 128 (3636283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (43/64) 86 128 (837479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((11:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (853317/4194304) :=
  rpow_hi 11 (by norm_num) (85/128) 85 128 (853317/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (43/64) 86 128 (3159691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((12:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (805409/4194304) :=
  rpow_hi 12 (by norm_num) (85/128) 85 128 (805409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (43/64) 86 128 (2994255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((13:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (3054867/16777216) :=
  rpow_hi 13 (by norm_num) (85/128) 85 128 (3054867/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (43/64) 86 128 (1424409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((14:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (2908169/16777216) :=
  rpow_hi 14 (by norm_num) (85/128) 85 128 (2908169/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (43/64) 86 128 (84993/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((15:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (173621/1048576) :=
  rpow_hi 15 (by norm_num) (85/128) 85 128 (173621/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (1302181/8388608) ≤ (((16:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (43/64) 86 128 (1302181/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((16:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (2661395/16777216) :=
  rpow_hi 16 (by norm_num) (85/128) 85 128 (2661395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (625103/4194304) ≤ (((17:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (43/64) 86 128 (625103/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((17:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (639095/4194304) :=
  rpow_hi 17 (by norm_num) (85/128) 85 128 (639095/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt216 : ((-962449293/1000000000) ≤ Real.cos (6997/2048) ∧ Real.cos (6997/2048) ≤ (-9624492929/10000000000)) ∧ ((-2714615233/10000000000) ≤ Real.sin (6997/2048) ∧ Real.sin (6997/2048) ≤ (-42415863/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((-2361466193/2500000000) ≤ Real.cos (5749/2048) ∧ Real.cos (5749/2048) ≤ (-9445864771/10000000000)) ∧ ((8206567/25000000) ≤ Real.sin (5749/2048) ∧ Real.sin (5749/2048) ≤ (3282626801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((1705763257/2000000000) ≤ Real.cos (1125/2048) ∧ Real.cos (1125/2048) ≤ (4264408143/5000000000)) ∧ ((81578801/156250000) ≤ Real.sin (1125/2048) ∧ Real.sin (1125/2048) ≤ (1044208653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((-8626643007/10000000000) ≤ Real.cos (235/64) ∧ Real.cos (235/64) ≤ (-4313321503/5000000000)) ∧ ((-1264442329/2500000000) ≤ Real.sin (235/64) ∧ Real.sin (235/64) ≤ (-1011553863/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((499099047/500000000) ≤ Real.cos (12745/2048) ∧ Real.cos (12745/2048) ≤ (9981980941/10000000000)) ∧ ((-60004709/1000000000) ≤ Real.sin (12745/2048) ∧ Real.sin (12745/2048) ≤ (-600047089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((-200959779/400000000) ≤ Real.cos (4295/2048) ∧ Real.cos (4295/2048) ≤ (-2511997237/5000000000)) ∧ ((864635643/1000000000) ≤ Real.sin (4295/2048) ∧ Real.sin (4295/2048) ≤ (8646356431/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((-6791240847/10000000000) ≤ Real.cos (4061/1024) ∧ Real.cos (4061/1024) ≤ (-3395620423/5000000000)) ∧ ((-3670117429/5000000000) ≤ Real.sin (4061/1024) ∧ Real.sin (4061/1024) ≤ (-7340234857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((784184327/1000000000) ≤ Real.cos (11497/2048) ∧ Real.cos (11497/2048) ≤ (7841843271/10000000000)) ∧ ((-6205279537/10000000000) ≤ Real.sin (11497/2048) ∧ Real.sin (11497/2048) ≤ (-387829971/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((3464922579/5000000000) ≤ Real.cos (1649/2048) ∧ Real.cos (1649/2048) ≤ (6929845159/10000000000)) ∧ ((3604762339/5000000000) ≤ Real.sin (1649/2048) ∧ Real.sin (1649/2048) ≤ (7209524679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-5378422543/10000000000) ≤ Real.cos (1095/512) ∧ Real.cos (1095/512) ≤ (-2689211271/5000000000)) ∧ ((8430454967/10000000000) ≤ Real.sin (1095/512) ∧ Real.sin (1095/512) ≤ (1053806871/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-1954015637/2000000000) ≤ Real.cos (3437/1024) ∧ Real.cos (3437/1024) ≤ (-1221259773/1250000000)) ∧ ((-2132034773/10000000000) ≤ Real.sin (3437/1024) ∧ Real.sin (3437/1024) ≤ (-533008693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((-23364667/100000000) ≤ Real.cos (573/128) ∧ Real.cos (573/128) ≤ (-2336466699/10000000000)) ∧ ((-9723215691/10000000000) ≤ Real.sin (573/128) ∧ Real.sin (573/128) ≤ (-972321569/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((897811627/1250000000) ≤ Real.cos (2823/512) ∧ Real.cos (2823/512) ≤ (7182493017/10000000000)) ∧ ((-6957858441/10000000000) ≤ Real.sin (2823/512) ∧ Real.sin (2823/512) ≤ (-173946461/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((613057619/625000000) ≤ Real.cos (401/2048) ∧ Real.cos (401/2048) ≤ (1961784381/2000000000)) ∧ ((1945520773/10000000000) ≤ Real.sin (401/2048) ∧ Real.sin (401/2048) ≤ (972760387/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((2274070723/5000000000) ≤ Real.cos (1125/1024) ∧ Real.cos (1125/1024) ≤ (4548141447/10000000000)) ∧ ((8905863763/10000000000) ≤ Real.sin (1125/1024) ∧ Real.sin (1125/1024) ≤ (2226465941/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-735278653/2000000000) ≤ Real.cos (997/512) ∧ Real.cos (997/512) ≤ (-229774579/625000000)) ∧ ((9299684541/10000000000) ≤ Real.sin (997/512) ∧ Real.sin (997/512) ≤ (4649842271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-4615901331/5000000000) ≤ Real.cos (2813/1024) ∧ Real.cos (2813/1024) ≤ (-9231802661/10000000000)) ∧ ((3843672673/10000000000) ≤ Real.sin (2813/1024) ∧ Real.sin (2813/1024) ≤ (1921836337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((-1870504507/2000000000) ≤ Real.cos (7175/2048) ∧ Real.cos (7175/2048) ≤ (-4676261267/5000000000)) ∧ ((-1769909761/5000000000) ≤ Real.sin (7175/2048) ∧ Real.sin (7175/2048) ≤ (-3539819521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-943364419/2000000000) ≤ Real.cos (8645/2048) ∧ Real.cos (8645/2048) ≤ (-2358411047/5000000000)) ∧ ((-8817686167/10000000000) ≤ Real.sin (8645/2048) ∧ Real.sin (8645/2048) ≤ (-4408843083/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp235 : (2294849/16777216) ≤ (((20:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (85/128) 85 128 (2294849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((20:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2349197/16777216) :=
  rpow_hi 20 (by norm_num) (21/32) 84 128 (2349197/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt237 : ((1907321107/10000000000) ≤ Real.cos (2511/512) ∧ Real.cos (2511/512) ≤ (476830277/2500000000)) ∧ ((-2454105313/2500000000) ≤ Real.sin (2511/512) ∧ Real.sin (2511/512) ≤ (-9816421251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp238 : (277711/2097152) ≤ (((21:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (85/128) 85 128 (277711/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((21:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2275171/16777216) :=
  rpow_hi 21 (by norm_num) (21/32) 84 128 (2275171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (37597/262144) ≤ (((18:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (43/64) 86 128 (37597/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((18:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (1230583/8388608) :=
  rpow_hi 18 (by norm_num) (85/128) 85 128 (1230583/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (637139/4194304) ≤ (((16:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (87/128) 87 128 (637139/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((16:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2604367/16777216) :=
  rpow_hi 16 (by norm_num) (43/64) 86 128 (2604367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (2445675/16777216) ≤ (((17:ℕ)):ℝ)^(-((87/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (87/128) 87 128 (2445675/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((17:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2500417/16777216) :=
  rpow_hi 17 (by norm_num) (43/64) 86 128 (2500417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (2474882008185959487/256000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3548257/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1735/512) (5023/1048576) (by norm_num) hx2
  have hc2r : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9684481957/10000000000) := cos_encl2 _ (1735/512) (isub (-9708024793/10000000000) (-9684481957/10000000000) (imul_py (-9696309001/10000000000) (-9696197749/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-732237/625000000) (732237/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199626471/5000000000) := sin_encl2 _ (1735/512) (iadd (-2492177583/10000000000) (-1199626471/5000000000) (imul_py (-1222864647/5000000000) (-2445701231/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-46448289/10000000000) (46448289/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9684481957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1199626471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3046817729/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3006686707/5000000000) := imul_px (-3046817729/5000000000) (-3006686707/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1564316327/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-372441291/2500000000) := imul_px (-1564316327/10000000000) (-372441291/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1953182271/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1993313293/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1564316327/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-372441291/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (3922595176686159049/256000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2890153/1048576) (2905687/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1415/512) (7767/1048576) (by norm_num) hx3
  have hc3r : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4633375933/5000000000) := cos_encl2 _ (1415/512) (isub (-9321670229/10000000000) (-4633375933/5000000000) (imul_py (-1858867707/2000000000) (-232352089/250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13665847/5000000000) (13665847/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879366307/5000000000) := sin_encl2 _ (1415/512) (iadd (3620941553/10000000000) (1879366307/5000000000) (imul_nn (368978647/1000000000) (3689887697/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-68844917/10000000000) (68844917/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4633375933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1879366307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-891164759/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4354181689/10000000000) := imul_px (-891164759/2000000000) (-4354181689/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1701376883/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1796700571/10000000000) := imul_nn (1701376883/10000000000) (1796700571/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-549459253/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-367555103/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (34265139/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (306935407/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (4949764016375239539/256000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (528273/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1013/2048) (9617/1048576) (by norm_num) hx4
  have hc4r : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1768997363/2000000000) := cos_encl2 _ (1013/2048) (isub (8757541623/10000000000) (1768997363/2000000000) (imul_nn (2200269783/2500000000) (4400724653/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-43537509/10000000000) (43537509/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2413886523/5000000000) := sin_encl2 _ (1013/2048) (iadd (933225731/2000000000) (2413886523/5000000000) (imul_nn (296678189/625000000) (4747050677/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-80722369/10000000000) (80722369/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1768997363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2413886523/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (844123203/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3484883629/10000000000) := imul_nn (844123203/2500000000) (3484883629/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (359807593/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (951060053/5000000000) := imul_nn (359807593/2000000000) (951060053/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2827033559/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1558664263/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1936098521/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2209055513/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (11492996132685245547/512000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3794899/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3695/1024) (11219/1048576) (by norm_num) hx5
  have hc5r : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776288363/2000000000) := cos_encl2 _ (3695/1024) (isub (-8978254131/10000000000) (-1776288363/2000000000) (imul_py (-8930103541/10000000000) (-1785918481/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-4815059/1000000000) (4815059/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2202278991/5000000000) := sin_encl2 _ (3695/1024) (iadd (-459590679/1000000000) (-2202278991/5000000000) (imul_py (-4500361181/10000000000) (-4500103591/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-95545609/10000000000) (95545609/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776288363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2202278991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-190305619/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1468626781/5000000000) := imul_px (-190305619/625000000) (-1468626781/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-311731657/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1456667047/10000000000) := imul_px (-311731657/2000000000) (-1456667047/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-43571269/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (45018741/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (94360059/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (376194233/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (12794954369750871061/512000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201211/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (1575/256) (389/32768) (by norm_num) hx6
  have hc6r : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2482503211/2500000000) := cos_encl2 _ (1575/256) (isub (1237292187/1250000000) (2482503211/2500000000) (imul_nn (9913825859/10000000000) (9914524481/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-15488363/10000000000) (15488363/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186894921/10000000000) := sin_encl2 _ (1575/256) (iadd (-711192099/5000000000) (-1186894921/10000000000) (imul_py (-1304685527/10000000000) (-163074199/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-117698671/10000000000) (117698671/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2482503211/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186894921/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2887906179/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (595881171/2000000000) := imul_nn (2887906179/10000000000) (595881171/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-426772843/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-86571133/2500000000) := imul_px (-426772843/10000000000) (-86571133/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1335024917/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3159480819/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-49332607/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (203051967/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (13895744374397320439/512000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104487/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4137/2048) (13657/1048576) (by norm_num) hx7
  have hc7r : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224969891/10000000000) := cos_encl2 _ (4137/2048) (isub (-1114995143/2500000000) (-4224969891/10000000000) (imul_py (-4342659397/10000000000) (-2171145533/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-4692847/400000000) (4692847/400000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (906440733/1000000000) := sin_encl2 _ (4137/2048) (iadd (4475261427/5000000000) (906440733/1000000000) (imul_nn (2251770771/2500000000) (90078471/100000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5656023/1000000000) (5656023/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4224969891/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (906440733/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-7540723/62500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-138588913/1250000000) := imul_px (-7540723/62500000) (-138588913/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2348784991/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1226053499/5000000000) := imul_nn (2348784991/10000000000) (1226053499/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (731767077/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (410153903/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (71857887/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (714552733/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (14849292049129032041/512000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057359/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7953/2048) (14577/1048576) (by norm_num) hx8
  have hc8r : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-454908243/625000000) := cos_encl2 _ (7953/2048) (isub (-1493413979/2000000000) (-454908243/625000000) (imul_py (-3686578561/5000000000) (-7372444661/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-93912773/10000000000) (93912773/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1663082747/2500000000) := sin_encl2 _ (7953/2048) (iadd (-1714495689/2500000000) (-1663082747/2500000000) (imul_py (-337774163/500000000) (-1688707621/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-12812437/1250000000) (12812437/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-454908243/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1663082747/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1846660009/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-871242759/5000000000) := imul_px (-1846660009/10000000000) (-871242759/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-848014193/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-796286297/5000000000) := imul_px (-848014193/5000000000) (-796286297/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-76625171/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (308283997/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (301711999/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (632819169/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (3922595176687815761/128000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5779965/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11319/2048) (15363/1048576) (by norm_num) hx9
  have hc9r : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7374141259/10000000000) := cos_encl2 _ (11319/2048) (isub (1793067397/2500000000) (7374141259/10000000000) (imul_nn (1818203771/2500000000) (7273595763/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-12568187/1250000000) (12568187/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377630637/5000000000) := sin_encl2 _ (11319/2048) (iadd (-6969133083/10000000000) (-3377630637/5000000000) (imul_py (-343128273/500000000) (-6861828897/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-106567623/10000000000) (106567623/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7374141259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377630637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (791743687/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (842461387/5000000000) := imul_nn (791743687/5000000000) (842461387/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1592382169/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-298284129/2000000000) := imul_px (-1592382169/10000000000) (-298284129/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1200361519/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1993206771/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-988958171/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-225782307/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (1644276014906379851/51200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (45779/65536) (47789/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (731/1024) (1005/65536) (by norm_num) hx10
  have hc10r : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (47867267/62500000) := cos_encl2 _ (731/1024) (isub (7457057513/10000000000) (47867267/62500000) (imul_nn (7557465751/10000000000) (3779177241/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-50204119/5000000000) (50204119/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3331762083/5000000000) := sin_encl2 _ (731/1024) (iadd (1607734573/2500000000) (3331762083/5000000000) (imul_nn (3273423143/5000000000) (1636904043/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-57953997/5000000000) (57953997/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (47867267/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3331762083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1531324403/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1630361463/10000000000) := imul_nn (1531324403/10000000000) (1630361463/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1320608393/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (5673999/40000000) := imul_nn (1320608393/10000000000) (5673999/40000000) hp10 hs10 (by norm_num)
  have hS10 : (1365842961/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1811784117/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (165825111/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1192717443/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (8561685071523238097/256000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126633/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2093/1024) (16599/1048576) (by norm_num) hx11
  have hc11r : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415435591/10000000000) := cos_encl2 _ (2093/1024) (isub (-587228109/1250000000) (-4415435591/10000000000) (imul_py (-4450113/9765625) (-4556344751/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-3522729/250000000) (3522729/250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1794702707/2000000000) := sin_encl2 _ (2093/1024) (iadd (8828125919/10000000000) (1794702707/2000000000) (imul_nn (8900262077/10000000000) (8901377377/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-36068079/5000000000) (36068079/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415435591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1794702707/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-234504673/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-169842253/2000000000) := imul_px (-234504673/2500000000) (-169842253/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1697894539/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1791749087/10000000000) := imul_nn (1697894539/10000000000) (1791749087/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (179366723/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2774356969/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2029544761/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (298446653/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (17744718386129416883/512000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3433959/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6673/2048) (17383/1048576) (by norm_num) hx12
  have hc12r : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911304919/10000000000) := cos_encl2 _ (6673/2048) (isub (-9951276989/10000000000) (-9911304919/10000000000) (imul_py (-9931973333/10000000000) (-397224343/400000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2412957/1250000000) (2412957/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499812083/5000000000) := sin_encl2 _ (6673/2048) (iadd (-1329083133/10000000000) (-499812083/5000000000) (imul_py (-1164433653/10000000000) (-582136823/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-4116237/250000000) (4116237/250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9911304919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-499812083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-234268681/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-897766457/5000000000) := imul_px (-234268681/1250000000) (-897766457/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-125154813/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-90546003/5000000000) := imul_px (-125154813/5000000000) (-90546003/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-40241109/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (195764811/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (355847027/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (700843631/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (748565/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (18316303361626137459/512000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1142443/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (35/8) (4437/262144) (by norm_num) hx13
  have hc13r : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-315005419/1000000000) := cos_encl2 _ (35/8) (isub (-346995979/1000000000) (-315005419/1000000000) (imul_py (-3310244073/10000000000) (-3309769907/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-159715717/10000000000) (159715717/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4689420847/5000000000) := sin_encl2 _ (35/8) (iadd (-9492250493/10000000000) (-4689420847/5000000000) (imul_py (-2359055481/2500000000) (-9434870263/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-56028569/10000000000) (56028569/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-315005419/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4689420847/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-619289983/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-67513643/1250000000) := imul_px (-619289983/10000000000) (-67513643/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1694099067/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1608098737/10000000000) := imul_px (-1694099067/10000000000) (-1608098737/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-699772201/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (438714911/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (21284017/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1195275787/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2848823/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (235568854884698239/6400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2826805/524288) (2845131/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5539/1024) (9163/524288) (by norm_num) hx14
  have hc14r : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65516301/100000000) := cos_encl2 _ (5539/1024) (isub (6282585207/10000000000) (65516301/100000000) (imul_nn (3208308797/5000000000) (6417597713/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-134032387/10000000000) (134032387/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7555725453/10000000000) := sin_encl2 _ (5539/1024) (iadd (-7781217867/10000000000) (-7555725453/10000000000) (imul_py (-7669057283/10000000000) (-7667886037/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-14020073/1250000000) (14020073/1250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (65516301/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7555725453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (255926297/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (111248699/1000000000) := imul_nn (255926297/2500000000) (111248699/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1321274783/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-615577433/5000000000) := imul_px (-1321274783/10000000000) (-615577433/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (323932987/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1551201901/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-247227743/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-35879079/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2719781/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (19338186486064176211/512000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74217/1048576) (112151/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (91/1024) (18967/1048576) (by norm_num) hx15
  have hc15r : (4971428079/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988296273/5000000000) := cos_encl2 _ (91/1024) (isub (4971428079/5000000000) (4988296273/5000000000) (imul_nn (9958909609/10000000000) (1992107819/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-16053451/10000000000) (16053451/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (707187823/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1067672267/10000000000) := sin_encl2 _ (91/1024) (iadd (707187823/10000000000) (1067672267/10000000000) (imul_nn (887357449/10000000000) (887502641/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-90084813/5000000000) (90084813/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4971428079/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4988296273/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (707187823/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1067672267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (309013851/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (323464237/2000000000) := imul_nn (309013851/2000000000) (323464237/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (109893389/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (173082039/10000000000) := imul_nn (109893389/10000000000) (173082039/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (934501121/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1584261543/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-563122663/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1715037/125000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1246973/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2604367/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (9899528032753785361/256000000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (509039/524288) (528273/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1013/1024) (9617/524288) (by norm_num) hx16
  have hc16r : (2669450293/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1129275849/2000000000) := cos_encl2 _ (1013/1024) (isub (2669450293/5000000000) (1129275849/2000000000) (imul_nn (85815279/156250000) (219724079/400000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-15327727/1000000000) (15327727/1000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (412700979/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264279531/312500000) := sin_encl2 _ (1013/1024) (iadd (412700979/500000000) (264279531/312500000) (imul_nn (1670955879/2000000000) (8356185177/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-20151963/2000000000) (20151963/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2669450293/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1129275849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (412700979/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (264279531/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (396815829/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (27390651/312500000) := imul_nn (396815829/5000000000) (27390651/312500000) hp16 hc16 (by norm_num)
  have hi16 : (153370791/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (656395807/5000000000) := imul_nn (153370791/1250000000) (656395807/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (26626339/100000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2022511959/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (50360501/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (724997287/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (299017/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2500417/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (5057994122474681479/128000000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1904313/1048576) (1943879/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1879/1024) (19783/1048576) (by norm_num) hx17
  have hc17r : (-2793150259/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214222013/5000000000) := cos_encl2 _ (1879/1024) (isub (-2793150259/10000000000) (-1214222013/5000000000) (imul_py (-261102949/1000000000) (-522112959/2000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-182120769/10000000000) (182120769/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9602130517/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9702370693/10000000000) := sin_encl2 _ (1879/1024) (iadd (9602130517/10000000000) (9702370693/10000000000) (imul_nn (9651391607/10000000000) (9653109603/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-4926109/1000000000) (4926109/1000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2793150259/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214222013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9602130517/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9702370693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-416281247/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-346253417/10000000000) := imul_px (-416281247/10000000000) (-346253417/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (342273743/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1446007051/10000000000) := imul_nn (342273743/2500000000) (1446007051/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2246352653/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3698770501/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (734907987/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (23168013/80000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (574989/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2406213/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (2580018090391224323/64000000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (685157/262144) (695195/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (337/128) (5019/262144) (by norm_num) hx18
  have hc18r : (-8826655943/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4319265277/5000000000) := cos_encl2 _ (337/128) (isub (-8826655943/10000000000) (-4319265277/5000000000) (imul_py (-1746678719/2000000000) (-4365896451/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-23315587/2500000000) (23315587/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4703020643/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5038331951/10000000000) := sin_encl2 _ (337/128) (iadd (4703020643/10000000000) (5038331951/10000000000) (imul_nn (4870229897/10000000000) (4871122697/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-83604627/5000000000) (83604627/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8826655943/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4319265277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4703020643/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5038331951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1265931981/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-592119699/5000000000) := imul_px (-1265931981/10000000000) (-592119699/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (644727977/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (722604981/10000000000) := imul_nn (644727977/10000000000) (722604981/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (15319073/156250000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2514531103/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2114543951/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1809303303/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2216033/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2320373/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (21026238750220828359/512000000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (882837/262144) (893035/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6937/2048) (5099/262144) (by norm_num) hx19
  have hc19r : (-2436794277/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9650750347/10000000000) := cos_encl2 _ (6937/2048) (isub (-2436794277/2500000000) (-9650750347/10000000000) (imul_py (-1212485151/1250000000) (-9698046247/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-472959/100000000) (472959/100000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1310098429/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448477871/2000000000) := sin_encl2 _ (6937/2048) (iadd (-1310098429/5000000000) (-448477871/2000000000) (imul_py (-2431523097/10000000000) (-607765779/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-188673761/10000000000) (188673761/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2436794277/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9650750347/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1310098429/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-448477871/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-337020853/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1274727657/10000000000) := imul_px (-337020853/2500000000) (-1274727657/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-362386349/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-11847517/400000000) := imul_px (-362386349/10000000000) (-11847517/400000000) hp19 hs19 (by norm_num)
  have hS19 : (-18383137/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (619901723/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (876078801/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3322418681/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2139249/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2241769/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (21392524165442322909/512000000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4323171/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8403/2048) (20835/1048576) (by norm_num) hx20
  have hc20r : (-588637619/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5559376179/10000000000) := cos_encl2 _ (8403/2048) (isub (-588637619/1000000000) (-5559376179/10000000000) (imul_py (-2861720551/5000000000) (-5722311267/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-10183443/625000000) (10183443/625000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8313859141/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8084793083/10000000000) := sin_encl2 _ (8403/2048) (iadd (-8313859141/10000000000) (-8084793083/10000000000) (imul_py (-1640027097/2000000000) (-8198516739/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-14215457/1250000000) (14215457/1250000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588637619/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5559376179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8313859141/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8084793083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-393268337/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-708871479/10000000000) := imul_px (-393268337/5000000000) (-708871479/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-111089657/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-103088531/1000000000) := imul_px (-111089657/1000000000) (-103088531/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-577099707/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (530931967/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (80157629/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2291533371/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2068681/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2169473/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (21740934727776236821/512000000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4994981/1048576) (5037147/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9797/2048) (21083/1048576) (by norm_num) hx21
  have hc21r : (7995687/156250000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (456486253/5000000000) := cos_encl2 _ (9797/2048) (isub (7995687/156250000) (456486253/5000000000) (imul_nn (142455247/2000000000) (712420239/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-200552267/10000000000) (200552267/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-624307171/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9958250257/10000000000) := sin_encl2 _ (9797/2048) (iadd (-624307171/625000000) (-9958250257/10000000000) (imul_py (-9974590589/10000000000) (-2493143601/2500000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-14324147/10000000000) (14324147/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (7995687/156250000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (456486253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-624307171/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9958250257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (31548549/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (23611417/2000000000) := imul_nn (31548549/5000000000) (23611417/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1291673233/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1227882093/10000000000) := imul_px (-1291673233/10000000000) (-1227882093/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-272775579/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (162247263/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-650412201/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (531825639/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (-212949533/10000000000) (89504487/2500000000) hM hS21 (by norm_num)
  have e2 := imul_px (-1135005813/1250000000) (14849049653/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (662519529/5000000000) (495839757/2000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-7967956979/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (8843133193/5000000000) := iadd (-7967956979/10000000000) (8843133193/5000000000) (iadd (-9292996037/10000000000) (15207067601/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-609291139/400000000) (566261169/625000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-21813161/625000000) (26677063/1250000000) hM hI21 (by norm_num)
  have f3 := icmul (-27125137893/10000000000) (-25785523953/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (5169914487/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (36534327173/10000000000) := isub (5169914487/5000000000) (36534327173/10000000000) (isub (-15445694979/10000000000) (58807433/62500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-19368741/5000000000) (-19717843/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-18032338577/10000000000) (-17125597707/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-18071076059/10000000000) (-342906311/200000000) u1 u2 (by norm_num)
  have v1 := imul_nn (176006397/2000000000) (1648129941/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (191856577/5000000000) (10595757/250000000) hM hi21 (by norm_num)
  have hYI := isub (91240341/2000000000) (1264416787/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-487799320817/2500000000) (-973680896759/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9588745117/2000000000) (52351684571/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-23035266353/10000000000) (-767955487/625000000) hw hr21 (by norm_num)
  have g2 := imul_px (-6762126967/10000000000) (-5886924211/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-744934833/250000000) (-18174212003/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (60502199/2000000000) (77256091/1250000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (47822613497/2000000000) (25203093031/1000000000) hw hi21 (by norm_num)
  have hZI := isub (-50345683863/2000000000) (-238495018757/10000000000) g3 g4 (by norm_num)
  have hPR2 : (486457171/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (1665605283/625000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8708698281/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (35359817517/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (486457171/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8708698281/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (43/64) (11/16) (28591/2048) (2169473/16777216) (486457171/10000000000) (8708698281/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (87/128)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-41/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5237011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp61 rp62 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558131/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6959/2048) (4877/1048576) (by norm_num) hx2
  have hc2r : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4830652199/5000000000) := cos_encl2 _ (6959/2048) (isub (-1936999067/2000000000) (-4830652199/5000000000) (imul_py (-9673202181/10000000000) (-604568597/625000000) pt60.1 hd2.1 (by norm_num)) (imul_nx (-5896577/5000000000) (5896577/5000000000) pt60.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490560581/10000000000) := sin_encl2 _ (6959/2048) (iadd (-1290284741/5000000000) (-2490560581/10000000000) (imul_py (-507115749/2000000000) (-1267775659/5000000000) pt60.2 hd2.1 (by norm_num)) (imul_nx (-44990737/10000000000) (44990737/10000000000) pt60.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4830652199/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490560581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1215836017/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-301577791/500000000) := imul_px (-1215836017/2000000000) (-301577791/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1619799087/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1554857869/10000000000) := imul_px (-1619799087/10000000000) (-1554857869/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (784163983/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (198422209/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1619799087/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1554857869/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7951085/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp64 rp65 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2905003/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5689/2048) (7765/1048576) (by norm_num) hx3
  have hc3r : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931905079/1000000000) := cos_encl2 _ (5689/2048) (isub (-9372001731/10000000000) (-931905079/1000000000) (imul_py (-4672827193/5000000000) (-1869079627/2000000000) pt63.1 hd3.1 (by norm_num)) (imul_px (-5269469/2000000000) (5269469/2000000000) pt63.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (906780021/2500000000) := sin_encl2 _ (5689/2048) (iadd (872152033/2500000000) (906780021/2500000000) (imul_nn (355781533/1000000000) (1778956443/5000000000) pt63.2 hd3.1 (by norm_num)) (imul_nx (-34603599/5000000000) (34603599/5000000000) pt63.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-931905079/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (906780021/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2239941303/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-552062429/1250000000) := imul_px (-2239941303/5000000000) (-552062429/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1653326737/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (866894429/5000000000) := imul_nn (1653326737/10000000000) (866894429/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-559062691/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-112013813/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (670553/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (178930989/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (817367/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp67 rp68 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (19817771039376064089/1024000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (263913/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (525/1024) (4887/524288) (by norm_num) hx4
  have hc4r : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2189994657/2500000000) := cos_encl2 _ (525/1024) (isub (8668153779/10000000000) (2189994657/2500000000) (imul_nn (4356938459/5000000000) (8714255489/10000000000) pt66.1 hd4.1 (by norm_num)) (imul_px (-45723139/10000000000) (45723139/10000000000) pt66.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (498650533/1000000000) := sin_encl2 _ (525/1024) (iadd (4823837371/10000000000) (498650533/1000000000) (imul_nn (4905064801/10000000000) (49052779/100000000) pt66.2 hd4.1 (by norm_num)) (imul_px (-8122743/1000000000) (8122743/1000000000) pt66.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2189994657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (498650533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (675684247/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3451390799/10000000000) := imul_nn (675684247/2000000000) (3451390799/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (940047617/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1964659887/10000000000) := imul_nn (940047617/5000000000) (1964659887/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (176209909/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3003335547/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (478405721/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (535897719/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5618735/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp70 rp71 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (46015439354376677697/2048000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897213/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7433/2048) (5635/524288) (by norm_num) hx5
  have hc5r : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8782768103/10000000000) := cos_encl2 _ (7433/2048) (isub (-1776805213/2000000000) (-8782768103/10000000000) (imul_py (-1766730439/2000000000) (-8833141973/10000000000) pt69.1 hd5.1 (by norm_num)) (imul_nx (-5037387/1000000000) (5037387/1000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591638769/10000000000) := sin_encl2 _ (7433/2048) (iadd (-4781796067/10000000000) (-4591638769/10000000000) (imul_py (-1171713193/2500000000) (-292911379/625000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-18988659/2000000000) (18988659/2000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8782768103/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4591638769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-753233337/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-183835799/625000000) := imul_px (-753233337/2500000000) (-183835799/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-810850437/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-768876119/5000000000) := imul_px (-810850437/5000000000) (-768876119/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-48393701/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (61962763/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (29192201/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (302919319/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4963865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp73 rp74 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (51228194984672616511/2048000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3231567/524288) (3244209/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1581/256) (6321/524288) (by norm_num) hx6
  have hc6r : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955301397/10000000000) := cos_encl2 _ (1581/256) (isub (9928730547/10000000000) (9955301397/10000000000) (imul_nn (2485413669/2500000000) (2485594317/2500000000) pt72.1 hd6.1 (by norm_num)) (imul_nx (-12924129/10000000000) (12924129/10000000000) pt72.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-952030109/10000000000) := sin_encl2 _ (1581/256) (iadd (-238369119/2000000000) (-952030109/10000000000) (imul_py (-1071976807/10000000000) (-1071898897/10000000000) pt72.2 hd6.1 (by norm_num)) (imul_px (-29967197/2500000000) (29967197/2500000000) pt72.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955301397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-952030109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2937607649/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (597398689/2000000000) := imul_nn (2937607649/10000000000) (597398689/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-357601929/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-140838293/5000000000) := imul_px (-357601929/10000000000) (-140838293/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (548806569/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (190559763/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-65679919/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (81040513/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2235049/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp76 rp77 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134923/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2095/1024) (843/65536) (by norm_num) hx7
  have hc7r : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229764473/5000000000) := cos_encl2 _ (2095/1024) (isub (-4688677643/10000000000) (-2229764473/5000000000) (imul_py (-142946641/312500000) (-4573914077/10000000000) pt75.1 hd7.1 (by norm_num)) (imul_px (-114385131/10000000000) (114385131/10000000000) pt75.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (139864063/156250000) := sin_encl2 _ (2095/1024) (iadd (8832884647/10000000000) (139864063/156250000) (imul_nn (17783449/20000000) (8892460179/10000000000) pt75.2 hd7.1 (by norm_num)) (imul_nx (-58839853/10000000000) (58839853/10000000000) pt75.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2229764473/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (139864063/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1268382901/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-148523833/1250000000) := imul_px (-1268382901/10000000000) (-148523833/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2353421449/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (151344323/625000000) := imul_nn (2353421449/10000000000) (151344323/625000000) hp7 hs7 (by norm_num)
  have hS7 : (184456243/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (232595693/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (228774153/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (137283561/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1020565/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (510813/131072) (514467/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (4005/1024) (1827/131072) (by norm_num) hx8
  have hc8r : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7084621719/10000000000) := cos_encl2 _ (4005/1024) (isub (-7279294649/10000000000) (-7084621719/10000000000) (imul_py (-7182307053/10000000000) (-1436321863/2000000000) pt78.1 hd8.1 (by norm_num)) (imul_nx (-24246899/2500000000) (24246899/2500000000) pt78.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857260963/10000000000) := sin_encl2 _ (4005/1024) (iadd (-7058163891/10000000000) (-6857260963/10000000000) (imul_py (-6958050403/10000000000) (-6957374451/10000000000) pt78.2 hd8.1 (by norm_num)) (imul_nx (-6257093/625000000) (6257093/625000000) pt78.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7084621719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6857260963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-900110921/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1723841897/10000000000) := imul_px (-900110921/5000000000) (-1723841897/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-872767309/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1668520101/10000000000) := imul_px (-872767309/5000000000) (-1668520101/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-162285949/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (136923647/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (8471983/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1077151119/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3768191/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp82 rp83 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (15705211972648276211/512000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5841415/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11379/2048) (15367/1048576) (by norm_num) hx9
  have hc9r : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7568903513/10000000000) := cos_encl2 _ (11379/2048) (isub (460830567/625000000) (7568903513/10000000000) (imul_nn (1867673781/2500000000) (7471497461/10000000000) pt81.1 hd9.1 (by norm_num)) (imul_nx (-24351513/2500000000) (24351513/2500000000) pt81.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6536348041/10000000000) := sin_encl2 _ (11379/2048) (iadd (-270242123/400000000) (-6536348041/10000000000) (imul_py (-6646557433/10000000000) (-6645843683/10000000000) pt81.2 hd9.1 (by norm_num)) (imul_px (-54747821/5000000000) (54747821/5000000000) pt81.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7568903513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6536348041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (414013289/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (86471207/500000000) := imul_nn (414013289/2500000000) (86471207/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-771847683/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-146807479/1000000000) := imul_px (-771847683/5000000000) (-146807479/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (665740629/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1866347787/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-500744227/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-390923671/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1753889/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp85 rp86 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (6583321039376600801/204800000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764121/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (381/512) (16167/1048576) (by norm_num) hx10
  have hc10r : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7461135243/10000000000) := cos_encl2 _ (381/512) (isub (7251395609/10000000000) (7461135243/10000000000) (imul_nn (7355828223/10000000000) (7356702629/10000000000) pt84.1 hd10.1 (by norm_num)) (imul_px (-52216307/5000000000) (52216307/5000000000) pt84.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (688682447/1000000000) := sin_encl2 _ (381/512) (iadd (6659167337/10000000000) (688682447/1000000000) (imul_nn (3386296683/5000000000) (6773398441/10000000000) pt84.2 hd10.1 (by norm_num)) (imul_px (-113426029/10000000000) (113426029/10000000000) pt84.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7461135243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (688682447/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (151612079/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1588291453/10000000000) := imul_nn (151612079/1000000000) (1588291453/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (278459557/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1466034871/10000000000) := imul_nn (278459557/2000000000) (1466034871/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (22246891/78125000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (86365981/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (390809331/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1343889/12500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (51371/262144) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp88 rp89 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (548301/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4251/2048) (4173/262144) (by norm_num) hx11
  have hc11r : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4697149529/10000000000) := cos_encl2 _ (4251/2048) (isub (-15551291/31250000) (-4697149529/10000000000) (imul_py (-2418543881/5000000000) (-4836474887/10000000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-69662679/5000000000) (69662679/5000000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8829290403/10000000000) := sin_encl2 _ (4251/2048) (iadd (4337090427/5000000000) (8829290403/10000000000) (imul_nn (8751181157/10000000000) (87522901/100000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-77000303/10000000000) (77000303/10000000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4697149529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8829290403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-248411161/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-92047603/1000000000) := imul_px (-248411161/2500000000) (-92047603/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (169983423/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1762951931/10000000000) := imul_nn (169983423/1000000000) (1762951931/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (463489351/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (253416321/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2090643561/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2838063131/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3098943/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp91 rp92 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (433527/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (1685/512) (2167/131072) (by norm_num) hx12
  have hc12r : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616412991/625000000) := cos_encl2 _ (1685/512) (isub (-2478295889/2500000000) (-616412991/625000000) (imul_py (-4944285717/5000000000) (-4943609989/5000000000) pt90.1 hd12.1 (by norm_num)) (imul_nx (-12306061/5000000000) (12306061/5000000000) pt90.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-662492693/5000000000) := sin_encl2 _ (1685/512) (iadd (-206520291/1250000000) (-662492693/5000000000) (imul_py (-297735117/2000000000) (-1488472129/10000000000) pt90.2 hd12.1 (by norm_num)) (imul_nx (-163486743/10000000000) (163486743/10000000000) pt90.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-616412991/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-662492693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-933487607/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-227717009/1250000000) := imul_px (-933487607/5000000000) (-227717009/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-311155957/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-244739901/10000000000) := imul_px (-311155957/10000000000) (-244739901/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1301781/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (356213569/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (444871901/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (259332323/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (733713/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (748565/4194304) := rpow_mid 13 (by norm_num) rp94 rp95 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (73334467079155986009/2048000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2302485/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9029/2048) (8939/524288) (by norm_num) hx13
  have hc13r : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-176710997/625000000) := cos_encl2 _ (9029/2048) (isub (-3153201503/10000000000) (-176710997/625000000) (imul_py (-149525303/500000000) (-598014279/2000000000) pt93.1 hd13.1 (by norm_num)) (imul_nx (-162695443/10000000000) (162695443/10000000000) pt93.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489998069/10000000000) := sin_encl2 _ (9029/2048) (iadd (-959336003/1000000000) (-9489998069/10000000000) (imul_py (-9542372531/10000000000) (-298155799/312500000) pt93.2 hd13.1 (by norm_num)) (imul_nx (-50987499/10000000000) (50987499/10000000000) pt93.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-176710997/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489998069/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-14068939/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-15456099/312500000) := imul_px (-14068939/250000000) (-15456099/312500000) hp13 hc13 (by norm_num)
  have hi13 : (-428036067/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1660093057/10000000000) := imul_px (-428036067/2500000000) (-1660093057/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-57577537/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (21783197/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8417917/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (933230173/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (697671/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2848823/16777216) := rpow_mid 14 (by norm_num) rp97 rp98 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (943166101387537789/25600000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689989/1048576) (5726587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11149/2048) (18299/1048576) (by norm_num) hx14
  have hc14r : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1361886311/2000000000) := cos_encl2 _ (11149/2048) (isub (25580739/39062500) (1361886311/2000000000) (imul_nn (417408863/625000000) (6679558931/10000000000) pt96.1 hd14.1 (by norm_num)) (imul_nx (-8117039/625000000) (8117039/625000000) pt96.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7324308513/10000000000) := sin_encl2 _ (11149/2048) (iadd (-7558575529/10000000000) (-7324308513/10000000000) (imul_py (-7442008633/10000000000) (-7440875409/10000000000) pt96.2 hd14.1 (by norm_num)) (imul_px (-7285431/625000000) (7285431/625000000) pt96.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1361886311/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7324308513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (272322689/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (144532809/1250000000) := imul_nn (272322689/2500000000) (144532809/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-320867357/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-30457721/250000000) := imul_px (-320867357/2500000000) (-30457721/250000000) hp14 hs14 (by norm_num)
  have hS14 : (256757693/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (687047221/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-304031523/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-285078667/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2662839/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2719781/16777216) := rpow_mid 15 (by norm_num) rp100 rp101 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111653/1048576) (149467/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (255/2048) (18907/1048576) (by norm_num) hx15
  have hc15r : (9898578337/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4972488573/5000000000) := cos_encl2 _ (255/2048) (isub (9898578337/10000000000) (4972488573/5000000000) (imul_nn (992097123/1000000000) (9922584253/10000000000) pt99.1 hd15.1 (by norm_num)) (imul_px (-22392893/10000000000) (22392893/10000000000) pt99.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (531392637/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (710408891/5000000000) := sin_encl2 _ (255/2048) (iadd (531392637/5000000000) (710408891/5000000000) (imul_nn (248340117/2000000000) (1241902471/10000000000) pt99.2 hd15.1 (by norm_num)) (imul_px (-178915311/10000000000) (178915311/10000000000) pt99.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9898578337/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4972488573/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (531392637/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (710408891/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (785539163/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (806097981/5000000000) := imul_nn (785539163/5000000000) (806097981/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (84341349/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (230331017/10000000000) := imul_nn (84341349/5000000000) (230331017/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (130287107/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (746572601/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-523721697/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1094953/200000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-979876539/10000000000) (-667721423/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-731829469/500000000) (-764301787/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (2356617489/1000000000) (2418293943/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (7949708971/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (1137545811/500000000) := iadd (7949708971/10000000000) (1137545811/500000000) (iadd (-15616465919/10000000000) (-143202321/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14550932329/5000000000) (41729325577/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (4384089/2500000000) (85923091/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (253024047/1000000000) (690993051/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (25303207039/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (39181548751/10000000000) := isub (25303207039/10000000000) (39181548751/10000000000) (isub (14379086147/5000000000) (41711789221/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (87/128) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (23/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-529001801/10000000000) (-251618013/5000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (2354886239/10000000000) (3218561057/10000000000) hT hi15 (by norm_num)
  have hY := iadd (912942219/5000000000) (2715325031/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5483239797/2500000000) (4505646879/2000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-15115473/2000000000) (-6753897/1250000000) hM hi15 (by norm_num)
  have hYI := isub (5496747591/2500000000) (282547647/125000000) v1 v2 (by norm_num)
  have hm := imul_py (-223022461/1000000000) (-2152099609/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-488713591099/2500000000) (-1951093523501/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (47989044189/10000000000) (1255443573/250000000) hT h2s (by norm_num)
  have g1 := imul_py (-157580415629/5000000000) (-306532074677/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (50593259/625000000) (57833519/500000000) hwi hi15 (by norm_num)
  have hZ := iadd (-157175669557/5000000000) (-305375404297/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7539454721/10000000000) (2024021059/2500000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-5628294923/1250000000) (-32911571959/10000000000) hw hi15 (by norm_num)
  have hZI := isub (1011275667/250000000) (2656122181/500000000) g3 g4 (by norm_num)
  have hPR2 : (2422825063/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (10070721989/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2845205817/2000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (1780198641/625000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2422825063/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2845205817/2000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (43/64) (87/128) (14309/1024) (2719781/16777216) (2422825063/5000000000) (2845205817/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (87/128) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-41/128) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10474027/16777216) := rpow_mid 2 (by norm_num) rp102 rp103 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558131/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6959/2048) (4877/1048576) (by norm_num) hx2
  have hc2r : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4830652199/5000000000) := cos_encl2 _ (6959/2048) (isub (-1936999067/2000000000) (-4830652199/5000000000) (imul_py (-9673202181/10000000000) (-604568597/625000000) pt60.1 hd2.1 (by norm_num)) (imul_nx (-5896577/5000000000) (5896577/5000000000) pt60.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490560581/10000000000) := sin_encl2 _ (6959/2048) (iadd (-1290284741/5000000000) (-2490560581/10000000000) (imul_py (-507115749/2000000000) (-1267775659/5000000000) pt60.2 hd2.1 (by norm_num)) (imul_nx (-44990737/10000000000) (44990737/10000000000) pt60.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4830652199/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490560581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-755793621/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5998981801/10000000000) := imul_px (-755793621/1250000000) (-5998981801/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-402762807/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-48326897/312500000) := imul_px (-402762807/2500000000) (-48326897/312500000) hp2 hs2 (by norm_num)
  have hS2 : (494206379/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4001018199/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-402762807/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-48326897/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3975545/8388608) := rpow_mid 3 (by norm_num) rp104 rp105 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2905003/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5689/2048) (7765/1048576) (by norm_num) hx3
  have hc3r : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931905079/1000000000) := cos_encl2 _ (5689/2048) (isub (-9372001731/10000000000) (-931905079/1000000000) (imul_py (-4672827193/5000000000) (-1869079627/2000000000) pt63.1 hd3.1 (by norm_num)) (imul_px (-5269469/2000000000) (5269469/2000000000) pt63.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (906780021/2500000000) := sin_encl2 _ (5689/2048) (iadd (872152033/2500000000) (906780021/2500000000) (imul_nn (355781533/1000000000) (1778956443/5000000000) pt63.2 hd3.1 (by norm_num)) (imul_nx (-34603599/5000000000) (34603599/5000000000) pt63.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-931905079/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (906780021/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4441596821/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2189377729/5000000000) := imul_px (-4441596821/10000000000) (-2189377729/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1639197193/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (214871453/1250000000) := imul_nn (1639197193/10000000000) (214871453/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-487945789/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-377737259/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5629193/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4312773/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6538941/16777216) := rpow_mid 4 (by norm_num) rp106 rp107 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (19817771039376064089/1024000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (263913/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (525/1024) (4887/524288) (by norm_num) hx4
  have hc4r : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2189994657/2500000000) := cos_encl2 _ (525/1024) (isub (8668153779/10000000000) (2189994657/2500000000) (imul_nn (4356938459/5000000000) (8714255489/10000000000) pt66.1 hd4.1 (by norm_num)) (imul_px (-45723139/10000000000) (45723139/10000000000) pt66.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (498650533/1000000000) := sin_encl2 _ (525/1024) (iadd (4823837371/10000000000) (498650533/1000000000) (imul_nn (4905064801/10000000000) (49052779/100000000) pt66.2 hd4.1 (by norm_num)) (imul_px (-8122743/1000000000) (8122743/1000000000) pt66.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2189994657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (498650533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3342029097/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3414212669/10000000000) := imul_nn (3342029097/10000000000) (3414212669/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (232480371/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1943496713/10000000000) := imul_nn (232480371/1250000000) (1943496713/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (713520827/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (303647541/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1887988933/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2116007633/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1404685/4194304) := rpow_mid 5 (by norm_num) rp108 rp109 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (46015439354376677697/2048000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897213/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7433/2048) (5635/524288) (by norm_num) hx5
  have hc5r : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8782768103/10000000000) := cos_encl2 _ (7433/2048) (isub (-1776805213/2000000000) (-8782768103/10000000000) (imul_py (-1766730439/2000000000) (-8833141973/10000000000) pt69.1 hd5.1 (by norm_num)) (imul_nx (-5037387/1000000000) (5037387/1000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591638769/10000000000) := sin_encl2 _ (7433/2048) (iadd (-4781796067/10000000000) (-4591638769/10000000000) (imul_py (-1171713193/2500000000) (-292911379/625000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-18988659/2000000000) (18988659/2000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8782768103/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4591638769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1487643499/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-145231019/500000000) := imul_px (-1487643499/5000000000) (-145231019/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1601437857/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1518538049/10000000000) := imul_px (-1601437857/10000000000) (-1518538049/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-12120369/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (13185503/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (71637769/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (37341849/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2481935/8388608) := rpow_mid 6 (by norm_num) rp110 rp111 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (51228194984672616511/2048000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3231567/524288) (3244209/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1581/256) (6321/524288) (by norm_num) hx6
  have hc6r : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955301397/10000000000) := cos_encl2 _ (1581/256) (isub (9928730547/10000000000) (9955301397/10000000000) (imul_nn (2485413669/2500000000) (2485594317/2500000000) pt72.1 hd6.1 (by norm_num)) (imul_nx (-12924129/10000000000) (12924129/10000000000) pt72.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-952030109/10000000000) := sin_encl2 _ (1581/256) (iadd (-238369119/2000000000) (-952030109/10000000000) (imul_py (-1071976807/10000000000) (-1071898897/10000000000) pt72.2 hd6.1 (by norm_num)) (imul_px (-29967197/2500000000) (29967197/2500000000) pt72.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955301397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-952030109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (579354711/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1472736059/5000000000) := imul_nn (579354711/2000000000) (1472736059/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-352631009/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2170009/78125000) := imul_px (-352631009/10000000000) (-2170009/78125000) hp6 hs6 (by norm_num)
  have hS6 : (555113973/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (769331787/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-66079933/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (19981777/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4470103/16777216) := rpow_mid 7 (by norm_num) rp112 rp113 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134923/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2095/1024) (843/65536) (by norm_num) hx7
  have hc7r : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229764473/5000000000) := cos_encl2 _ (2095/1024) (isub (-4688677643/10000000000) (-2229764473/5000000000) (imul_py (-142946641/312500000) (-4573914077/10000000000) pt75.1 hd7.1 (by norm_num)) (imul_px (-114385131/10000000000) (114385131/10000000000) pt75.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (139864063/156250000) := sin_encl2 _ (2095/1024) (iadd (8832884647/10000000000) (139864063/156250000) (imul_nn (17783449/20000000) (8892460179/10000000000) pt75.2 hd7.1 (by norm_num)) (imul_nx (-58839853/10000000000) (58839853/10000000000) pt75.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2229764473/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (139864063/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1249246121/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1170263997/10000000000) := imul_px (-1249246121/10000000000) (-1170263997/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2317914521/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2384974547/10000000000) := imul_nn (2317914521/10000000000) (2384974547/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (47697617/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1907063151/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (562958647/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2704682979/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4082265/16777216) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (510813/131072) (514467/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (4005/1024) (1827/131072) (by norm_num) hx8
  have hc8r : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7084621719/10000000000) := cos_encl2 _ (4005/1024) (isub (-7279294649/10000000000) (-7084621719/10000000000) (imul_py (-7182307053/10000000000) (-1436321863/2000000000) pt78.1 hd8.1 (by norm_num)) (imul_nx (-24246899/2500000000) (24246899/2500000000) pt78.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857260963/10000000000) := sin_encl2 _ (4005/1024) (iadd (-7058163891/10000000000) (-6857260963/10000000000) (imul_py (-6958050403/10000000000) (-6957374451/10000000000) pt78.2 hd8.1 (by norm_num)) (imul_nx (-6257093/625000000) (6257093/625000000) pt78.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7084621719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6857260963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1771212207/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1696063291/10000000000) := imul_px (-1771212207/10000000000) (-1696063291/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1717406239/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-164163297/1000000000) := imul_px (-1717406239/10000000000) (-164163297/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-244888463/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10549993/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (534428349/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1063050009/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (942049/4194304) := rpow_mid 9 (by norm_num) rp116 rp117 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (15705211972648276211/512000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5841415/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11379/2048) (15367/1048576) (by norm_num) hx9
  have hc9r : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7568903513/10000000000) := cos_encl2 _ (11379/2048) (isub (460830567/625000000) (7568903513/10000000000) (imul_nn (1867673781/2500000000) (7471497461/10000000000) pt81.1 hd9.1 (by norm_num)) (imul_nx (-24351513/2500000000) (24351513/2500000000) pt81.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6536348041/10000000000) := sin_encl2 _ (11379/2048) (iadd (-270242123/400000000) (-6536348041/10000000000) (imul_py (-6646557433/10000000000) (-6645843683/10000000000) pt81.2 hd9.1 (by norm_num)) (imul_px (-54747821/5000000000) (54747821/5000000000) pt81.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7568903513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6536348041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1627868279/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (849995373/5000000000) := imul_nn (1627868279/10000000000) (849995373/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-60696917/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-721544587/5000000000) := imul_px (-60696917/400000000) (-721544587/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (172872477/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (955495303/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-61437161/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-76007833/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3507783/16777216) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (6583321039376600801/204800000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764121/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (381/512) (16167/1048576) (by norm_num) hx10
  have hc10r : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7461135243/10000000000) := cos_encl2 _ (381/512) (isub (7251395609/10000000000) (7461135243/10000000000) (imul_nn (7355828223/10000000000) (7356702629/10000000000) pt84.1 hd10.1 (by norm_num)) (imul_px (-52216307/5000000000) (52216307/5000000000) pt84.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (688682447/1000000000) := sin_encl2 _ (381/512) (iadd (6659167337/10000000000) (688682447/1000000000) (imul_nn (3386296683/5000000000) (6773398441/10000000000) pt84.2 hd10.1 (by norm_num)) (imul_px (-113426029/10000000000) (113426029/10000000000) pt84.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7461135243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (688682447/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (372272811/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (389993837/2500000000) := imul_nn (372272811/2500000000) (389993837/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (170934471/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (35997459/250000000) := imul_nn (170934471/1250000000) (35997459/250000000) hp10 hs10 (by norm_num)
  have hS10 : (143603553/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1735482977/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (48060149/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (211971839/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3287749/16777216) := rpow_mid 11 (by norm_num) rp120 rp121 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (548301/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4251/2048) (4173/262144) (by norm_num) hx11
  have hc11r : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4697149529/10000000000) := cos_encl2 _ (4251/2048) (isub (-15551291/31250000) (-4697149529/10000000000) (imul_py (-2418543881/5000000000) (-4836474887/10000000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-69662679/5000000000) (69662679/5000000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8829290403/10000000000) := sin_encl2 _ (4251/2048) (iadd (4337090427/5000000000) (8829290403/10000000000) (imul_nn (8751181157/10000000000) (87522901/100000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-77000303/10000000000) (77000303/10000000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4697149529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8829290403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-975203351/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-903392703/10000000000) := imul_px (-975203351/10000000000) (-903392703/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (333657323/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1730232877/10000000000) := imul_nn (333657323/2000000000) (1730232877/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1896867709/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2567573251/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2052767807/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (348761509/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (774737/4194304) := rpow_mid 12 (by norm_num) rp122 rp123 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (433527/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (1685/512) (2167/131072) (by norm_num) hx12
  have hc12r : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616412991/625000000) := cos_encl2 _ (1685/512) (isub (-2478295889/2500000000) (-616412991/625000000) (imul_py (-4944285717/5000000000) (-4943609989/5000000000) pt90.1 hd12.1 (by norm_num)) (imul_nx (-12306061/5000000000) (12306061/5000000000) pt90.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-662492693/5000000000) := sin_encl2 _ (1685/512) (iadd (-206520291/1250000000) (-662492693/5000000000) (imul_py (-297735117/2000000000) (-1488472129/10000000000) pt90.2 hd12.1 (by norm_num)) (imul_nx (-163486743/10000000000) (163486743/10000000000) pt90.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-616412991/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-662492693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-366216187/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-35734219/200000000) := imul_px (-366216187/2000000000) (-35734219/200000000) hp12 hc12 (by norm_num)
  have hi12 : (-38146713/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-120017237/5000000000) := imul_px (-38146713/1250000000) (-120017237/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (32893387/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (780862301/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1747594103/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1275028799/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2934857/16777216) := rpow_mid 13 (by norm_num) rp124 rp125 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (73334467079155986009/2048000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2302485/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9029/2048) (8939/524288) (by norm_num) hx13
  have hc13r : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-176710997/625000000) := cos_encl2 _ (9029/2048) (isub (-3153201503/10000000000) (-176710997/625000000) (imul_py (-149525303/500000000) (-598014279/2000000000) pt93.1 hd13.1 (by norm_num)) (imul_nx (-162695443/10000000000) (162695443/10000000000) pt93.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489998069/10000000000) := sin_encl2 _ (9029/2048) (iadd (-959336003/1000000000) (-9489998069/10000000000) (imul_py (-9542372531/10000000000) (-298155799/312500000) pt93.2 hd13.1 (by norm_num)) (imul_nx (-50987499/10000000000) (50987499/10000000000) pt93.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-176710997/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489998069/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-137898259/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-242391323/5000000000) := imul_px (-137898259/2500000000) (-242391323/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1678177109/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1627157639/10000000000) := imul_px (-1678177109/10000000000) (-1627157639/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-242903131/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (59215931/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34708497/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (922899959/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2790689/16777216) := rpow_mid 14 (by norm_num) rp126 rp127 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (943166101387537789/25600000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689989/1048576) (5726587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11149/2048) (18299/1048576) (by norm_num) hx14
  have hc14r : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1361886311/2000000000) := cos_encl2 _ (11149/2048) (isub (25580739/39062500) (1361886311/2000000000) (imul_nn (417408863/625000000) (6679558931/10000000000) pt96.1 hd14.1 (by norm_num)) (imul_nx (-8117039/625000000) (8117039/625000000) pt96.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7324308513/10000000000) := sin_encl2 _ (11149/2048) (iadd (-7558575529/10000000000) (-7324308513/10000000000) (imul_py (-7442008633/10000000000) (-7440875409/10000000000) pt96.2 hd14.1 (by norm_num)) (imul_px (-7285431/625000000) (7285431/625000000) pt96.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1361886311/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7324308513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (106706179/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1132667407/10000000000) := imul_nn (106706179/1000000000) (1132667407/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1257278537/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-47737881/400000000) := imul_px (-1257278537/10000000000) (-47737881/400000000) hp14 hs14 (by norm_num)
  have hS14 : (72656941/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (714373531/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1187861543/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-135273533/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (665711/4194304) := rpow_mid 15 (by norm_num) rp128 rp129 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111653/1048576) (149467/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (255/2048) (18907/1048576) (by norm_num) hx15
  have hc15r : (9898578337/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4972488573/5000000000) := cos_encl2 _ (255/2048) (isub (9898578337/10000000000) (4972488573/5000000000) (imul_nn (992097123/1000000000) (9922584253/10000000000) pt99.1 hd15.1 (by norm_num)) (imul_px (-22392893/10000000000) (22392893/10000000000) pt99.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (531392637/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (710408891/5000000000) := sin_encl2 _ (255/2048) (iadd (531392637/5000000000) (710408891/5000000000) (imul_nn (248340117/2000000000) (1241902471/10000000000) pt99.2 hd15.1 (by norm_num)) (imul_px (-178915311/10000000000) (178915311/10000000000) pt99.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9898578337/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4972488573/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (531392637/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (710408891/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1538188707/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1578445597/10000000000) := imul_nn (1538188707/10000000000) (1578445597/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (165151423/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (112754587/5000000000) := imul_nn (165151423/10000000000) (112754587/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (423888847/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3007192659/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-25567753/250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-11259473/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-963241399/10000000000) (-662326323/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-14290975691/10000000000) (-157187301/2500000000) hT hI15 (by norm_num)
  have e3 := icmul (4614566121/2000000000) (4735336791/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (1563722703/2000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (5596402107/2500000000) := iadd (1563722703/2000000000) (5596402107/2500000000) (iadd (-1525421709/1000000000) (-1291075527/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14794196807/5000000000) (21010703007/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (14074341/10000000000) (81896709/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (495454269/2000000000) (338263761/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1617385573/625000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (4941257541/1250000000) := isub (1617385573/625000000) (4941257541/1250000000) (isub (14630403389/5000000000) (42007331673/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (87/128) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (23/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-31599741/625000000) (-48068397/1000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (1152794027/5000000000) (1575591197/5000000000) hT hi15 (by norm_num)
  have hY := iadd (899996099/5000000000) (333812303/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5368451333/2500000000) (22056619187/10000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-1128647/156250000) (-51609819/10000000000) hM hi15 (by norm_num)
  have hYI := isub (21525415151/10000000000) (4425770519/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1101074219/5000000000) (-2124023437/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-61088321507/312500000) (-1951065447329/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (50170364379/10000000000) (52401123047/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-61711738951/2000000000) (-300110683769/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (414285353/5000000000) (590846699/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-307730124049/10000000000) (-298928990371/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7717148791/10000000000) (2067808049/2500000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-22041563079/5000000000) (-32222123499/10000000000) hw hi15 (by norm_num)
  have hZI := isub (3993927229/1000000000) (26177179177/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2386876251/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (4956223929/2500000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3758906929/2500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (290582103/100000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2386876251/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3758906929/2500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (87/128) (11/16) (14309/1024) (665711/4194304) (2386876251/5000000000) (3758906929/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (85/128)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-43/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2647019/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp131 rp132 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (4959121503309465663/512000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1788795/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3489/1024) (2427/524288) (by norm_num) hx2
  have hc2r : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409251741/2500000000) := cos_encl2 _ (3489/1024) (isub (-1207676907/1250000000) (-2409251741/2500000000) (imul_py (-2412315701/2500000000) (-1206144927/1250000000) pt130.1 hd2.1 (by norm_num)) (imul_nx (-3038113/2500000000) (3038113/2500000000) pt130.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645128523/2500000000) := sin_encl2 _ (3489/1024) (iadd (-533975541/2000000000) (-645128523/2500000000) (imul_py (-2625209963/10000000000) (-1312590917/5000000000) pt130.2 hd2.1 (by norm_num)) (imul_nx (-22333871/5000000000) (22333871/5000000000) pt130.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2409251741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-645128523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-306520793/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1520475181/2500000000) := imul_px (-306520793/500000000) (-1520475181/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-338821181/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-325711719/2000000000) := imul_px (-338821181/2000000000) (-325711719/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (193479207/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (979524819/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-338821181/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-325711719/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4044375/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp134 rp135 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (7860021619269325001/512000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183483/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5719/2048) (475/65536) (by norm_num) hx3
  have hc3r : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728387/10000000000) := cos_encl2 _ (5719/2048) (isub (-2355390061/2500000000) (-9371728387/10000000000) (imul_py (-375870709/400000000) (-4698260453/5000000000) pt133.1 hd3.1 (by norm_num)) (imul_px (-24792519/10000000000) (24792519/10000000000) pt133.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488743897/10000000000) := sin_encl2 _ (5719/2048) (iadd (838109979/2500000000) (3488743897/10000000000) (imul_nn (1710273491/5000000000) (3420636831/10000000000) pt133.2 hd3.1 (by norm_num)) (imul_nx (-34053533/5000000000) (34053533/5000000000) pt133.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488743897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4581546867/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-282397747/625000000) := imul_px (-4581546867/10000000000) (-282397747/625000000) hp3 hc3 (by norm_num)
  have hi3 : (323260407/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (26508089/156250000) := imul_nn (323260407/2000000000) (26508089/156250000) hp3 hs3 (by norm_num)
  have hS3 : (-711962727/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-150066169/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7780387/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (67959101/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (835265/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp137 rp138 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (9918243006625585011/512000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (566745/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (17/32) (9689/1048576) (by norm_num) hx4
  have hc4r : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8668556461/10000000000) := cos_encl2 _ (17/32) (isub (4287282537/5000000000) (8668556461/10000000000) (imul_nn (1724275347/2000000000) (10777181/12500000) pt136.1 hd4.1 (by norm_num)) (imul_px (-46811661/10000000000) (46811661/10000000000) pt136.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145780769/10000000000) := sin_encl2 _ (17/32) (iadd (2493116027/5000000000) (5145780769/10000000000) (imul_nn (2532949137/5000000000) (5066114549/10000000000) pt136.2 hd4.1 (by norm_num)) (imul_px (-3983311/500000000) (3983311/500000000) pt136.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8668556461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145780769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (683024797/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1745079061/5000000000) := imul_nn (683024797/2000000000) (1745079061/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1985943373/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2071808453/10000000000) := imul_nn (1985943373/10000000000) (2071808453/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1351580629/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1444946723/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1908139503/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1069883777/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5761823/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp140 rp141 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (23029447089006186603/1024000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3839489/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7477/2048) (11265/1048576) (by norm_num) hx5
  have hc5r : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8678044727/10000000000) := cos_encl2 _ (7477/2048) (isub (-8783305843/10000000000) (-8678044727/10000000000) (imul_py (-4365463603/5000000000) (-2182605841/2500000000) pt139.1 hd5.1 (by norm_num)) (imul_nx (-52378637/10000000000) (52378637/10000000000) pt139.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956292619/2000000000) := sin_encl2 _ (7477/2048) (iadd (-248466981/500000000) (-956292619/2000000000) (imul_py (-1218885509/2500000000) (-4875260679/10000000000) pt139.2 hd5.1 (by norm_num)) (imul_nx (-5862349/625000000) (5862349/625000000) pt139.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8678044727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-956292619/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1527316703/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-745078291/2500000000) := imul_px (-1527316703/5000000000) (-745078291/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1728222959/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1642104627/10000000000) := imul_px (-1728222959/10000000000) (-1642104627/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-87868037/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-45209859/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (702799/39062500) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (497662927/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5104799/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp143 rp144 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (25638286245170874389/1024000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3256659/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12697/2048) (6227/524288) (by norm_num) hx6
  have hc6r : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975080371/10000000000) := cos_encl2 _ (12697/2048) (isub (1990914199/2000000000) (9975080371/10000000000) (imul_nn (9964474249/10000000000) (9965177117/10000000000) pt142.1 hd6.1 (by norm_num)) (imul_nx (-4951627/5000000000) (4951627/5000000000) pt142.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178849433/2500000000) := sin_encl2 _ (12697/2048) (iadd (-238042639/2500000000) (-178849433/2500000000) (imul_py (-16676271/200000000) (-416877369/5000000000) pt142.2 hd6.1 (by norm_num)) (imul_px (-59178503/5000000000) (59178503/5000000000) pt142.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9975080371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178849433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3028874639/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3077902613/10000000000) := imul_nn (3028874639/10000000000) (3077902613/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-146900483/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1741391/80000000) := imul_px (-146900483/5000000000) (-1741391/80000000) hp6 hs6 (by norm_num)
  have hS6 : (2677402491/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (597496579/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-56942211/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (69997263/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2304049/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp146 rp147 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (27844028322819109111/1024000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1079103/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2121/1024) (6849/524288) (by norm_num) hx7
  have hc7r : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2341779001/5000000000) := cos_encl2 _ (2121/1024) (isub (-1228297621/2500000000) (-2341779001/5000000000) (imul_py (-4798578967/10000000000) (-4798169519/10000000000) pt145.1 hd7.1 (by norm_num)) (imul_px (-114611517/10000000000) (114611517/10000000000) pt145.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4418074079/5000000000) := sin_encl2 _ (2121/1024) (iadd (8710027737/10000000000) (4418074079/5000000000) (imul_nn (4386356821/5000000000) (8773462253/10000000000) pt145.2 hd7.1 (by norm_num)) (imul_nx (-12537181/2000000000) (12537181/2000000000) pt145.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2341779001/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4418074079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1370150443/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-643202491/5000000000) := imul_px (-1370150443/10000000000) (-643202491/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (598082861/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (492830569/2000000000) := imul_nn (598082861/2500000000) (492830569/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (81703253/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1701077913/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1139223511/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2744141897/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1054269/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp149 rp150 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (29754729019883394409/1024000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2072167/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4033/1024) (7271/524288) (by norm_num) hx8
  have hc8r : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722382701/2500000000) := cos_encl2 _ (4033/1024) (isub (-3544285231/5000000000) (-1722382701/2500000000) (imul_py (-3494693351/5000000000) (-1747178641/2500000000) pt148.1 hd8.1 (by norm_num)) (imul_nx (-1239797/125000000) (1239797/125000000) pt148.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-881774651/1250000000) := sin_encl2 _ (4033/1024) (iadd (-1812186809/2500000000) (-881774651/1250000000) (imul_py (-7151816101/10000000000) (-7151128343/10000000000) pt148.2 hd8.1 (by norm_num)) (imul_nx (-19386227/2000000000) (19386227/2000000000) pt148.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722382701/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-881774651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-452737157/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-865866989/5000000000) := imul_px (-452737157/2500000000) (-865866989/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1851869701/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1773124083/10000000000) := imul_px (-1851869701/10000000000) (-1773124083/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-25184829/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-6131213/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (426577321/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (485508907/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1949903/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp152 rp153 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (7860021619272644689/256000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (183483/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (5719/1024) (475/32768) (by norm_num) hx9
  have hc9r : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7753036551/10000000000) := cos_encl2 _ (5719/1024) (isub (7565856137/10000000000) (7753036551/10000000000) (imul_nn (7659043953/10000000000) (1531969747/2000000000) pt151.1 hd9.1 (by norm_num)) (imul_nx (-11648477/1250000000) (11648477/1250000000) pt151.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316874519/10000000000) := sin_encl2 _ (5719/1024) (iadd (-6539621971/10000000000) (-6316874519/10000000000) (imul_py (-1285717191/2000000000) (-1285582107/2000000000) pt151.2 hd9.1 (by norm_num)) (imul_px (-6939751/625000000) (6939751/625000000) pt151.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7753036551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316874519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (879328583/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1833371521/10000000000) := imul_nn (879328583/5000000000) (1833371521/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1546433659/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1468335697/10000000000) := imul_px (-1546433659/10000000000) (-1468335697/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (627480293/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (28167429/156250000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-559928169/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-497317883/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1818139/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp155 rp156 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (3294769009563841099/102400000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (199111/262144) (207161/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1587/2048) (4025/262144) (by norm_num) hx10
  have hc10r : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1813079603/2500000000) := cos_encl2 _ (1587/2048) (isub (1759156657/2500000000) (1813079603/2500000000) (imul_nn (7144051417/10000000000) (7144893623/10000000000) pt154.1 hd10.1 (by norm_num)) (imul_px (-107424789/10000000000) (107424789/10000000000) pt154.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7106166859/10000000000) := sin_encl2 _ (1587/2048) (iadd (6885934519/10000000000) (7106166859/10000000000) (imul_nn (3497819167/5000000000) (1749115761/2500000000) pt154.2 hd10.1 (by norm_num)) (imul_px (-21940763/2000000000) (21940763/2000000000) pt154.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1813079603/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7106166859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (152511183/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1600394931/10000000000) := imul_nn (152511183/1000000000) (1600394931/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (373112741/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1568143147/10000000000) := imul_nn (373112741/2500000000) (1568143147/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (86877263/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3403110387/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (186297313/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (66926579/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3413263/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp158 rp159 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (17155741729229241553/512000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (274121/131072) (278327/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1079/512) (2103/131072) (by norm_num) hx11
  have hc11r : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973836043/10000000000) := cos_encl2 _ (1079/512) (isub (-5250281383/10000000000) (-4973836043/10000000000) (imul_py (-2556193867/5000000000) (-1277932423/2500000000) pt157.1 hd11.1 (by norm_num)) (imul_px (-137893649/10000000000) (137893649/10000000000) pt157.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676413521/10000000000) := sin_encl2 _ (1079/512) (iadd (851125469/1000000000) (8676413521/10000000000) (imul_nn (268540031/312500000) (8594387219/10000000000) pt157.2 hd11.1 (by norm_num)) (imul_nx (-41013151/5000000000) (41013151/5000000000) pt157.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4973836043/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676413521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-136043853/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-505954341/5000000000) := imul_px (-136043853/1250000000) (-505954341/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (865791759/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1798566803/10000000000) := imul_nn (865791759/5000000000) (1798566803/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (211465199/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (478240341/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (65755567/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2869392067/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3221631/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp161 rp162 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (35556529251803084467/1024000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3502473/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6807/2048) (17289/1048576) (by norm_num) hx12
  have hc12r : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392135403/400000000) := cos_encl2 _ (6807/2048) (isub (-9864452381/10000000000) (-392135403/400000000) (imul_py (-1229323391/1250000000) (-1229156291/1250000000) pt160.1 hd12.1 (by norm_num)) (imul_nx (-29865253/10000000000) (29865253/10000000000) pt160.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824462381/5000000000) := sin_encl2 _ (6807/2048) (iadd (-9867389/50000000) (-824462381/5000000000) (imul_py (-1811324387/10000000000) (-72443127/400000000) pt160.2 hd12.1 (by norm_num)) (imul_nx (-162153413/10000000000) (162153413/10000000000) pt160.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-392135403/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824462381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-965674063/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-376497379/2000000000) := imul_px (-965674063/5000000000) (-376497379/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-386384617/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-316633411/10000000000) := imul_px (-386384617/10000000000) (-316633411/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-119813267/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (50871481/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1717793527/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (19943427/78125000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1527431/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp164 rp165 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (36701860355903711091/1024000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2338331/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9099/2048) (8987/524288) (by norm_num) hx13
  have hc13r : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2497051117/10000000000) := cos_encl2 _ (9099/2048) (isub (-35348661/125000000) (-2497051117/10000000000) (imul_py (-2662667589/10000000000) (-332784551/1250000000) pt163.1 hd13.1 (by norm_num)) (imul_nx (-165225291/10000000000) (165225291/10000000000) pt163.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4795968001/5000000000) := sin_encl2 _ (9099/2048) (iadd (-9684635489/10000000000) (-4795968001/5000000000) (imul_py (-75304639/78125000) (-9637577699/10000000000) pt163.2 hd13.1 (by norm_num)) (imul_nx (-45641697/10000000000) (45641697/10000000000) pt163.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2497051117/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4795968001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-131334229/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-227336483/5000000000) := imul_px (-131334229/2500000000) (-227336483/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-899556093/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1746537733/10000000000) := imul_px (-899556093/5000000000) (-1746537733/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-15299269/200000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (13510461/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-81318659/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (806220923/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (727041/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2968751/16777216) := rpow_mid 14 (by norm_num) rp167 rp168 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (472028391618141311/12800000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726211/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2805/512) (18429/1048576) (by norm_num) hx14
  have hc14r : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7060140649/10000000000) := cos_encl2 _ (2805/512) (isub (6805774517/10000000000) (7060140649/10000000000) (imul_nn (6932422161/10000000000) (1386698601/2000000000) pt166.1 hd14.1 (by norm_num)) (imul_nx (-31661911/2500000000) (31661911/2500000000) pt166.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083045663/10000000000) := sin_encl2 _ (2805/512) (iadd (-7327874537/10000000000) (-7083045663/10000000000) (imul_py (-7206016567/10000000000) (-7204903633/10000000000) pt166.2 hd14.1 (by norm_num)) (imul_px (-12185797/1000000000) (12185797/1000000000) pt166.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7060140649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083045663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1179713513/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1249301411/10000000000) := imul_nn (1179713513/10000000000) (1249301411/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-324169321/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1227775717/10000000000) := imul_px (-324169321/2500000000) (-1227775717/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (414750063/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (260668651/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1377995943/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-210777397/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2777931/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1418667/8388608) := rpow_mid 15 (by norm_num) rp170 rp171 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (38749490327558086739/1024000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (149089/1048576) (186783/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (41/256) (18847/1048576) (by norm_num) hx15
  have hc15r : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (12375859/12500000) := cos_encl2 _ (41/256) (isub (9841765723/10000000000) (12375859/12500000) (imul_nn (1233803643/1250000000) (9872023779/10000000000) pt169.1 hd15.1 (by norm_num)) (imul_px (-28663421/10000000000) (28663421/10000000000) pt169.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1772163357/10000000000) := sin_encl2 _ (41/256) (iadd (56681129/400000000) (1772163357/10000000000) (imul_nn (99654187/625000000) (159472459/1000000000) pt169.2 hd15.1 (by norm_num)) (imul_px (-177438767/10000000000) (177438767/10000000000) pt169.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (12375859/12500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1772163357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (814787927/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (837193621/5000000000) := imul_nn (814787927/5000000000) (837193621/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (234628119/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (74926307/2500000000) := imul_nn (234628119/10000000000) (74926307/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (2044325917/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2977730497/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-71460489/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-60924783/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1330695/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 16 (by norm_num) rp173 rp174 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (19836486013257795089/512000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1133489/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (17/16) (19377/1048576) (by norm_num) hx16
  have hc16r : (4704634741/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (628540953/1250000000) := cos_encl2 _ (17/16) (isub (4704634741/10000000000) (628540953/1250000000) (imul_nn (4866065687/10000000000) (2433448339/5000000000) pt172.1 hd16.1 (by norm_num)) (imul_px (-80715473/5000000000) (80715473/5000000000) pt172.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644320707/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4412843213/5000000000) := sin_encl2 _ (17/16) (iadd (8644320707/10000000000) (4412843213/5000000000) (imul_nn (8734257781/10000000000) (1091968669/1250000000) pt172.2 hd16.1 (by norm_num)) (imul_px (-44968537/5000000000) (44968537/5000000000) pt172.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4704634741/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (628540953/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644320707/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4412843213/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (18657547/250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (81511747/1000000000) := imul_nn (18657547/250000000) (81511747/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (685629507/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (286137727/2000000000) := imul_nn (685629507/5000000000) (286137727/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2790627797/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3792847967/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (22789119/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1308839069/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2556375/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1306797/8388608) := rpow_mid 17 (by norm_num) rp176 rp177 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (10135112435021736071/256000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (495663/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3911/2048) (4945/262144) (by norm_num) hx17
  have hc17r : (-3502140227/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3145730633/10000000000) := cos_encl2 _ (3911/2048) (isub (-3502140227/10000000000) (-3145730633/10000000000) (imul_py (-3324231153/10000000000) (-3323639707/10000000000) pt175.1 hd17.1 (by norm_num)) (imul_px (-88954537/5000000000) (88954537/5000000000) pt175.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1873383669/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186751351/1250000000) := sin_encl2 _ (3911/2048) (iadd (1873383669/2000000000) (1186751351/1250000000) (imul_nn (9429625571/10000000000) (4715651791/5000000000) pt175.2 hd17.1 (by norm_num)) (imul_nx (-31353613/5000000000) (31353613/5000000000) pt175.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3502140227/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3145730633/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1873383669/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1186751351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-545571607/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-479320713/10000000000) := imul_px (-545571607/10000000000) (-479320713/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1427254431/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1478999239/10000000000) := imul_nn (1427254431/10000000000) (1478999239/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (224505619/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1656763627/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1655145621/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (696959577/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2461161/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1258687/8388608) := rpow_mid 18 (by norm_num) rp179 rp180 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (5169791185465345027/128000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2860611/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1387/512) (20035/1048576) (by norm_num) hx18
  have hc18r : (-4579428551/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4498496287/5000000000) := cos_encl2 _ (1387/512) (isub (-4579428551/5000000000) (-4498496287/5000000000) (imul_py (-9078753439/10000000000) (-9077096237/10000000000) pt178.1 hd18.1 (by norm_num)) (imul_px (-80103663/10000000000) (80103663/10000000000) pt178.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (803634079/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365868693/10000000000) := sin_encl2 _ (1387/512) (iadd (803634079/2000000000) (4365868693/10000000000) (imul_nn (4191636911/10000000000) (4192402177/10000000000) pt178.2 hd18.1 (by norm_num)) (imul_nx (-43366629/2500000000) (43366629/2500000000) pt178.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4579428551/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4498496287/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (803634079/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365868693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-343565177/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-263965693/2000000000) := imul_px (-343565177/2500000000) (-263965693/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (147363011/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (655086299/10000000000) := imul_nn (147363011/2500000000) (655086299/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (435397741/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1993698789/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (448919533/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3442924607/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2374363/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (607405/4194304) := rpow_mid 19 (by norm_num) rp182 rp183 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (42131977352879125191/1024000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (903189/262144) (913387/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (887/256) (5099/262144) (by norm_num) hx19
  have hc19r : (-2385965977/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9418496677/10000000000) := cos_encl2 _ (887/256) (isub (-2385965977/2500000000) (-9418496677/10000000000) (imul_py (-2370519293/2500000000) (-9480283413/10000000000) pt181.1 hd19.1 (by norm_num)) (imul_nx (-3861671/625000000) (3861671/625000000) pt181.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3360946711/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-59829427/200000000) := sin_encl2 _ (887/256) (iadd (-3360946711/10000000000) (-59829427/200000000) (imul_py (-3176509487/10000000000) (-1587954287/5000000000) pt181.2 hd19.1 (by norm_num)) (imul_nx (-23054653/1250000000) (23054653/1250000000) pt181.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2385965977/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9418496677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3360946711/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-59829427/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-345527569/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2665869/20000000) := imul_px (-345527569/2500000000) (-2665869/20000000) hp19 hc19 (by norm_num)
  have hi19 : (-486721/10000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-105840547/2500000000) := imul_px (-486721/10000000) (-105840547/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-255657397/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (660764289/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (351575333/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3019562419/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-9085509/400000000) (175764461/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (12281961523/5000000000) (21117032591/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-6565023811/2500000000) (-50651511/20000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (-1923309923/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (17084074143/10000000000) := iadd (-1923309923/10000000000) (17084074143/10000000000) (iadd (24336785321/10000000000) (42409829643/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-143033323/200000000) (9241988799/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-518987291/5000000000) (-147634173/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (-9247699/10000000) (-2010970393/2500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (741376057/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (19527662381/10000000000) := isub (741376057/5000000000) (19527662381/10000000000) (isub (-3280564729/5000000000) (10279963381/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (85/128) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (447782683/10000000000) (59387551/1250000000) hM hr19 (by norm_num)
  have u2 := imul_px (-6807677269/10000000000) (-5915907761/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-3179947293/5000000000) (-5440807353/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4832830671/2500000000) (-9312968633/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (28444647/2000000000) (20913793/1250000000) hM hi19 (by norm_num)
  have hYI := isub (-4874658257/2500000000) (-18768160501/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-570678711/2500000000) (-2204589843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979296523333/5000000000) (-488707182407/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (43667602539/10000000000) (22947120667/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (260565865531/10000000000) (27069915763/1000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-139610569/625000000) (-73948847/400000000) hwi hi19 (by norm_num)
  have hZ := iadd (258332096427/10000000000) (53770087291/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-396443141/625000000) (-1164121079/2000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (41380028407/5000000000) (95328836627/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-101671926883/10000000000) (-88580662209/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1930129263/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (21443190017/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (521045143/500000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (28888467219/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1930129263/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (521045143/500000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (21/32) (85/128) (28645/2048) (607405/4194304) (1930129263/10000000000) (521045143/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (85/128) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-43/128) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10588081/16777216) := rpow_mid 2 (by norm_num) rp184 rp185 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (4959121503309465663/512000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1788795/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3489/1024) (2427/524288) (by norm_num) hx2
  have hc2r : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409251741/2500000000) := cos_encl2 _ (3489/1024) (isub (-1207676907/1250000000) (-2409251741/2500000000) (imul_py (-2412315701/2500000000) (-1206144927/1250000000) pt130.1 hd2.1 (by norm_num)) (imul_nx (-3038113/2500000000) (3038113/2500000000) pt130.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645128523/2500000000) := sin_encl2 _ (3489/1024) (iadd (-533975541/2000000000) (-645128523/2500000000) (imul_py (-2625209963/10000000000) (-1312590917/5000000000) pt130.2 hd2.1 (by norm_num)) (imul_nx (-22333871/5000000000) (22333871/5000000000) pt130.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2409251741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-645128523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6097307641/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1512263841/2500000000) := imul_px (-6097307641/10000000000) (-1512263841/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-336991327/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-32395271/200000000) := imul_px (-336991327/2000000000) (-32395271/200000000) hp2 hs2 (by norm_num)
  have hS2 : (3902692359/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (987736159/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-336991327/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-32395271/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8088755/16777216) := rpow_mid 3 (by norm_num) rp186 rp187 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (7860021619269325001/512000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183483/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5719/2048) (475/65536) (by norm_num) hx3
  have hc3r : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728387/10000000000) := cos_encl2 _ (5719/2048) (isub (-2355390061/2500000000) (-9371728387/10000000000) (imul_py (-375870709/400000000) (-4698260453/5000000000) pt133.1 hd3.1 (by norm_num)) (imul_px (-24792519/10000000000) (24792519/10000000000) pt133.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488743897/10000000000) := sin_encl2 _ (5719/2048) (iadd (838109979/2500000000) (3488743897/10000000000) (imul_nn (1710273491/5000000000) (3420636831/10000000000) pt133.2 hd3.1 (by norm_num)) (imul_nx (-34053533/5000000000) (34053533/5000000000) pt133.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488743897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-283899503/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-139992161/312500000) := imul_px (-283899503/625000000) (-139992161/312500000) hp3 hc3 (by norm_num)
  have hi3 : (160248881/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (336403783/2000000000) := imul_nn (160248881/1000000000) (336403783/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-639699689/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-132201129/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-3298713/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (12451073/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6682125/16777216) := rpow_mid 4 (by norm_num) rp188 rp189 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (9918243006625585011/512000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (566745/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (17/32) (9689/1048576) (by norm_num) hx4
  have hc4r : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8668556461/10000000000) := cos_encl2 _ (17/32) (isub (4287282537/5000000000) (8668556461/10000000000) (imul_nn (1724275347/2000000000) (10777181/12500000) pt136.1 hd4.1 (by norm_num)) (imul_px (-46811661/10000000000) (46811661/10000000000) pt136.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145780769/10000000000) := sin_encl2 _ (17/32) (iadd (2493116027/5000000000) (5145780769/10000000000) (imul_nn (2532949137/5000000000) (5066114549/10000000000) pt136.2 hd4.1 (by norm_num)) (imul_px (-3983311/500000000) (3983311/500000000) pt136.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8668556461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145780769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1689168083/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1726280983/5000000000) := imul_nn (1689168083/5000000000) (1726280983/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (196455073/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2049490829/10000000000) := imul_nn (196455073/1000000000) (2049490829/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2738636477/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (58475149/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (376416581/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1055873097/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1440457/4194304) := rpow_mid 5 (by norm_num) rp190 rp191 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (23029447089006186603/1024000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3839489/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7477/2048) (11265/1048576) (by norm_num) hx5
  have hc5r : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8678044727/10000000000) := cos_encl2 _ (7477/2048) (isub (-8783305843/10000000000) (-8678044727/10000000000) (imul_py (-4365463603/5000000000) (-2182605841/2500000000) pt139.1 hd5.1 (by norm_num)) (imul_nx (-52378637/10000000000) (52378637/10000000000) pt139.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956292619/2000000000) := sin_encl2 _ (7477/2048) (iadd (-248466981/500000000) (-956292619/2000000000) (imul_py (-1218885509/2500000000) (-4875260679/10000000000) pt139.2 hd5.1 (by norm_num)) (imul_nx (-5862349/625000000) (5862349/625000000) pt139.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8678044727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-956292619/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-754116439/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-147153707/500000000) := imul_px (-754116439/2500000000) (-147153707/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-170662881/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-405396631/2500000000) := imul_px (-170662881/1000000000) (-405396631/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-277829279/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1931669/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (35090819/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (49015967/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1276201/4194304) := rpow_mid 6 (by norm_num) rp192 rp193 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (25638286245170874389/1024000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3256659/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12697/2048) (6227/524288) (by norm_num) hx6
  have hc6r : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975080371/10000000000) := cos_encl2 _ (12697/2048) (isub (1990914199/2000000000) (9975080371/10000000000) (imul_nn (9964474249/10000000000) (9965177117/10000000000) pt142.1 hd6.1 (by norm_num)) (imul_nx (-4951627/5000000000) (4951627/5000000000) pt142.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178849433/2500000000) := sin_encl2 _ (12697/2048) (iadd (-238042639/2500000000) (-178849433/2500000000) (imul_py (-16676271/200000000) (-416877369/5000000000) pt142.2 hd6.1 (by norm_num)) (imul_px (-59178503/5000000000) (59178503/5000000000) pt142.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9975080371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178849433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2986771327/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (607023599/2000000000) := imul_nn (2986771327/10000000000) (607023599/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-289716963/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-53662017/2500000000) := imul_px (-289716963/10000000000) (-53662017/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (84654439/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (603160261/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-28565717/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (137755801/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4608103/16777216) := rpow_mid 7 (by norm_num) rp194 rp195 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (27844028322819109111/1024000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1079103/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2121/1024) (6849/524288) (by norm_num) hx7
  have hc7r : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2341779001/5000000000) := cos_encl2 _ (2121/1024) (isub (-1228297621/2500000000) (-2341779001/5000000000) (imul_py (-4798578967/10000000000) (-4798169519/10000000000) pt145.1 hd7.1 (by norm_num)) (imul_px (-114611517/10000000000) (114611517/10000000000) pt145.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4418074079/5000000000) := sin_encl2 _ (2121/1024) (iadd (8710027737/10000000000) (4418074079/5000000000) (imul_nn (4386356821/5000000000) (8773462253/10000000000) pt145.2 hd7.1 (by norm_num)) (imul_nx (-12537181/2000000000) (12537181/2000000000) pt145.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2341779001/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4418074079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-674739117/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1266996537/10000000000) := imul_px (-674739117/5000000000) (-1266996537/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (294529687/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (303371853/1250000000) := imul_nn (294529687/1250000000) (303371853/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (679731907/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (54650149/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (560493657/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1351243213/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4217081/16777216) := rpow_mid 8 (by norm_num) rp196 rp197 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (29754729019883394409/1024000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2072167/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4033/1024) (7271/524288) (by norm_num) hx8
  have hc8r : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722382701/2500000000) := cos_encl2 _ (4033/1024) (isub (-3544285231/5000000000) (-1722382701/2500000000) (imul_py (-3494693351/5000000000) (-1747178641/2500000000) pt148.1 hd8.1 (by norm_num)) (imul_nx (-1239797/125000000) (1239797/125000000) pt148.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-881774651/1250000000) := sin_encl2 _ (4033/1024) (iadd (-1812186809/2500000000) (-881774651/1250000000) (imul_py (-7151816101/10000000000) (-7151128343/10000000000) pt148.2 hd8.1 (by norm_num)) (imul_nx (-19386227/2000000000) (19386227/2000000000) pt148.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722382701/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-881774651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-890883083/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-170382839/1000000000) := imul_px (-890883083/5000000000) (-170382839/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1822027817/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-69782061/400000000) := imul_px (-1822027817/10000000000) (-69782061/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-26393897/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (22488189/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (419946811/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (957934901/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3899811/16777216) := rpow_mid 9 (by norm_num) rp198 rp199 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (7860021619272644689/256000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (183483/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (5719/1024) (475/32768) (by norm_num) hx9
  have hc9r : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7753036551/10000000000) := cos_encl2 _ (5719/1024) (isub (7565856137/10000000000) (7753036551/10000000000) (imul_nn (7659043953/10000000000) (1531969747/2000000000) pt151.1 hd9.1 (by norm_num)) (imul_nx (-11648477/1250000000) (11648477/1250000000) pt151.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316874519/10000000000) := sin_encl2 _ (5719/1024) (iadd (-6539621971/10000000000) (-6316874519/10000000000) (imul_py (-1285717191/2000000000) (-1285582107/2000000000) pt151.2 hd9.1 (by norm_num)) (imul_px (-6939751/625000000) (6939751/625000000) pt151.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7753036551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316874519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1728725587/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (45054223/250000000) := imul_nn (1728725587/10000000000) (45054223/250000000) hp9 hc9 (by norm_num)
  have hi9 : (-380028631/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-721672631/5000000000) := imul_px (-380028631/2500000000) (-721672631/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (261284647/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (923572649/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1100167713/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-485410361/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3636283/16777216) := rpow_mid 10 (by norm_num) rp200 rp201 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (3294769009563841099/102400000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (199111/262144) (207161/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1587/2048) (4025/262144) (by norm_num) hx10
  have hc10r : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1813079603/2500000000) := cos_encl2 _ (1587/2048) (isub (1759156657/2500000000) (1813079603/2500000000) (imul_nn (7144051417/10000000000) (7144893623/10000000000) pt154.1 hd10.1 (by norm_num)) (imul_px (-107424789/10000000000) (107424789/10000000000) pt154.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7106166859/10000000000) := sin_encl2 _ (1587/2048) (iadd (6885934519/10000000000) (7106166859/10000000000) (imul_nn (3497819167/5000000000) (1749115761/2500000000) pt154.2 hd10.1 (by norm_num)) (imul_px (-21940763/2000000000) (21940763/2000000000) pt154.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1813079603/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7106166859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1497921953/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (785931413/5000000000) := imul_nn (1497921953/10000000000) (785931413/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1465843369/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1540186033/10000000000) := imul_nn (1465843369/10000000000) (1540186033/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (701086297/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (854752031/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (45709457/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (131846959/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (853317/4194304) := rpow_mid 11 (by norm_num) rp202 rp203 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (17155741729229241553/512000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (274121/131072) (278327/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1079/512) (2103/131072) (by norm_num) hx11
  have hc11r : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973836043/10000000000) := cos_encl2 _ (1079/512) (isub (-5250281383/10000000000) (-4973836043/10000000000) (imul_py (-2556193867/5000000000) (-1277932423/2500000000) pt157.1 hd11.1 (by norm_num)) (imul_px (-137893649/10000000000) (137893649/10000000000) pt157.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676413521/10000000000) := sin_encl2 _ (1079/512) (iadd (851125469/1000000000) (8676413521/10000000000) (imul_nn (268540031/312500000) (8594387219/10000000000) pt157.2 hd11.1 (by norm_num)) (imul_nx (-41013151/5000000000) (41013151/5000000000) pt157.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4973836043/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676413521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1068152037/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-496564297/5000000000) := imul_px (-1068152037/10000000000) (-496564297/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (424861733/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1765187063/10000000000) := imul_nn (424861733/2500000000) (1765187063/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1736193151/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (242587953/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (516280647/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (563992547/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (805409/4194304) := rpow_mid 12 (by norm_num) rp204 rp205 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (35556529251803084467/1024000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3502473/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6807/2048) (17289/1048576) (by norm_num) hx12
  have hc12r : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392135403/400000000) := cos_encl2 _ (6807/2048) (isub (-9864452381/10000000000) (-392135403/400000000) (imul_py (-1229323391/1250000000) (-1229156291/1250000000) pt160.1 hd12.1 (by norm_num)) (imul_nx (-29865253/10000000000) (29865253/10000000000) pt160.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824462381/5000000000) := sin_encl2 _ (6807/2048) (iadd (-9867389/50000000) (-824462381/5000000000) (imul_py (-1811324387/10000000000) (-72443127/400000000) pt160.2 hd12.1 (by norm_num)) (imul_nx (-162153413/10000000000) (162153413/10000000000) pt160.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-392135403/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824462381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-378843247/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1846293663/10000000000) := imul_px (-378843247/2000000000) (-1846293663/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-94739007/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-155272863/5000000000) := imul_px (-94739007/2500000000) (-155272863/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-39505771/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (579585867/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (10538541/62500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2509417009/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3054867/16777216) := rpow_mid 13 (by norm_num) rp206 rp207 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (36701860355903711091/1024000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2338331/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9099/2048) (8987/524288) (by norm_num) hx13
  have hc13r : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2497051117/10000000000) := cos_encl2 _ (9099/2048) (isub (-35348661/125000000) (-2497051117/10000000000) (imul_py (-2662667589/10000000000) (-332784551/1250000000) pt163.1 hd13.1 (by norm_num)) (imul_nx (-165225291/10000000000) (165225291/10000000000) pt163.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4795968001/5000000000) := sin_encl2 _ (9099/2048) (iadd (-9684635489/10000000000) (-4795968001/5000000000) (imul_py (-75304639/78125000) (-9637577699/10000000000) pt163.2 hd13.1 (by norm_num)) (imul_nx (-45641697/10000000000) (45641697/10000000000) pt163.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2497051117/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4795968001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-51491479/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-55706559/1250000000) := imul_px (-51491479/1000000000) (-55706559/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-176341971/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-85594363/500000000) := imul_px (-176341971/1000000000) (-85594363/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-336468937/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (26786679/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1545063/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (797529749/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2908169/16777216) := rpow_mid 14 (by norm_num) rp208 rp209 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (472028391618141311/12800000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726211/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2805/512) (18429/1048576) (by norm_num) hx14
  have hc14r : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7060140649/10000000000) := cos_encl2 _ (2805/512) (isub (6805774517/10000000000) (7060140649/10000000000) (imul_nn (6932422161/10000000000) (1386698601/2000000000) pt166.1 hd14.1 (by norm_num)) (imul_nx (-31661911/2500000000) (31661911/2500000000) pt166.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083045663/10000000000) := sin_encl2 _ (2805/512) (iadd (-7327874537/10000000000) (-7083045663/10000000000) (imul_py (-7206016567/10000000000) (-7204903633/10000000000) pt166.2 hd14.1 (by norm_num)) (imul_px (-12185797/1000000000) (12185797/1000000000) pt166.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7060140649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083045663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (577819733/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (244761493/2000000000) := imul_nn (577819733/5000000000) (244761493/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1270216559/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1202720879/10000000000) := imul_px (-1270216559/10000000000) (-1202720879/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (60337699/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (67887043/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1347469709/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-40519113/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (173621/1048576) := rpow_mid 15 (by norm_num) rp210 rp211 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (38749490327558086739/1024000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (149089/1048576) (186783/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (41/256) (18847/1048576) (by norm_num) hx15
  have hc15r : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (12375859/12500000) := cos_encl2 _ (41/256) (isub (9841765723/10000000000) (12375859/12500000) (imul_nn (1233803643/1250000000) (9872023779/10000000000) pt169.1 hd15.1 (by norm_num)) (imul_px (-28663421/10000000000) (28663421/10000000000) pt169.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1772163357/10000000000) := sin_encl2 _ (41/256) (iadd (56681129/400000000) (1772163357/10000000000) (imul_nn (99654187/625000000) (159472459/1000000000) pt169.2 hd15.1 (by norm_num)) (imul_px (-177438767/10000000000) (177438767/10000000000) pt169.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (12375859/12500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1772163357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1595461261/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (819667441/5000000000) := imul_nn (1595461261/10000000000) (819667441/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (114858131/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (293431067/10000000000) := imul_nn (114858131/5000000000) (293431067/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2078162853/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1498537871/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1117753447/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-111760063/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1302181/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 16 (by norm_num) rp212 rp213 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (19836486013257795089/512000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1133489/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (17/16) (19377/1048576) (by norm_num) hx16
  have hc16r : (4704634741/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (628540953/1250000000) := cos_encl2 _ (17/16) (isub (4704634741/10000000000) (628540953/1250000000) (imul_nn (4866065687/10000000000) (2433448339/5000000000) pt172.1 hd16.1 (by norm_num)) (imul_px (-80715473/5000000000) (80715473/5000000000) pt172.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644320707/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4412843213/5000000000) := sin_encl2 _ (17/16) (iadd (8644320707/10000000000) (4412843213/5000000000) (imul_nn (8734257781/10000000000) (1091968669/1250000000) pt172.2 hd16.1 (by norm_num)) (imul_px (-44968537/5000000000) (44968537/5000000000) pt172.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4704634741/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (628540953/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644320707/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4412843213/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (365155099/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (199412793/2500000000) := imul_nn (365155099/5000000000) (199412793/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1341875813/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (350007977/2500000000) := imul_nn (1341875813/10000000000) (350007977/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2808473051/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1897363457/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (112061183/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (257654369/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (625103/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (639095/4194304) := rpow_mid 17 (by norm_num) rp214 rp215 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (10135112435021736071/256000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (495663/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3911/2048) (4945/262144) (by norm_num) hx17
  have hc17r : (-3502140227/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3145730633/10000000000) := cos_encl2 _ (3911/2048) (isub (-3502140227/10000000000) (-3145730633/10000000000) (imul_py (-3324231153/10000000000) (-3323639707/10000000000) pt175.1 hd17.1 (by norm_num)) (imul_px (-88954537/5000000000) (88954537/5000000000) pt175.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1873383669/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186751351/1250000000) := sin_encl2 _ (3911/2048) (iadd (1873383669/2000000000) (1186751351/1250000000) (imul_nn (9429625571/10000000000) (4715651791/5000000000) pt175.2 hd17.1 (by norm_num)) (imul_nx (-31353613/5000000000) (31353613/5000000000) pt175.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3502140227/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3145730633/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1873383669/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1186751351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-266814269/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-234413821/5000000000) := imul_px (-266814269/5000000000) (-234413821/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (11168077/80000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (361655643/2500000000) := imul_nn (11168077/80000000) (361655643/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2274844513/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (415737409/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1620131991/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2734894417/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1117294287/10000000000) (-149286671/2000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (452782591/200000000) (19126233051/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (-4535842573/5000000000) (-3985034957/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (12450150117/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (29535962833/10000000000) := iadd (12450150117/10000000000) (29535962833/10000000000) (iadd (21521835263/10000000000) (37506032747/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3178784193/1000000000) (5814842813/1250000000) hT hS17 (by norm_num)
  have f2 := imul_py (-459376797/5000000000) (-531605809/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (189857309/80000000) (6148145931/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1545372803/2000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (23705332473/10000000000) := isub (1545372803/2000000000) (23705332473/10000000000) (isub (32319447739/10000000000) (23718748049/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (85/128) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (21/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (15383407/1000000000) (179265837/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (9753662951/5000000000) (5058411081/2500000000) hT hi17 (by norm_num)
  have hY := iadd (4915289993/2500000000) (20412910161/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7463764391/10000000000) (-6551225321/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-485974771/10000000000) (-229032829/5000000000) hM hi17 (by norm_num)
  have hYI := isub (-7005698733/10000000000) (-121305011/200000000) v1 v2 (by norm_num)
  have hm := imul_py (-2257080079/10000000000) (-1089477539/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1958567411901/10000000000) (-1954803094863/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (22925491333/5000000000) (48079681397/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (91646572553/10000000000) (104514746459/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (6400841311/10000000000) (6955315237/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (12255926733/1250000000) (870859857/78125000) g1 g2 (by norm_num)
  have g3 := imul_px (-256566901/1000000000) (-268702601/1250000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-70832695671/2500000000) (-13644619677/500000000) hw hi17 (by norm_num)
  have hZI := isub (27032672453/1000000000) (70295290469/2500000000) g3 g4 (by norm_num)
  have hPR2 : (2724319613/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (20251804719/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3021155073/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (28586520869/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2724319613/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3021155073/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (85/128) (43/64) (28645/2048) (639095/4194304) (2724319613/10000000000) (3021155073/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (85/128)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-43/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2647019/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp131 rp132 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (1985520098711295603/204800000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (448433/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6997/2048) (625/131072) (by norm_num) hx2
  have hc2r : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-600714951/625000000) := cos_encl2 _ (6997/2048) (isub (-385497489/400000000) (-600714951/625000000) (imul_py (-962449293/1000000000) (-9624383511/10000000000) pt216.1 hd2.1 (by norm_num)) (imul_nx (-2588859/2000000000) (2588859/2000000000) pt216.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2668691211/10000000000) := sin_encl2 _ (6997/2048) (iadd (-345063549/1250000000) (-2668691211/10000000000) (imul_py (-2714615233/10000000000) (-271458437/1000000000) pt216.2 hd2.1 (by norm_num)) (imul_nx (-45893159/10000000000) (45893159/10000000000) pt216.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-600714951/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2668691211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1223040237/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1516441239/2500000000) := imul_px (-1223040237/2000000000) (-1516441239/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1751613401/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1684207043/10000000000) := imul_px (-1751613401/10000000000) (-1684207043/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (776959763/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (983558761/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1751613401/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1684207043/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4044375/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp134 rp135 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (3146974900887131381/204800000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2951261/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5749/2048) (7773/1048576) (by norm_num) hx3
  have hc3r : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271421/10000000000) := cos_encl2 _ (5749/2048) (isub (-9470198591/10000000000) (-9421271421/10000000000) (imul_py (-2361466193/2500000000) (-236140131/250000000) pt217.1 hd3.1 (by norm_num)) (imul_px (-24333819/10000000000) (24333819/10000000000) pt217.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3352648151/10000000000) := sin_encl2 _ (5749/2048) (iadd (3212515257/10000000000) (3352648151/10000000000) (imul_nn (3282536607/10000000000) (3282626801/10000000000) pt217.2 hd3.1 (by norm_num)) (imul_nx (-1400427/200000000) (1400427/200000000) pt217.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3352648151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-28782493/62500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4542249989/10000000000) := imul_px (-28782493/62500000) (-4542249989/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1548840569/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (326067323/2000000000) := imul_nn (1548840569/10000000000) (326067323/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-144080013/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-121602989/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-6336651/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-13467607/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (835265/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp137 rp138 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (3971040197425255191/204800000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566297/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1125/2048) (9703/1048576) (by norm_num) hx4
  have hc4r : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (428856461/500000000) := cos_encl2 _ (1125/2048) (isub (8480138201/10000000000) (428856461/500000000) (imul_nn (1705690227/2000000000) (4264408143/5000000000) pt218.1 hd4.1 (by norm_num)) (imul_px (-24156467/5000000000) (24156467/5000000000) pt218.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299964683/10000000000) := sin_encl2 _ (1125/2048) (iadd (2570949157/5000000000) (5299964683/10000000000) (imul_nn (1305204933/2500000000) (1044208653/2000000000) pt218.2 hd4.1 (by norm_num)) (imul_px (-39460709/5000000000) (39460709/5000000000) pt218.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (428856461/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299964683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3377515141/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1726673717/5000000000) := imul_nn (3377515141/10000000000) (1726673717/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2047942969/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1066943203/5000000000) := imul_nn (2047942969/10000000000) (1066943203/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (664278769/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2845332489/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1845170137/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1040007989/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5761823/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp140 rp141 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (9220469800329613743/409600000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479877/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (235/64) (1403/131072) (by norm_num) hx5
  have hc5r : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1071501279/1250000000) := cos_encl2 _ (235/64) (isub (-347231263/400000000) (-1071501279/1250000000) (imul_py (-8626643007/10000000000) (-5391343/6250000) pt219.1 hd5.1 (by norm_num)) (imul_nx (-6767321/1250000000) (6767321/1250000000) pt219.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4965139627/10000000000) := sin_encl2 _ (235/64) (iadd (-5150109253/10000000000) (-4965139627/10000000000) (imul_py (-1264442329/2500000000) (-1264369891/2500000000) pt219.2 hd5.1 (by norm_num)) (imul_nx (-92339937/10000000000) (92339937/10000000000) pt219.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1071501279/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4965139627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-603795561/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2943897587/10000000000) := imul_px (-603795561/2000000000) (-2943897587/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1791090513/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-852592459/5000000000) := imul_px (-1791090513/10000000000) (-852592459/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-361862729/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-49282549/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6759953/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18741553/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5104799/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp143 rp144 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (10264989999202176209/409600000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628231/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12745/2048) (3129/262144) (by norm_num) hx6
  have hc6r : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (624321451/625000000) := cos_encl2 _ (12745/2048) (isub (1994821517/2000000000) (624321451/625000000) (imul_nn (499063493/500000000) (9981980941/10000000000) pt220.1 hd6.1 (by norm_num)) (imul_nx (-286491/400000000) (286491/400000000) pt220.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60107193/1250000000) := sin_encl2 _ (12745/2048) (iadd (-719193889/10000000000) (-60107193/1250000000) (imul_py (-60004709/1000000000) (-600004343/10000000000) pt220.2 hd6.1 (by norm_num)) (imul_px (-119146799/10000000000) (119146799/10000000000) pt220.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (624321451/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-60107193/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (379352379/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3082241833/10000000000) := imul_nn (379352379/1250000000) (3082241833/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-221913877/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-29262079/2000000000) := imul_px (-221913877/10000000000) (-29262079/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2672956303/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (596735347/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-167834253/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (45704133/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2304049/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp146 rp147 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (11148119243932537291/409600000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1092789/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4295/2048) (6731/524288) (by norm_num) hx7
  have hc7r : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-614071921/1250000000) := cos_encl2 _ (4295/2048) (isub (-641874943/1250000000) (-614071921/1250000000) (imul_py (-200959779/400000000) (-5023580437/10000000000) pt221.1 hd7.1 (by norm_num)) (imul_px (-111005069/10000000000) (111005069/10000000000) pt221.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (87108563/100000000) := sin_encl2 _ (4295/2048) (iadd (8581143999/10000000000) (87108563/100000000) (imul_nn (2161410967/2500000000) (8646356431/10000000000) pt221.2 hd7.1 (by norm_num)) (imul_nx (-64499869/10000000000) (64499869/10000000000) pt221.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-614071921/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (87108563/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-716003371/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-674653909/5000000000) := imul_px (-716003371/5000000000) (-674653909/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (589232929/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (97168499/400000000) := imul_nn (589232929/2500000000) (97168499/400000000) hp7 hs7 (by norm_num)
  have hS7 : (1240949561/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1634368917/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2189097463/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (132886657/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1054269/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp149 rp150 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (11913120592278423829/409600000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1043233/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4061/1024) (3617/262144) (by norm_num) hx8
  have hc8r : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3344657797/5000000000) := cos_encl2 _ (4061/1024) (isub (-3446259823/5000000000) (-3344657797/5000000000) (imul_py (-6791240847/10000000000) (-6790594393/10000000000) pt222.1 hd8.1 (by norm_num)) (imul_nx (-101278799/10000000000) (101278799/10000000000) pt222.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3622916117/5000000000) := sin_encl2 _ (4061/1024) (iadd (-743393877/1000000000) (-3622916117/5000000000) (imul_py (-3670117429/5000000000) (-3669768073/5000000000) pt222.2 hd8.1 (by norm_num)) (imul_nx (-11712989/1250000000) (11712989/1250000000) pt222.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3344657797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3622916117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-880431327/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-84070421/500000000) := imul_px (-880431327/5000000000) (-84070421/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-949590703/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1821292949/10000000000) := imul_px (-949590703/5000000000) (-1821292949/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-519913093/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-47039503/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (289916057/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (836440191/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1949903/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp152 rp153 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (3146974900888460509/102400000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2935557/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11497/2048) (7675/524288) (by norm_num) hx9
  have hc9r : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932681743/10000000000) := cos_encl2 _ (11497/2048) (isub (3875082277/5000000000) (7932681743/10000000000) (imul_nn (3920501513/5000000000) (7841843271/10000000000) pt223.1 hd9.1 (by norm_num)) (imul_nx (-11354809/1250000000) (11354809/1250000000) pt223.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044909341/5000000000) := sin_encl2 _ (11497/2048) (iadd (-6320075503/10000000000) (-3044909341/5000000000) (imul_py (-6205279537/10000000000) (-775576831/1250000000) pt223.2 hd9.1 (by norm_num)) (imul_px (-57397983/5000000000) (57397983/5000000000) pt223.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7932681743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044909341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (900749511/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (937926237/5000000000) := imul_nn (900749511/5000000000) (937926237/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-298903439/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-28311147/200000000) := imul_px (-298903439/2000000000) (-28311147/200000000) hp9 hs9 (by norm_num)
  have hS9 : (1281585929/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1828812971/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-602300569/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-579117159/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1818139/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp155 rp156 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (1319150999775752719/40960000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (860301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1649/2048) (16013/1048576) (by norm_num) hx10
  have hc10r : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3519971579/5000000000) := cos_encl2 _ (1649/2048) (isub (6818939107/10000000000) (3519971579/5000000000) (imul_nn (3464518553/5000000000) (6929845159/10000000000) pt224.1 hd10.1 (by norm_num)) (imul_px (-110097999/10000000000) (110097999/10000000000) pt224.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (182883791/250000000) := sin_encl2 _ (1649/2048) (iadd (7102857053/10000000000) (182883791/250000000) (imul_nn (3604342007/5000000000) (7209524679/10000000000) pt224.2 hd10.1 (by norm_num)) (imul_px (-105826961/10000000000) (105826961/10000000000) pt224.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3519971579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (182883791/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1477930441/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1553529327/10000000000) := imul_nn (1477930441/10000000000) (1553529327/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (30789331/200000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (807152349/5000000000) := imul_nn (30789331/200000000) (807152349/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (275951637/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1691171149/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (83716353/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1035187539/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3413263/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp158 rp159 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (6868771008928249693/204800000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2225843/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1095/512) (16717/1048576) (by norm_num) hx11
  have hc11r : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5243335887/10000000000) := cos_encl2 _ (1095/512) (isub (-1378206423/2500000000) (-5243335887/10000000000) (imul_py (-5378422543/10000000000) (-1344434759/2500000000) pt225.1 hd11.1 (by norm_num)) (imul_px (-134403149/10000000000) (134403149/10000000000) pt225.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1703240173/2000000000) := sin_encl2 _ (1095/512) (iadd (8343637703/10000000000) (1703240173/2000000000) (imul_nn (21073459/25000000) (1053806871/1250000000) pt225.2 hd11.1 (by norm_num)) (imul_nx (-85745897/10000000000) (85745897/10000000000) pt225.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5243335887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1703240173/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-571387317/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-266684359/2500000000) := imul_px (-571387317/5000000000) (-266684359/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (848741229/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1765355711/10000000000) := imul_nn (848741229/5000000000) (1765355711/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (202092717/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1157802431/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (203234787/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (11202173/40000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3221631/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp161 rp162 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (14236030196630083927/409600000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3536729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3437/1024) (17241/1048576) (by norm_num) hx12
  have hc12r : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2433425491/2500000000) := cos_encl2 _ (3437/1024) (isub (-4902566869/5000000000) (-2433425491/2500000000) (imul_py (-1954015637/2000000000) (-9768757517/10000000000) pt226.1 hd12.1 (by norm_num)) (imul_nx (-35055553/10000000000) (35055553/10000000000) pt226.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971104029/10000000000) := sin_encl2 _ (3437/1024) (iadd (-2292677319/10000000000) (-1971104029/10000000000) (imul_py (-2132034773/10000000000) (-85269863/400000000) pt226.2 hd12.1 (by norm_num)) (imul_nx (-80321273/5000000000) (80321273/5000000000) pt226.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2433425491/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971104029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1919734207/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1869106053/10000000000) := imul_px (-1919734207/10000000000) (-1869106053/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-44888027/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-378499617/10000000000) := imul_px (-44888027/1000000000) (-378499617/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-302992471/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (446498809/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3958669/25000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2422043633/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1527431/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp164 rp165 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (14694594868891771671/409600000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1177965/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (573/128) (4461/262144) (by norm_num) hx13
  have hc13r : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2170664883/10000000000) := cos_encl2 _ (573/128) (isub (-1250965103/5000000000) (-2170664883/10000000000) (imul_py (-23364667/100000000) (-2336128389/10000000000) pt227.1 hd13.1 (by norm_num)) (imul_nx (-82731753/5000000000) (82731753/5000000000) pt227.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9682047307/10000000000) := sin_encl2 _ (573/128) (iadd (-9762976197/10000000000) (-9682047307/10000000000) (imul_py (-9723215691/10000000000) (-9721807813/10000000000) pt227.2 hd13.1 (by norm_num)) (imul_nx (-19880253/5000000000) (19880253/5000000000) pt227.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2170664883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9682047307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-116195729/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-395243267/10000000000) := imul_px (-116195729/2500000000) (-395243267/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1813665519/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-440736389/2500000000) := imul_px (-1813665519/10000000000) (-440736389/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-767775387/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (25627771/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-230197919/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (659098077/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (727041/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2968751/16777216) := rpow_mid 14 (by norm_num) rp167 rp168 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (188989493017005491/5120000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5799951/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2823/512) (18447/1048576) (by norm_num) hx14
  have hc14r : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228278083/312500000) := cos_encl2 _ (2823/512) (isub (7058975909/10000000000) (228278083/312500000) (imul_nn (1795345387/2500000000) (7182493017/10000000000) pt228.1 hd14.1 (by norm_num)) (imul_nx (-122405639/10000000000) (122405639/10000000000) pt228.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3415212113/5000000000) := sin_encl2 _ (2823/512) (iadd (-1771053987/2500000000) (-3415212113/5000000000) (imul_py (-6957858441/10000000000) (-6956781733/10000000000) pt228.2 hd14.1 (by norm_num)) (imul_px (-126357507/10000000000) (126357507/10000000000) pt228.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (228278083/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3415212113/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (152950433/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (129261167/1000000000) := imul_nn (152950433/1250000000) (129261167/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-39173799/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-147998287/1250000000) := imul_px (-39173799/312500000) (-147998287/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (455828077/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (335966803/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1483759487/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-524888219/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2777931/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1418667/8388608) := rpow_mid 15 (by norm_num) rp170 rp171 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (15514419602109181559/409600000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (224099/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (401/2048) (18787/1048576) (by norm_num) hx15
  have hc15r : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843779177/10000000000) := cos_encl2 _ (401/2048) (isub (9772490263/10000000000) (9843779177/10000000000) (imul_nn (1961469507/2000000000) (1961784381/2000000000) pt229.1 hd15.1 (by norm_num)) (imul_px (-4357159/1250000000) (4357159/1250000000) pt229.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2121264083/10000000000) := sin_encl2 _ (401/2048) (iadd (4423663/25000000) (2121264083/10000000000) (imul_nn (1945208509/10000000000) (972760387/5000000000) pt229.2 hd15.1 (by norm_num)) (imul_px (-175743309/10000000000) (175743309/10000000000) pt229.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843779177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2121264083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (161810539/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (332952611/2000000000) := imul_nn (161810539/1000000000) (332952611/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (36622973/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (71748909/2000000000) := imul_nn (36622973/1250000000) (71748909/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (2073933467/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3008630267/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1190775703/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-83071837/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1330695/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 16 (by norm_num) rp173 rp174 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (7942080394853162909/204800000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132595/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1125/1024) (19405/1048576) (by norm_num) hx16
  have hc16r : (2191275137/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4712953809/10000000000) := cos_encl2 _ (1125/1024) (isub (2191275137/5000000000) (4712953809/10000000000) (imul_nn (1136840659/2500000000) (4548141447/10000000000) pt230.1 hd16.1 (by norm_num)) (imul_px (-82406181/5000000000) (82406181/5000000000) pt230.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1102521327/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4495015949/5000000000) := sin_encl2 _ (1125/1024) (iadd (1102521327/1250000000) (4495015949/5000000000) (imul_nn (7123471/8000000) (2226465941/2500000000) pt230.2 hd16.1 (by norm_num)) (imul_px (-42084067/5000000000) (42084067/5000000000) pt230.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2191275137/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4712953809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1102521327/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4495015949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (695209233/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (763993771/10000000000) := imul_nn (695209233/10000000000) (763993771/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (699577149/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (91083117/625000000) := imul_nn (699577149/5000000000) (91083117/625000000) hp16 hs16 (by norm_num)
  have hS16 : (27691427/100000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1886312019/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (41675719/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (645593099/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2556375/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1306797/8388608) := rpow_mid 17 (by norm_num) rp176 rp177 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (4057869812023169051/102400000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1030757/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (997/512) (9829/524288) (by norm_num) hx17
  have hc17r : (-1925368759/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750701477/5000000000) := cos_encl2 _ (997/512) (isub (-1925368759/5000000000) (-1750701477/5000000000) (imul_py (-735278653/2000000000) (-3675747207/10000000000) pt231.1 hd17.1 (by norm_num)) (imul_px (-174344253/10000000000) (174344253/10000000000) pt231.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229127739/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368607099/10000000000) := sin_encl2 _ (997/512) (iadd (9229127739/10000000000) (9368607099/10000000000) (imul_nn (1162256287/1250000000) (4649842271/5000000000) pt231.2 hd17.1 (by norm_num)) (imul_nx (-68922557/10000000000) (68922557/10000000000) pt231.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1925368759/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1750701477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229127739/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9368607099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-599876909/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-533515153/10000000000) := imul_px (-599876909/10000000000) (-533515153/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (56250361/400000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (291892711/2000000000) := imul_nn (56250361/400000000) (291892711/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2169265791/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (647821777/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (80731881/500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2750649753/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2461161/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1258687/8388608) := rpow_mid 18 (by norm_num) rp179 rp180 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (2069867475122717287/51200000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2900527/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2813/1024) (20015/1048576) (by norm_num) hx18
  have hc18r : (-1861033977/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156753663/10000000000) := cos_encl2 _ (2813/1024) (isub (-1861033977/2000000000) (-9156753663/10000000000) (imul_py (-4615901331/5000000000) (-4615060443/5000000000) pt232.1 hd18.1 (by norm_num)) (imul_px (-73367223/10000000000) (73367223/10000000000) pt232.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3666757739/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2009943699/5000000000) := sin_encl2 _ (2813/1024) (iadd (3666757739/10000000000) (2009943699/5000000000) (imul_nn (3842972463/10000000000) (1921836337/5000000000) pt232.2 hd18.1 (by norm_num)) (imul_nx (-44053681/2500000000) (44053681/2500000000) pt232.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1861033977/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156753663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3666757739/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2009943699/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1396214529/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1343264877/10000000000) := imul_px (-1396214529/10000000000) (-1343264877/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (8404703/156250000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (603172781/10000000000) := imul_nn (8404703/156250000) (603172781/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (386525631/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (236980501/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (538134653/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1676911267/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2374363/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (607405/4194304) := rpow_mid 19 (by norm_num) rp182 rp183 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (16868690911639143771/409600000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3653023/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7175/2048) (20577/1048576) (by norm_num) hx19
  have hc19r : (-2355496773/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9281257187/10000000000) := cos_encl2 _ (7175/2048) (isub (-2355496773/2500000000) (-9281257187/10000000000) (imul_py (-1870504507/2000000000) (-584420109/625000000) pt233.1 hd19.1 (by norm_num)) (imul_nx (-69464557/10000000000) (69464557/10000000000) pt233.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3723351147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1677803159/5000000000) := sin_encl2 _ (7175/2048) (iadd (-3723351147/10000000000) (-1677803159/5000000000) (imul_py (-1769909761/5000000000) (-3539137943/10000000000) pt233.2 hd19.1 (by norm_num)) (imul_nx (-1468253/80000000) (1468253/80000000) pt233.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2355496773/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9281257187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3723351147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1677803159/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-272892097/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1313511947/10000000000) := imul_px (-272892097/2000000000) (-1313511947/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-67400399/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-118723921/2500000000) := imul_px (-67400399/1250000000) (-118723921/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-591409223/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (582332061/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (80666771/500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (57578537/200000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2294849/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2349197/16777216) := rpow_mid 20 (by norm_num) rp235 rp236 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (17162550195185417721/409600000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2202657/524288) (2223583/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8645/2048) (10463/524288) (by norm_num) hx20
  have hc20r : (-611599129/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4539911883/10000000000) := cos_encl2 _ (8645/2048) (isub (-611599129/1250000000) (-4539911883/10000000000) (imul_py (-943364419/2000000000) (-235794141/500000000) pt234.1 hd20.1 (by norm_num)) (imul_nx (-175970937/10000000000) (175970937/10000000000) pt234.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4455908923/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8721798597/10000000000) := sin_encl2 _ (8645/2048) (iadd (-4455908923/5000000000) (-8721798597/10000000000) (imul_py (-8817686167/10000000000) (-2203982569/2500000000) pt234.2 hd20.1 (by norm_num)) (imul_nx (-94131679/10000000000) (94131679/10000000000) pt234.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-611599129/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4539911883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4455908923/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8721798597/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-685103817/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-3881161/62500000) := imul_px (-685103817/10000000000) (-3881161/62500000) hp20 hc20 (by norm_num)
  have hi20 : (-62392997/500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1192999529/10000000000) := imul_px (-62392997/500000000) (-1192999529/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-15956413/125000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-38653699/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (9136887/250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1685927321/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (277711/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2275171/16777216) := rpow_mid 21 (by norm_num) rp238 rp239 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (17442069045712093649/409600000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1290937/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (2511/512) (5305/262144) (by norm_num) hx21
  have hc21r : (53383623/312500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2105975721/10000000000) := cos_encl2 _ (2511/512) (isub (53383623/312500000) (2105975721/10000000000) (imul_nn (1906930549/10000000000) (476830277/2500000000) pt237.1 hd21.1 (by norm_num)) (imul_nx (-198654613/10000000000) (198654613/10000000000) pt237.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9855019651/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305494149/312500000) := sin_encl2 _ (2511/512) (iadd (-9855019651/10000000000) (-305494149/312500000) (imul_py (-2454105313/2500000000) (-9814411167/10000000000) pt237.2 hd21.1 (by norm_num)) (imul_px (-38598399/10000000000) (38598399/10000000000) pt237.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (53383623/312500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2105975721/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9855019651/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-305494149/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (113107447/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (285592967/10000000000) := imul_nn (113107447/5000000000) (285592967/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-668223349/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1294541711/10000000000) := imul_px (-668223349/5000000000) (-1294541711/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-525149073/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (61734817/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-485485609/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (39138561/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (-42442687/5000000000) (90259997/2500000000) hM hS21 (by norm_num)
  have e2 := imul_px (-3398399263/2500000000) (273969927/500000000) hT hI21 (by norm_num)
  have e3 := icmul (2375256387/5000000000) (5997452307/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-2231992413/2500000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (2367578167/2000000000) := iadd (-2231992413/2500000000) (2367578167/2000000000) (iadd (-6839241213/5000000000) (22814213/39062500) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3676043511/2500000000) (432143719/1250000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-33634701/2500000000) (333771357/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-14032690329/5000000000) (-27185375931/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (1214743053/1000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (15828534607/5000000000) := isub (1214743053/1000000000) (15828534607/5000000000) (isub (-15037945401/10000000000) (897922139/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (85/128) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-98172583/10000000000) (-15198813/2000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-4677563443/2500000000) (-18106517241/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-3761685271/2000000000) (-9091255653/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (316402619/1000000000) (1999150769/5000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (217442553/5000000000) (459403553/10000000000) hM hi21 (by norm_num)
  have hYI := isub (2704622637/10000000000) (222713527/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-570678711/2500000000) (-2204589843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-490570678711/2500000000) (-30601795651/156250000) hm hsq (by norm_num)
  have hwi := imul_nn (43708801269/10000000000) (147/32) hT h2s (by norm_num)
  have g1 := imul_py (-56041414263/10000000000) (-2215226227/500000000) hw hr21 (by norm_num)
  have g2 := imul_px (-6139302019/10000000000) (-2829143319/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-31090358141/5000000000) (-24981405589/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (123594773/1250000000) (1311942693/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (25353792577/1000000000) (6556215637/250000000) hw hi21 (by norm_num)
  have hZI := isub (-8164370853/312500000) (-252225983077/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-41731437/5000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (2104383889/1000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1166122101/1250000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (14651930569/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_zero
  have hdI : (1166122101/1250000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (21/32) (85/128) (14) (2275171/16777216) (0) (1166122101/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (85/128) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-43/128) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10588081/16777216) := rpow_mid 2 (by norm_num) rp184 rp185 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (1985520098711295603/204800000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (448433/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6997/2048) (625/131072) (by norm_num) hx2
  have hc2r : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-600714951/625000000) := cos_encl2 _ (6997/2048) (isub (-385497489/400000000) (-600714951/625000000) (imul_py (-962449293/1000000000) (-9624383511/10000000000) pt216.1 hd2.1 (by norm_num)) (imul_nx (-2588859/2000000000) (2588859/2000000000) pt216.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2668691211/10000000000) := sin_encl2 _ (6997/2048) (iadd (-345063549/1250000000) (-2668691211/10000000000) (imul_py (-2714615233/10000000000) (-271458437/1000000000) pt216.2 hd2.1 (by norm_num)) (imul_nx (-45893159/10000000000) (45893159/10000000000) pt216.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-600714951/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2668691211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3041087567/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3016503369/5000000000) := imul_px (-3041087567/5000000000) (-3016503369/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1742153553/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-418777867/2500000000) := imul_px (-1742153553/10000000000) (-418777867/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1958912433/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1983496631/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1742153553/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-418777867/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8088755/16777216) := rpow_mid 3 (by norm_num) rp186 rp187 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (3146974900887131381/204800000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2951261/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5749/2048) (7773/1048576) (by norm_num) hx3
  have hc3r : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271421/10000000000) := cos_encl2 _ (5749/2048) (isub (-9470198591/10000000000) (-9421271421/10000000000) (imul_py (-2361466193/2500000000) (-236140131/250000000) pt217.1 hd3.1 (by norm_num)) (imul_px (-24333819/10000000000) (24333819/10000000000) pt217.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3352648151/10000000000) := sin_encl2 _ (5749/2048) (iadd (3212515257/10000000000) (3352648151/10000000000) (imul_nn (3282536607/10000000000) (3282626801/10000000000) pt217.2 hd3.1 (by norm_num)) (imul_nx (-1400427/200000000) (1400427/200000000) pt217.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3352648151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2282920963/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-900686211/2000000000) := imul_px (-2282920963/5000000000) (-900686211/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (767801941/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1616403431/10000000000) := imul_nn (767801941/5000000000) (1616403431/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-32400853/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-536437793/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-206549671/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-58708037/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6682125/16777216) := rpow_mid 4 (by norm_num) rp188 rp189 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (3971040197425255191/204800000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566297/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1125/2048) (9703/1048576) (by norm_num) hx4
  have hc4r : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (428856461/500000000) := cos_encl2 _ (1125/2048) (isub (8480138201/10000000000) (428856461/500000000) (imul_nn (1705690227/2000000000) (4264408143/5000000000) pt218.1 hd4.1 (by norm_num)) (imul_px (-24156467/5000000000) (24156467/5000000000) pt218.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299964683/10000000000) := sin_encl2 _ (1125/2048) (iadd (2570949157/5000000000) (5299964683/10000000000) (imul_nn (1305204933/2500000000) (1044208653/2000000000) pt218.2 hd4.1 (by norm_num)) (imul_px (-39460709/5000000000) (39460709/5000000000) pt218.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (428856461/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299964683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (668226489/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (854036951/2500000000) := imul_nn (668226489/2000000000) (854036951/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (405176493/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (84436003/400000000) := imul_nn (405176493/2000000000) (84436003/400000000) hp4 hs4 (by norm_num)
  have hS4 : (538623077/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2879710011/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (909666397/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1026096019/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1440457/4194304) := rpow_mid 5 (by norm_num) rp190 rp191 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (9220469800329613743/409600000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479877/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (235/64) (1403/131072) (by norm_num) hx5
  have hc5r : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1071501279/1250000000) := cos_encl2 _ (235/64) (isub (-347231263/400000000) (-1071501279/1250000000) (imul_py (-8626643007/10000000000) (-5391343/6250000) pt219.1 hd5.1 (by norm_num)) (imul_nx (-6767321/1250000000) (6767321/1250000000) pt219.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4965139627/10000000000) := sin_encl2 _ (235/64) (iadd (-5150109253/10000000000) (-4965139627/10000000000) (imul_py (-1264442329/2500000000) (-1264369891/2500000000) pt219.2 hd5.1 (by norm_num)) (imul_nx (-92339937/10000000000) (92339937/10000000000) pt219.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1071501279/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4965139627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2981255671/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-363389197/1250000000) := imul_px (-2981255671/10000000000) (-363389197/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-884355417/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-841939313/5000000000) := imul_px (-884355417/5000000000) (-841939313/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-144070143/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-5480713/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1265549/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (92078353/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1276201/4194304) := rpow_mid 6 (by norm_num) rp192 rp193 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (10264989999202176209/409600000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628231/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12745/2048) (3129/262144) (by norm_num) hx6
  have hc6r : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (624321451/625000000) := cos_encl2 _ (12745/2048) (isub (1994821517/2000000000) (624321451/625000000) (imul_nn (499063493/500000000) (9981980941/10000000000) pt220.1 hd6.1 (by norm_num)) (imul_nx (-286491/400000000) (286491/400000000) pt220.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60107193/1250000000) := sin_encl2 _ (12745/2048) (iadd (-719193889/10000000000) (-60107193/1250000000) (imul_py (-60004709/1000000000) (-600004343/10000000000) pt220.2 hd6.1 (by norm_num)) (imul_px (-119146799/10000000000) (119146799/10000000000) pt220.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (624321451/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-60107193/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2992633089/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3039396897/10000000000) := imul_nn (2992633089/10000000000) (3039396897/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-109414573/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-72138293/5000000000) := imul_px (-109414573/5000000000) (-72138293/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2704492803/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (752998333/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-84103593/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (112018413/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4608103/16777216) := rpow_mid 7 (by norm_num) rp194 rp195 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (11148119243932537291/409600000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1092789/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4295/2048) (6731/524288) (by norm_num) hx7
  have hc7r : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-614071921/1250000000) := cos_encl2 _ (4295/2048) (isub (-641874943/1250000000) (-614071921/1250000000) (imul_py (-200959779/400000000) (-5023580437/10000000000) pt221.1 hd7.1 (by norm_num)) (imul_px (-111005069/10000000000) (111005069/10000000000) pt221.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (87108563/100000000) := sin_encl2 _ (4295/2048) (iadd (8581143999/10000000000) (87108563/100000000) (imul_nn (2161410967/2500000000) (8646356431/10000000000) pt221.2 hd7.1 (by norm_num)) (imul_nx (-64499869/10000000000) (64499869/10000000000) pt221.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-614071921/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (87108563/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1410401273/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-265790067/2000000000) := imul_px (-1410401273/10000000000) (-265790067/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (464274371/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1196280809/5000000000) := imul_nn (464274371/2000000000) (1196280809/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (129409153/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1683042997/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2153164669/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (654149611/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4217081/16777216) := rpow_mid 8 (by norm_num) rp196 rp197 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (11913120592278423829/409600000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1043233/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4061/1024) (3617/262144) (by norm_num) hx8
  have hc8r : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3344657797/5000000000) := cos_encl2 _ (4061/1024) (isub (-3446259823/5000000000) (-3344657797/5000000000) (imul_py (-6791240847/10000000000) (-6790594393/10000000000) pt222.1 hd8.1 (by norm_num)) (imul_nx (-101278799/10000000000) (101278799/10000000000) pt222.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3622916117/5000000000) := sin_encl2 _ (4061/1024) (iadd (-743393877/1000000000) (-3622916117/5000000000) (imul_py (-3670117429/5000000000) (-3669768073/5000000000) pt222.2 hd8.1 (by norm_num)) (imul_nx (-11712989/1250000000) (11712989/1250000000) pt222.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3344657797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3622916117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-17324873/100000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1654313791/10000000000) := imul_px (-17324873/100000000) (-1654313791/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-11678607/62500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-895972093/5000000000) := imul_px (-11678607/62500000) (-895972093/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-43839577/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (14364603/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (284587549/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (412327129/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3899811/16777216) := rpow_mid 9 (by norm_num) rp198 rp199 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (3146974900888460509/102400000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2935557/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11497/2048) (7675/524288) (by norm_num) hx9
  have hc9r : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932681743/10000000000) := cos_encl2 _ (11497/2048) (isub (3875082277/5000000000) (7932681743/10000000000) (imul_nn (3920501513/5000000000) (7841843271/10000000000) pt223.1 hd9.1 (by norm_num)) (imul_nx (-11354809/1250000000) (11354809/1250000000) pt223.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044909341/5000000000) := sin_encl2 _ (11497/2048) (iadd (-6320075503/10000000000) (-3044909341/5000000000) (imul_py (-6205279537/10000000000) (-775576831/1250000000) pt223.2 hd9.1 (by norm_num)) (imul_px (-57397983/5000000000) (57397983/5000000000) pt223.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7932681743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044909341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1770838293/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1843926879/10000000000) := imul_nn (1770838293/10000000000) (1843926879/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1469081639/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1391465181/10000000000) := imul_px (-1469081639/10000000000) (-1391465181/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1332442523/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (374531217/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-118449409/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-566810923/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3636283/16777216) := rpow_mid 10 (by norm_num) rp200 rp201 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (1319150999775752719/40960000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (860301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1649/2048) (16013/1048576) (by norm_num) hx10
  have hc10r : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3519971579/5000000000) := cos_encl2 _ (1649/2048) (isub (6818939107/10000000000) (3519971579/5000000000) (imul_nn (3464518553/5000000000) (6929845159/10000000000) pt224.1 hd10.1 (by norm_num)) (imul_px (-110097999/10000000000) (110097999/10000000000) pt224.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (182883791/250000000) := sin_encl2 _ (1649/2048) (iadd (7102857053/10000000000) (182883791/250000000) (imul_nn (3604342007/5000000000) (7209524679/10000000000) pt224.2 hd10.1 (by norm_num)) (imul_px (-105826961/10000000000) (105826961/10000000000) pt224.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3519971579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (182883791/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (36289543/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (6103331/40000000) := imul_nn (36289543/250000000) (6103331/40000000) hp10 hc10 (by norm_num)
  have hi10 : (378005189/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (12386911/78125000) := imul_nn (378005189/2500000000) (12386911/78125000) hp10 hs10 (by norm_num)
  have hS10 : (2784024243/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (679697767/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (163763333/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (203742737/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (853317/4194304) := rpow_mid 11 (by norm_num) rp202 rp203 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (6868771008928249693/204800000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2225843/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1095/512) (16717/1048576) (by norm_num) hx11
  have hc11r : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5243335887/10000000000) := cos_encl2 _ (1095/512) (isub (-1378206423/2500000000) (-5243335887/10000000000) (imul_py (-5378422543/10000000000) (-1344434759/2500000000) pt225.1 hd11.1 (by norm_num)) (imul_px (-134403149/10000000000) (134403149/10000000000) pt225.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1703240173/2000000000) := sin_encl2 _ (1095/512) (iadd (8343637703/10000000000) (1703240173/2000000000) (imul_nn (21073459/25000000) (1053806871/1250000000) pt225.2 hd11.1 (by norm_num)) (imul_nx (-85745897/10000000000) (85745897/10000000000) pt225.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5243335887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1703240173/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1121565791/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1046939777/10000000000) := imul_px (-1121565791/10000000000) (-1046939777/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (333195751/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (866296169/5000000000) := imul_nn (333195751/2000000000) (866296169/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (415614613/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1175774529/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1993505421/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2751306023/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (805409/4194304) := rpow_mid 12 (by norm_num) rp204 rp205 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (14236030196630083927/409600000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3536729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3437/1024) (17241/1048576) (by norm_num) hx12
  have hc12r : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2433425491/2500000000) := cos_encl2 _ (3437/1024) (isub (-4902566869/5000000000) (-2433425491/2500000000) (imul_py (-1954015637/2000000000) (-9768757517/10000000000) pt226.1 hd12.1 (by norm_num)) (imul_nx (-35055553/10000000000) (35055553/10000000000) pt226.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971104029/10000000000) := sin_encl2 _ (3437/1024) (iadd (-2292677319/10000000000) (-1971104029/10000000000) (imul_py (-2132034773/10000000000) (-85269863/400000000) pt226.2 hd12.1 (by norm_num)) (imul_nx (-80321273/5000000000) (80321273/5000000000) pt226.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2433425491/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971104029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-470706401/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-366634017/2000000000) := imul_px (-470706401/2500000000) (-366634017/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-220125073/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-14848899/400000000) := imul_px (-220125073/5000000000) (-14848899/400000000) hp12 hs12 (by norm_num)
  have hS12 : (-13772947/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (518378973/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (62130211/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (595020887/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3054867/16777216) := rpow_mid 13 (by norm_num) rp206 rp207 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (14694594868891771671/409600000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1177965/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (573/128) (4461/262144) (by norm_num) hx13
  have hc13r : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2170664883/10000000000) := cos_encl2 _ (573/128) (isub (-1250965103/5000000000) (-2170664883/10000000000) (imul_py (-23364667/100000000) (-2336128389/10000000000) pt227.1 hd13.1 (by norm_num)) (imul_nx (-82731753/5000000000) (82731753/5000000000) pt227.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9682047307/10000000000) := sin_encl2 _ (573/128) (iadd (-9762976197/10000000000) (-9682047307/10000000000) (imul_py (-9723215691/10000000000) (-9721807813/10000000000) pt227.2 hd13.1 (by norm_num)) (imul_nx (-19880253/5000000000) (19880253/5000000000) pt227.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2170664883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9682047307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-455562117/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-387401829/10000000000) := imul_px (-455562117/10000000000) (-387401829/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-11110527/62500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-43199239/250000000) := imul_px (-11110527/62500000) (-43199239/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-675929269/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (16372143/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-44885809/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (163028497/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2908169/16777216) := rpow_mid 14 (by norm_num) rp208 rp209 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (188989493017005491/5120000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5799951/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2823/512) (18447/1048576) (by norm_num) hx14
  have hc14r : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228278083/312500000) := cos_encl2 _ (2823/512) (isub (7058975909/10000000000) (228278083/312500000) (imul_nn (1795345387/2500000000) (7182493017/10000000000) pt228.1 hd14.1 (by norm_num)) (imul_nx (-122405639/10000000000) (122405639/10000000000) pt228.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3415212113/5000000000) := sin_encl2 _ (2823/512) (iadd (-1771053987/2500000000) (-3415212113/5000000000) (imul_py (-6957858441/10000000000) (-6956781733/10000000000) pt228.2 hd14.1 (by norm_num)) (imul_px (-126357507/10000000000) (126357507/10000000000) pt228.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (228278083/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3415212113/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (149829221/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1266233911/10000000000) := imul_nn (149829221/1250000000) (1266233911/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-613990343/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-231965011/2000000000) := imul_px (-613990343/5000000000) (-231965011/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (522704499/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (279442211/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1452409731/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-507711067/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (173621/1048576) := rpow_mid 15 (by norm_num) rp210 rp211 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (15514419602109181559/409600000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (224099/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (401/2048) (18787/1048576) (by norm_num) hx15
  have hc15r : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843779177/10000000000) := cos_encl2 _ (401/2048) (isub (9772490263/10000000000) (9843779177/10000000000) (imul_nn (1961469507/2000000000) (1961784381/2000000000) pt229.1 hd15.1 (by norm_num)) (imul_px (-4357159/1250000000) (4357159/1250000000) pt229.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2121264083/10000000000) := sin_encl2 _ (401/2048) (iadd (4423663/25000000) (2121264083/10000000000) (imul_nn (1945208509/10000000000) (972760387/5000000000) pt229.2 hd15.1 (by norm_num)) (imul_px (-175743309/10000000000) (175743309/10000000000) pt229.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843779177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2121264083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (99014433/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1629912171/10000000000) := imul_nn (99014433/625000000) (1629912171/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (8964071/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (87808607/2500000000) := imul_nn (8964071/312500000) (87808607/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (2106935427/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1513561613/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1165559459/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-156476639/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1302181/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 16 (by norm_num) rp212 rp213 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (7942080394853162909/204800000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132595/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1125/1024) (19405/1048576) (by norm_num) hx16
  have hc16r : (2191275137/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4712953809/10000000000) := cos_encl2 _ (1125/1024) (isub (2191275137/5000000000) (4712953809/10000000000) (imul_nn (1136840659/2500000000) (4548141447/10000000000) pt230.1 hd16.1 (by norm_num)) (imul_px (-82406181/5000000000) (82406181/5000000000) pt230.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1102521327/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4495015949/5000000000) := sin_encl2 _ (1125/1024) (iadd (1102521327/1250000000) (4495015949/5000000000) (imul_nn (7123471/8000000) (2226465941/2500000000) pt230.2 hd16.1 (by norm_num)) (imul_px (-42084067/5000000000) (42084067/5000000000) pt230.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2191275137/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4712953809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1102521327/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4495015949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (680312359/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (14952459/200000000) := imul_nn (680312359/10000000000) (14952459/200000000) hp16 hc16 (by norm_num)
  have hi16 : (1369173359/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (713051139/5000000000) := imul_nn (1369173359/10000000000) (713051139/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1393623893/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (58980409/156250000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (2036139/100000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1269625639/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (625103/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (639095/4194304) := rpow_mid 17 (by norm_num) rp214 rp215 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (4057869812023169051/102400000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1030757/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (997/512) (9829/524288) (by norm_num) hx17
  have hc17r : (-1925368759/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750701477/5000000000) := cos_encl2 _ (997/512) (isub (-1925368759/5000000000) (-1750701477/5000000000) (imul_py (-735278653/2000000000) (-3675747207/10000000000) pt231.1 hd17.1 (by norm_num)) (imul_px (-174344253/10000000000) (174344253/10000000000) pt231.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229127739/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368607099/10000000000) := sin_encl2 _ (997/512) (iadd (9229127739/10000000000) (9368607099/10000000000) (imul_nn (1162256287/1250000000) (4649842271/5000000000) pt231.2 hd17.1 (by norm_num)) (imul_nx (-68922557/10000000000) (68922557/10000000000) pt231.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1925368759/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1750701477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229127739/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9368607099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-586745047/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-260917841/5000000000) := imul_px (-586745047/10000000000) (-260917841/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1375473841/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1427514543/10000000000) := imul_nn (1375473841/10000000000) (1427514543/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2200502739/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1626455247/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1579087741/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1348570091/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (37597/262144) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1230583/8388608) := rpow_mid 18 (by norm_num) rp240 rp241 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (2069867475122717287/51200000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2900527/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2813/1024) (20015/1048576) (by norm_num) hx18
  have hc18r : (-1861033977/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156753663/10000000000) := cos_encl2 _ (2813/1024) (isub (-1861033977/2000000000) (-9156753663/10000000000) (imul_py (-4615901331/5000000000) (-4615060443/5000000000) pt232.1 hd18.1 (by norm_num)) (imul_px (-73367223/10000000000) (73367223/10000000000) pt232.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3666757739/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2009943699/5000000000) := sin_encl2 _ (2813/1024) (iadd (3666757739/10000000000) (2009943699/5000000000) (imul_nn (3842972463/10000000000) (1921836337/5000000000) pt232.2 hd18.1 (by norm_num)) (imul_nx (-44053681/2500000000) (44053681/2500000000) pt232.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1861033977/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156753663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3666757739/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2009943699/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1365039811/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-41039761/312500000) := imul_px (-1365039811/10000000000) (-41039761/312500000) hp18 hc18 (by norm_num)
  have hi18 : (65736337/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (589705121/10000000000) := imul_nn (65736337/1250000000) (589705121/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (52216433/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (969819071/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2104978437/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3286845303/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-651597189/10000000000) (-274136273/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (29441946937/10000000000) (23007917121/5000000000) hT hI18 (by norm_num)
  have e3 := icmul (-12285358299/5000000000) (-369357849/156250000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (84392663/200000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (22102795633/10000000000) := iadd (84392663/200000000) (22102795633/10000000000) (iadd (7197587437/2500000000) (45741697969/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2921366647/2500000000) (6788733497/2500000000) hT hS18 (by norm_num)
  have f2 := imul_py (-552087297/5000000000) (-690696049/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (591627033/625000000) (5307346089/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (1761470459/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (9396538027/5000000000) := isub (1761470459/10000000000) (9396538027/5000000000) (isub (12376162637/10000000000) (14129554291/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (85/128) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (21/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (43091749/1000000000) (229284031/5000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (3677768307/5000000000) (4127935847/5000000000) hT hi18 (by norm_num)
  have hY := iadd (973306763/1250000000) (2178609939/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9555278677/5000000000) (-9184249639/5000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-39620813/2000000000) (-43139471/2500000000) hM hi18 (by norm_num)
  have hYI := isub (-1893799947/1000000000) (-18170395213/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2257080079/10000000000) (-1089477539/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962257080079/10000000000) (-1958489286899/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (45894241333/10000000000) (77/16) hT h2s (by norm_num)
  have g1 := imul_nx (257202983217/10000000000) (267855903373/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (2413535451/10000000000) (567591179/2000000000) hwi hi18 (by norm_num)
  have hZ := iadd (64904129667/2500000000) (67673464817/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6569254091/10000000000) (-241086553/400000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-23143060977/2000000000) (-102995129419/10000000000) hw hi18 (by norm_num)
  have hZI := isub (753327151/78125000) (5484407053/500000000) g3 g4 (by norm_num)
  have hPR2 : (1064341599/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (19462780893/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5646542077/5000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (28769891257/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1064341599/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5646542077/5000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (85/128) (43/64) (14) (1230583/8388608) (1064341599/10000000000) (5646542077/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (87/128)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-41/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5237011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp61 rp62 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (4959121503309465663/512000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1788795/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3489/1024) (2427/524288) (by norm_num) hx2
  have hc2r : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409251741/2500000000) := cos_encl2 _ (3489/1024) (isub (-1207676907/1250000000) (-2409251741/2500000000) (imul_py (-2412315701/2500000000) (-1206144927/1250000000) pt130.1 hd2.1 (by norm_num)) (imul_nx (-3038113/2500000000) (3038113/2500000000) pt130.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645128523/2500000000) := sin_encl2 _ (3489/1024) (iadd (-533975541/2000000000) (-645128523/2500000000) (imul_py (-2625209963/10000000000) (-1312590917/5000000000) pt130.2 hd2.1 (by norm_num)) (imul_nx (-22333871/5000000000) (22333871/5000000000) pt130.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2409251741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-645128523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1516094773/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6016386923/10000000000) := imul_px (-1516094773/2500000000) (-6016386923/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-335171403/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-805507939/5000000000) := imul_px (-335171403/2000000000) (-805507939/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (983905227/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3983613077/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-335171403/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-805507939/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7951085/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp64 rp65 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (7860021619269325001/512000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183483/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5719/2048) (475/65536) (by norm_num) hx3
  have hc3r : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728387/10000000000) := cos_encl2 _ (5719/2048) (isub (-2355390061/2500000000) (-9371728387/10000000000) (imul_py (-375870709/400000000) (-4698260453/5000000000) pt133.1 hd3.1 (by norm_num)) (imul_px (-24792519/10000000000) (24792519/10000000000) pt133.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488743897/10000000000) := sin_encl2 _ (5719/2048) (iadd (838109979/2500000000) (3488743897/10000000000) (imul_nn (1710273491/5000000000) (3420636831/10000000000) pt133.2 hd3.1 (by norm_num)) (imul_nx (-34053533/5000000000) (34053533/5000000000) pt133.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488743897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4503571923/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4441464483/10000000000) := imul_px (-4503571923/10000000000) (-4441464483/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (794396839/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1667644069/10000000000) := imul_nn (794396839/5000000000) (1667644069/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-113590203/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-228925703/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-87063337/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (56628191/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (817367/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp67 rp68 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (9918243006625585011/512000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (566745/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (17/32) (9689/1048576) (by norm_num) hx4
  have hc4r : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8668556461/10000000000) := cos_encl2 _ (17/32) (isub (4287282537/5000000000) (8668556461/10000000000) (imul_nn (1724275347/2000000000) (10777181/12500000) pt136.1 hd4.1 (by norm_num)) (imul_px (-46811661/10000000000) (46811661/10000000000) pt136.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145780769/10000000000) := sin_encl2 _ (17/32) (iadd (2493116027/5000000000) (5145780769/10000000000) (imul_nn (2532949137/5000000000) (5066114549/10000000000) pt136.2 hd4.1 (by norm_num)) (imul_px (-3983311/500000000) (3983311/500000000) pt136.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8668556461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145780769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3341944947/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3415370891/10000000000) := imul_nn (3341944947/10000000000) (3415370891/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1943388717/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (506853417/2500000000) := imul_nn (1943388717/10000000000) (506853417/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (693498483/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (591503897/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (92816269/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2084041859/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5618735/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp70 rp71 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (23029447089006186603/1024000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3839489/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7477/2048) (11265/1048576) (by norm_num) hx5
  have hc5r : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8678044727/10000000000) := cos_encl2 _ (7477/2048) (isub (-8783305843/10000000000) (-8678044727/10000000000) (imul_py (-4365463603/5000000000) (-2182605841/2500000000) pt139.1 hd5.1 (by norm_num)) (imul_nx (-52378637/10000000000) (52378637/10000000000) pt139.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956292619/2000000000) := sin_encl2 _ (7477/2048) (iadd (-248466981/500000000) (-956292619/2000000000) (imul_py (-1218885509/2500000000) (-4875260679/10000000000) pt139.2 hd5.1 (by norm_num)) (imul_nx (-5862349/625000000) (5862349/625000000) pt139.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8678044727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-956292619/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1489387519/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1453150321/5000000000) := imul_px (-1489387519/5000000000) (-1453150321/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-337060899/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-800662459/5000000000) := imul_px (-337060899/2000000000) (-800662459/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-102390553/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (51218843/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (34204177/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (482716941/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4963865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp73 rp74 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (25638286245170874389/1024000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3256659/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12697/2048) (6227/524288) (by norm_num) hx6
  have hc6r : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975080371/10000000000) := cos_encl2 _ (12697/2048) (isub (1990914199/2000000000) (9975080371/10000000000) (imul_nn (9964474249/10000000000) (9965177117/10000000000) pt142.1 hd6.1 (by norm_num)) (imul_nx (-4951627/5000000000) (4951627/5000000000) pt142.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178849433/2500000000) := sin_encl2 _ (12697/2048) (iadd (-238042639/2500000000) (-178849433/2500000000) (imul_py (-16676271/200000000) (-416877369/5000000000) pt142.2 hd6.1 (by norm_num)) (imul_px (-59178503/5000000000) (59178503/5000000000) pt142.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9975080371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178849433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2945253047/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1496463969/5000000000) := imul_nn (2945253047/10000000000) (1496463969/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-142844857/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-13229019/625000000) := imul_px (-142844857/5000000000) (-13229019/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2740471941/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3044146781/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-114668829/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (271052637/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2235049/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp76 rp77 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (27844028322819109111/1024000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1079103/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2121/1024) (6849/524288) (by norm_num) hx7
  have hc7r : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2341779001/5000000000) := cos_encl2 _ (2121/1024) (isub (-1228297621/2500000000) (-2341779001/5000000000) (imul_py (-4798578967/10000000000) (-4798169519/10000000000) pt145.1 hd7.1 (by norm_num)) (imul_px (-114611517/10000000000) (114611517/10000000000) pt145.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4418074079/5000000000) := sin_encl2 _ (2121/1024) (iadd (8710027737/10000000000) (4418074079/5000000000) (imul_nn (4386356821/5000000000) (8773462253/10000000000) pt145.2 hd7.1 (by norm_num)) (imul_nx (-12537181/2000000000) (12537181/2000000000) pt145.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2341779001/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4418074079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-664559101/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1247880653/10000000000) := imul_px (-664559101/5000000000) (-1247880653/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (18565501/80000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1195179119/5000000000) := imul_nn (18565501/80000000) (1195179119/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1411353739/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (112266633/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (551504699/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (21291287/80000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1020565/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (29754729019883394409/1024000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2072167/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4033/1024) (7271/524288) (by norm_num) hx8
  have hc8r : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722382701/2500000000) := cos_encl2 _ (4033/1024) (isub (-3544285231/5000000000) (-1722382701/2500000000) (imul_py (-3494693351/5000000000) (-1747178641/2500000000) pt148.1 hd8.1 (by norm_num)) (imul_nx (-1239797/125000000) (1239797/125000000) pt148.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-881774651/1250000000) := sin_encl2 _ (4033/1024) (iadd (-1812186809/2500000000) (-881774651/1250000000) (imul_py (-7151816101/10000000000) (-7151128343/10000000000) pt148.2 hd8.1 (by norm_num)) (imul_nx (-19386227/2000000000) (19386227/2000000000) pt148.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722382701/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-881774651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1753054381/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-419093013/2500000000) := imul_px (-1753054381/10000000000) (-419093013/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-112041703/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-858219477/5000000000) := imul_px (-112041703/625000000) (-858219477/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-170850321/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (29973519/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (103337887/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (944971921/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3768191/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp82 rp83 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (7860021619272644689/256000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (183483/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (5719/1024) (475/32768) (by norm_num) hx9
  have hc9r : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7753036551/10000000000) := cos_encl2 _ (5719/1024) (isub (7565856137/10000000000) (7753036551/10000000000) (imul_nn (7659043953/10000000000) (1531969747/2000000000) pt151.1 hd9.1 (by norm_num)) (imul_nx (-11648477/1250000000) (11648477/1250000000) pt151.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316874519/10000000000) := sin_encl2 _ (5719/1024) (iadd (-6539621971/10000000000) (-6316874519/10000000000) (imul_py (-1285717191/2000000000) (-1285582107/2000000000) pt151.2 hd9.1 (by norm_num)) (imul_px (-6939751/625000000) (6939751/625000000) pt151.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7753036551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316874519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (424826011/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1771496829/10000000000) := imul_nn (424826011/2500000000) (1771496829/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1494242869/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1418780667/10000000000) := imul_px (-1494242869/10000000000) (-1418780667/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (678801701/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (378278181/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1080891321/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-236904373/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1753889/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp85 rp86 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (3294769009563841099/102400000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (199111/262144) (207161/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1587/2048) (4025/262144) (by norm_num) hx10
  have hc10r : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1813079603/2500000000) := cos_encl2 _ (1587/2048) (isub (1759156657/2500000000) (1813079603/2500000000) (imul_nn (7144051417/10000000000) (7144893623/10000000000) pt154.1 hd10.1 (by norm_num)) (imul_px (-107424789/10000000000) (107424789/10000000000) pt154.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7106166859/10000000000) := sin_encl2 _ (1587/2048) (iadd (6885934519/10000000000) (7106166859/10000000000) (imul_nn (3497819167/5000000000) (1749115761/2500000000) pt154.2 hd10.1 (by norm_num)) (imul_px (-21940763/2000000000) (21940763/2000000000) pt154.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1813079603/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7106166859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1471216921/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (771919753/5000000000) := imul_nn (1471216921/10000000000) (771919753/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (359927559/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1512727449/10000000000) := imul_nn (359927559/2500000000) (1512727449/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2828820323/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3435230411/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (71763783/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1038918703/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (51371/262144) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp88 rp89 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (17155741729229241553/512000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (274121/131072) (278327/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1079/512) (2103/131072) (by norm_num) hx11
  have hc11r : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973836043/10000000000) := cos_encl2 _ (1079/512) (isub (-5250281383/10000000000) (-4973836043/10000000000) (imul_py (-2556193867/5000000000) (-1277932423/2500000000) pt157.1 hd11.1 (by norm_num)) (imul_px (-137893649/10000000000) (137893649/10000000000) pt157.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676413521/10000000000) := sin_encl2 _ (1079/512) (iadd (851125469/1000000000) (8676413521/10000000000) (imul_nn (268540031/312500000) (8594387219/10000000000) pt157.2 hd11.1 (by norm_num)) (imul_nx (-41013151/5000000000) (41013151/5000000000) pt157.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4973836043/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676413521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1048328153/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-974696851/10000000000) := imul_px (-1048328153/10000000000) (-974696851/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (333581287/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (866213437/5000000000) := imul_nn (333581287/2000000000) (866213437/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (178049217/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (61513339/250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (40534507/200000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2771345577/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3098943/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp91 rp92 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (35556529251803084467/1024000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3502473/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6807/2048) (17289/1048576) (by norm_num) hx12
  have hc12r : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392135403/400000000) := cos_encl2 _ (6807/2048) (isub (-9864452381/10000000000) (-392135403/400000000) (imul_py (-1229323391/1250000000) (-1229156291/1250000000) pt160.1 hd12.1 (by norm_num)) (imul_nx (-29865253/10000000000) (29865253/10000000000) pt160.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824462381/5000000000) := sin_encl2 _ (6807/2048) (iadd (-9867389/50000000) (-824462381/5000000000) (imul_py (-1811324387/10000000000) (-72443127/400000000) pt160.2 hd12.1 (by norm_num)) (imul_nx (-162153413/10000000000) (162153413/10000000000) pt160.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-392135403/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824462381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-464449387/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1810796949/10000000000) := imul_px (-464449387/2500000000) (-1810796949/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-185835061/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-60915039/2000000000) := imul_px (-185835061/5000000000) (-60915039/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-38652689/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (649736611/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (413763807/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1233385191/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (733713/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (748565/4194304) := rpow_mid 13 (by norm_num) rp94 rp95 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (36701860355903711091/1024000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2338331/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9099/2048) (8987/524288) (by norm_num) hx13
  have hc13r : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2497051117/10000000000) := cos_encl2 _ (9099/2048) (isub (-35348661/125000000) (-2497051117/10000000000) (imul_py (-2662667589/10000000000) (-332784551/1250000000) pt163.1 hd13.1 (by norm_num)) (imul_nx (-165225291/10000000000) (165225291/10000000000) pt163.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4795968001/5000000000) := sin_encl2 _ (9099/2048) (iadd (-9684635489/10000000000) (-4795968001/5000000000) (imul_py (-75304639/78125000) (-9637577699/10000000000) pt163.2 hd13.1 (by norm_num)) (imul_nx (-45641697/10000000000) (45641697/10000000000) pt163.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2497051117/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4795968001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-504699143/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-54601397/1250000000) := imul_px (-504699143/10000000000) (-54601397/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-432108591/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1677925143/10000000000) := imul_px (-432108591/2500000000) (-1677925143/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-582004521/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (42585087/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1146549/156250000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (788845239/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (697671/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2848823/16777216) := rpow_mid 14 (by norm_num) rp97 rp98 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (472028391618141311/12800000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726211/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2805/512) (18429/1048576) (by norm_num) hx14
  have hc14r : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7060140649/10000000000) := cos_encl2 _ (2805/512) (isub (6805774517/10000000000) (7060140649/10000000000) (imul_nn (6932422161/10000000000) (1386698601/2000000000) pt166.1 hd14.1 (by norm_num)) (imul_nx (-31661911/2500000000) (31661911/2500000000) pt166.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083045663/10000000000) := sin_encl2 _ (2805/512) (iadd (-7327874537/10000000000) (-7083045663/10000000000) (imul_py (-7206016567/10000000000) (-7204903633/10000000000) pt166.2 hd14.1 (by norm_num)) (imul_px (-12185797/1000000000) (12185797/1000000000) pt166.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7060140649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083045663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1132057073/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1198833649/10000000000) := imul_nn (1132057073/10000000000) (1198833649/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-155536961/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-589088863/5000000000) := imul_px (-155536961/1250000000) (-589088863/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (68756569/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (352939771/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-164709353/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-389332487/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2662839/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2719781/16777216) := rpow_mid 15 (by norm_num) rp100 rp101 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (38749490327558086739/1024000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (149089/1048576) (186783/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (41/256) (18847/1048576) (by norm_num) hx15
  have hc15r : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (12375859/12500000) := cos_encl2 _ (41/256) (isub (9841765723/10000000000) (12375859/12500000) (imul_nn (1233803643/1250000000) (9872023779/10000000000) pt169.1 hd15.1 (by norm_num)) (imul_px (-28663421/10000000000) (28663421/10000000000) pt169.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1772163357/10000000000) := sin_encl2 _ (41/256) (iadd (56681129/400000000) (1772163357/10000000000) (imul_nn (99654187/625000000) (159472459/1000000000) pt169.2 hd15.1 (by norm_num)) (imul_px (-177438767/10000000000) (177438767/10000000000) pt169.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (12375859/12500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1772163357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (781030583/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1605016049/10000000000) := imul_nn (781030583/5000000000) (1605016049/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (2811341/125000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (287288203/10000000000) := imul_nn (2811341/125000000) (287288203/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1056056859/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3016775133/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-136595943/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-25511071/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (637139/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2604367/16777216) := rpow_mid 16 (by norm_num) rp242 rp243 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (19836486013257795089/512000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1133489/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (17/16) (19377/1048576) (by norm_num) hx16
  have hc16r : (4704634741/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (628540953/1250000000) := cos_encl2 _ (17/16) (isub (4704634741/10000000000) (628540953/1250000000) (imul_nn (4866065687/10000000000) (2433448339/5000000000) pt172.1 hd16.1 (by norm_num)) (imul_px (-80715473/5000000000) (80715473/5000000000) pt172.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644320707/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4412843213/5000000000) := sin_encl2 _ (17/16) (iadd (8644320707/10000000000) (4412843213/5000000000) (imul_nn (8734257781/10000000000) (1091968669/1250000000) pt172.2 hd16.1 (by norm_num)) (imul_px (-44968537/5000000000) (44968537/5000000000) pt172.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4704634741/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (628540953/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644320707/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4412843213/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (357330593/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (390279607/5000000000) := imul_nn (357330593/5000000000) (390279607/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (328280559/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (68501611/500000000) := imul_nn (328280559/2500000000) (68501611/500000000) hp16 hs16 (by norm_num)
  have hS16 : (353346863/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3797334347/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (55088673/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (39624623/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1246000333/10000000000) (-113181417/1250000000) hM hS16 (by norm_num)
  have e2 := imul_nn (1539577777/5000000000) (17735114467/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (357330593/312500000) (390279607/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (13267734197/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (5863722111/2000000000) := iadd (13267734197/10000000000) (5863722111/2000000000) (iadd (1833155221/10000000000) (16829663131/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4937539319/1250000000) (10622523669/2000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-208029271/5000000000) (-35291181/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (328280559/156250000) (68501611/31250000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (8825190697/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (32518721111/10000000000) := isub (8825190697/5000000000) (32518721111/10000000000) (isub (19785448457/5000000000) (53528676887/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (87/128) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (23/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-256120993/10000000000) (-228914911/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (18349087963/10000000000) (4790597283/2500000000) hT hi16 (by norm_num)
  have hY := iadd (1809296697/1000000000) (18933474221/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4993206499/5000000000) (10917538421/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-449541823/10000000000) (-210304733/5000000000) hM hi16 (by norm_num)
  have hYI := isub (81304863/78125000) (2841770061/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-223022461/1000000000) (-2152099609/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-122408784777/625000000) (-977388119697/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6004295349/1250000000) (2513256073/500000000) hT h2s (by norm_num)
  have g1 := imul_py (-38218921933/2500000000) (-873126691/62500000) hw hr16 (by norm_num)
  have g2 := imul_nn (6307498987/10000000000) (1377296719/2000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-29313637749/2000000000) (-26562757393/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (858207367/2500000000) (392349037/1000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-268326366649/10000000000) (-51337202927/2000000000) hw hi16 (by norm_num)
  have hZI := isub (260118844103/10000000000) (272249857019/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1518810551/5000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (19580388597/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6660813459/5000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (5746635577/2000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1518810551/5000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6660813459/5000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (43/64) (87/128) (28645/2048) (2604367/16777216) (1518810551/5000000000) (6660813459/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (87/128) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-41/128) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10474027/16777216) := rpow_mid 2 (by norm_num) rp102 rp103 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (4959121503309465663/512000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1788795/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3489/1024) (2427/524288) (by norm_num) hx2
  have hc2r : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409251741/2500000000) := cos_encl2 _ (3489/1024) (isub (-1207676907/1250000000) (-2409251741/2500000000) (imul_py (-2412315701/2500000000) (-1206144927/1250000000) pt130.1 hd2.1 (by norm_num)) (imul_nx (-3038113/2500000000) (3038113/2500000000) pt130.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645128523/2500000000) := sin_encl2 _ (3489/1024) (iadd (-533975541/2000000000) (-645128523/2500000000) (imul_py (-2625209963/10000000000) (-1312590917/5000000000) pt130.2 hd2.1 (by norm_num)) (imul_nx (-22333871/5000000000) (22333871/5000000000) pt130.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2409251741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-645128523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6031627909/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2991947413/5000000000) := imul_px (-6031627909/10000000000) (-2991947413/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-166680641/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-801157713/5000000000) := imul_px (-166680641/1000000000) (-801157713/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3968372091/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2008052587/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-166680641/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-801157713/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3975545/8388608) := rpow_mid 3 (by norm_num) rp104 rp105 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (7860021619269325001/512000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183483/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5719/2048) (475/65536) (by norm_num) hx3
  have hc3r : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728387/10000000000) := cos_encl2 _ (5719/2048) (isub (-2355390061/2500000000) (-9371728387/10000000000) (imul_py (-375870709/400000000) (-4698260453/5000000000) pt133.1 hd3.1 (by norm_num)) (imul_px (-24792519/10000000000) (24792519/10000000000) pt133.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488743897/10000000000) := sin_encl2 _ (5719/2048) (iadd (838109979/2500000000) (3488743897/10000000000) (imul_nn (1710273491/5000000000) (3420636831/10000000000) pt133.2 hd3.1 (by norm_num)) (imul_nx (-34053533/5000000000) (34053533/5000000000) pt133.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488743897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-893016737/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2201753577/5000000000) := imul_px (-893016737/2000000000) (-2201753577/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (787607821/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1653392119/10000000000) := imul_nn (787607821/5000000000) (1653392119/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-248355797/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-19370099/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-5724423/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (51076693/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6538941/16777216) := rpow_mid 4 (by norm_num) rp106 rp107 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (9918243006625585011/512000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (566745/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (17/32) (9689/1048576) (by norm_num) hx4
  have hc4r : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8668556461/10000000000) := cos_encl2 _ (17/32) (isub (4287282537/5000000000) (8668556461/10000000000) (imul_nn (1724275347/2000000000) (10777181/12500000) pt136.1 hd4.1 (by norm_num)) (imul_px (-46811661/10000000000) (46811661/10000000000) pt136.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145780769/10000000000) := sin_encl2 _ (17/32) (iadd (2493116027/5000000000) (5145780769/10000000000) (imul_nn (2532949137/5000000000) (5066114549/10000000000) pt136.2 hd4.1 (by norm_num)) (imul_px (-3983311/500000000) (3983311/500000000) pt136.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8668556461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145780769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (330594573/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (675716153/2000000000) := imul_nn (330594573/1000000000) (675716153/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (961227329/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (501393629/2500000000) := imul_nn (961227329/5000000000) (501393629/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (351154267/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (598235757/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (183086389/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2056651209/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1404685/4194304) := rpow_mid 5 (by norm_num) rp108 rp109 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (23029447089006186603/1024000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3839489/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7477/2048) (11265/1048576) (by norm_num) hx5
  have hc5r : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8678044727/10000000000) := cos_encl2 _ (7477/2048) (isub (-8783305843/10000000000) (-8678044727/10000000000) (imul_py (-4365463603/5000000000) (-2182605841/2500000000) pt139.1 hd5.1 (by norm_num)) (imul_nx (-52378637/10000000000) (52378637/10000000000) pt139.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956292619/2000000000) := sin_encl2 _ (7477/2048) (iadd (-248466981/500000000) (-956292619/2000000000) (imul_py (-1218885509/2500000000) (-4875260679/10000000000) pt139.2 hd5.1 (by norm_num)) (imul_nx (-5862349/625000000) (5862349/625000000) pt139.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8678044727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-956292619/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2941555493/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-89687077/312500000) := imul_px (-2941555493/10000000000) (-89687077/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-416061689/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-158131639/1000000000) := imul_px (-416061689/2500000000) (-158131639/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-132321357/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (121192321/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (83308567/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (475334819/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2481935/8388608) := rpow_mid 6 (by norm_num) rp110 rp111 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (25638286245170874389/1024000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3256659/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12697/2048) (6227/524288) (by norm_num) hx6
  have hc6r : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975080371/10000000000) := cos_encl2 _ (12697/2048) (isub (1990914199/2000000000) (9975080371/10000000000) (imul_nn (9964474249/10000000000) (9965177117/10000000000) pt142.1 hd6.1 (by norm_num)) (imul_nx (-4951627/5000000000) (4951627/5000000000) pt142.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178849433/2500000000) := sin_encl2 _ (12697/2048) (iadd (-238042639/2500000000) (-178849433/2500000000) (imul_py (-16676271/200000000) (-416877369/5000000000) pt142.2 hd6.1 (by norm_num)) (imul_px (-59178503/5000000000) (59178503/5000000000) pt142.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9975080371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178849433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2904312679/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1475662059/5000000000) := imul_nn (2904312679/10000000000) (1475662059/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-11268737/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-208722073/10000000000) := imul_px (-11268737/400000000) (-208722073/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1385995661/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3072516439/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-115101291/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (133306373/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4470103/16777216) := rpow_mid 7 (by norm_num) rp112 rp113 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (27844028322819109111/1024000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1079103/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2121/1024) (6849/524288) (by norm_num) hx7
  have hc7r : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2341779001/5000000000) := cos_encl2 _ (2121/1024) (isub (-1228297621/2500000000) (-2341779001/5000000000) (imul_py (-4798578967/10000000000) (-4798169519/10000000000) pt145.1 hd7.1 (by norm_num)) (imul_px (-114611517/10000000000) (114611517/10000000000) pt145.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4418074079/5000000000) := sin_encl2 _ (2121/1024) (iadd (8710027737/10000000000) (4418074079/5000000000) (imul_nn (4386356821/5000000000) (8773462253/10000000000) pt145.2 hd7.1 (by norm_num)) (imul_nx (-12537181/2000000000) (12537181/2000000000) pt145.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2341779001/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4418074079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-327266269/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-614526711/5000000000) := imul_px (-327266269/2500000000) (-614526711/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (571418641/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2354293609/10000000000) := imul_nn (571418641/2500000000) (2354293609/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (731463123/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1843463017/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2170573273/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (524181271/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4082265/16777216) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (29754729019883394409/1024000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2072167/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4033/1024) (7271/524288) (by norm_num) hx8
  have hc8r : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722382701/2500000000) := cos_encl2 _ (4033/1024) (isub (-3544285231/5000000000) (-1722382701/2500000000) (imul_py (-3494693351/5000000000) (-1747178641/2500000000) pt148.1 hd8.1 (by norm_num)) (imul_nx (-1239797/125000000) (1239797/125000000) pt148.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-881774651/1250000000) := sin_encl2 _ (4033/1024) (iadd (-1812186809/2500000000) (-881774651/1250000000) (imul_py (-7151816101/10000000000) (-7151128343/10000000000) pt148.2 hd8.1 (by norm_num)) (imul_nx (-19386227/2000000000) (19386227/2000000000) pt148.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722382701/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-881774651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-68992193/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-206169799/1250000000) := imul_px (-68992193/400000000) (-206169799/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1763779351/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-844389821/5000000000) := imul_px (-1763779351/10000000000) (-844389821/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-261878579/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1552837/80000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (203396961/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (932126713/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (942049/4194304) := rpow_mid 9 (by norm_num) rp116 rp117 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (7860021619272644689/256000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (183483/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (5719/1024) (475/32768) (by norm_num) hx9
  have hc9r : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7753036551/10000000000) := cos_encl2 _ (5719/1024) (isub (7565856137/10000000000) (7753036551/10000000000) (imul_nn (7659043953/10000000000) (1531969747/2000000000) pt151.1 hd9.1 (by norm_num)) (imul_nx (-11648477/1250000000) (11648477/1250000000) pt151.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316874519/10000000000) := sin_encl2 _ (5719/1024) (iadd (-6539621971/10000000000) (-6316874519/10000000000) (imul_py (-1285717191/2000000000) (-1285582107/2000000000) pt151.2 hd9.1 (by norm_num)) (imul_px (-6939751/625000000) (6939751/625000000) pt151.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7753036551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316874519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (835191533/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (27208553/156250000) := imul_nn (835191533/5000000000) (27208553/156250000) hp9 hc9 (by norm_num)
  have hi9 : (-146881207/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1394634003/10000000000) := imul_px (-146881207/1000000000) (-1394634003/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1408504487/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1935452017/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-265504537/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-46250729/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3507783/16777216) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (3294769009563841099/102400000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (199111/262144) (207161/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1587/2048) (4025/262144) (by norm_num) hx10
  have hc10r : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1813079603/2500000000) := cos_encl2 _ (1587/2048) (isub (1759156657/2500000000) (1813079603/2500000000) (imul_nn (7144051417/10000000000) (7144893623/10000000000) pt154.1 hd10.1 (by norm_num)) (imul_px (-107424789/10000000000) (107424789/10000000000) pt154.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7106166859/10000000000) := sin_encl2 _ (1587/2048) (iadd (6885934519/10000000000) (7106166859/10000000000) (imul_nn (3497819167/5000000000) (1749115761/2500000000) pt154.2 hd10.1 (by norm_num)) (imul_px (-21940763/2000000000) (21940763/2000000000) pt154.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1813079603/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7106166859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (722493963/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (379078973/2500000000) := imul_nn (722493963/5000000000) (379078973/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (282808589/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (742879251/5000000000) := imul_nn (282808589/2000000000) (742879251/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2853492413/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3451767909/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (352024797/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (255812803/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3287749/16777216) := rpow_mid 11 (by norm_num) rp120 rp121 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (17155741729229241553/512000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (274121/131072) (278327/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1079/512) (2103/131072) (by norm_num) hx11
  have hc11r : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973836043/10000000000) := cos_encl2 _ (1079/512) (isub (-5250281383/10000000000) (-4973836043/10000000000) (imul_py (-2556193867/5000000000) (-1277932423/2500000000) pt157.1 hd11.1 (by norm_num)) (imul_px (-137893649/10000000000) (137893649/10000000000) pt157.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676413521/10000000000) := sin_encl2 _ (1079/512) (iadd (851125469/1000000000) (8676413521/10000000000) (imul_nn (268540031/312500000) (8594387219/10000000000) pt157.2 hd11.1 (by norm_num)) (imul_nx (-41013151/5000000000) (41013151/5000000000) pt157.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4973836043/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676413521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-128608997/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-956607227/10000000000) := imul_px (-128608997/1250000000) (-956607227/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (13095611/80000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1700274341/10000000000) := imul_nn (13095611/80000000) (1700274341/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1824620437/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1247580341/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (497244043/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2723525553/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (774737/4194304) := rpow_mid 12 (by norm_num) rp122 rp123 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (35556529251803084467/1024000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3502473/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6807/2048) (17289/1048576) (by norm_num) hx12
  have hc12r : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392135403/400000000) := cos_encl2 _ (6807/2048) (isub (-9864452381/10000000000) (-392135403/400000000) (imul_py (-1229323391/1250000000) (-1229156291/1250000000) pt160.1 hd12.1 (by norm_num)) (imul_nx (-29865253/10000000000) (29865253/10000000000) pt160.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824462381/5000000000) := sin_encl2 _ (6807/2048) (iadd (-9867389/50000000) (-824462381/5000000000) (imul_py (-1811324387/10000000000) (-72443127/400000000) pt160.2 hd12.1 (by norm_num)) (imul_nx (-162153413/10000000000) (162153413/10000000000) pt160.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-392135403/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824462381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1822079717/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-355196429/2000000000) := imul_px (-1822079717/10000000000) (-355196429/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-364524429/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-149359681/5000000000) := imul_px (-364524429/10000000000) (-149359681/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (31759/125000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (719178537/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1624451743/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2424806191/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2934857/16777216) := rpow_mid 13 (by norm_num) rp124 rp125 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (36701860355903711091/1024000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2338331/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9099/2048) (8987/524288) (by norm_num) hx13
  have hc13r : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2497051117/10000000000) := cos_encl2 _ (9099/2048) (isub (-35348661/125000000) (-2497051117/10000000000) (imul_py (-2662667589/10000000000) (-332784551/1250000000) pt163.1 hd13.1 (by norm_num)) (imul_nx (-165225291/10000000000) (165225291/10000000000) pt163.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4795968001/5000000000) := sin_encl2 _ (9099/2048) (iadd (-9684635489/10000000000) (-4795968001/5000000000) (imul_py (-75304639/78125000) (-9637577699/10000000000) pt163.2 hd13.1 (by norm_num)) (imul_nx (-45641697/10000000000) (45641697/10000000000) pt163.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2497051117/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4795968001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-247343219/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-21407253/500000000) := imul_px (-247343219/5000000000) (-21407253/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-847072013/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-328927189/2000000000) := imul_px (-847072013/5000000000) (-328927189/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-246072859/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (291033477/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-69692283/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (390085123/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2790689/16777216) := rpow_mid 14 (by norm_num) rp126 rp127 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (472028391618141311/12800000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726211/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2805/512) (18429/1048576) (by norm_num) hx14
  have hc14r : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7060140649/10000000000) := cos_encl2 _ (2805/512) (isub (6805774517/10000000000) (7060140649/10000000000) (imul_nn (6932422161/10000000000) (1386698601/2000000000) pt166.1 hd14.1 (by norm_num)) (imul_nx (-31661911/2500000000) (31661911/2500000000) pt166.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083045663/10000000000) := sin_encl2 _ (2805/512) (iadd (-7327874537/10000000000) (-7083045663/10000000000) (imul_py (-7206016567/10000000000) (-7204903633/10000000000) pt166.2 hd14.1 (by norm_num)) (imul_px (-12185797/1000000000) (12185797/1000000000) pt166.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7060140649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083045663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1108955383/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1174369863/10000000000) := imul_nn (1108955383/10000000000) (1174369863/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-121890419/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1154134859/10000000000) := imul_px (-121890419/1000000000) (-1154134859/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (123361933/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (73270167/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1288596473/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-373964613/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (665711/4194304) := rpow_mid 15 (by norm_num) rp128 rp129 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (38749490327558086739/1024000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (149089/1048576) (186783/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (41/256) (18847/1048576) (by norm_num) hx15
  have hc15r : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (12375859/12500000) := cos_encl2 _ (41/256) (isub (9841765723/10000000000) (12375859/12500000) (imul_nn (1233803643/1250000000) (9872023779/10000000000) pt169.1 hd15.1 (by norm_num)) (imul_px (-28663421/10000000000) (28663421/10000000000) pt169.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1772163357/10000000000) := sin_encl2 _ (41/256) (iadd (56681129/400000000) (1772163357/10000000000) (imul_nn (99654187/625000000) (159472459/1000000000) pt169.2 hd15.1 (by norm_num)) (imul_px (-177438767/10000000000) (177438767/10000000000) pt169.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (12375859/12500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1772163357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (382340079/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1571415991/10000000000) := imul_nn (382340079/2500000000) (1571415991/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (8807959/400000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (56254799/2000000000) := imul_nn (8807959/400000000) (56254799/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (2146169981/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3036819331/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-534198749/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-46345309/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-121591399/1250000000) (-670678119/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-7471739827/5000000000) (-1295224661/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (1147020237/500000000) (4714247973/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (3512096947/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (4321067417/2000000000) := iadd (3512096947/5000000000) (4321067417/2000000000) (iadd (-7958105423/5000000000) (-98295139/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (29989791267/10000000000) (21237717221/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (14482909/5000000000) (171110537/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (26423877/80000000) (168764397/400000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (6357115067/2500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (39143483999/10000000000) := isub (6357115067/2500000000) (39143483999/10000000000) (isub (29647570193/10000000000) (2652904289/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (87/128) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (23/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-100668837/2000000000) (-238962549/5000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (1538489811/5000000000) (245882983/625000000) hT hi15 (by norm_num)
  have hY := iadd (2573635437/10000000000) (345620263/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (21370719493/10000000000) (5494776741/2500000000) hT hr15 (by norm_num)
  have v2 := imul_py (-90095577/10000000000) (-68812179/10000000000) hM hi15 (by norm_num)
  have hYI := isub (2679941459/1250000000) (22069202541/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1101074219/5000000000) (-2124023437/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-97925624013/500000000) (-977374081611/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (50217742919/10000000000) (13112640381/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-153881891503/5000000000) (-14947571343/500000000) hw hr15 (by norm_num)
  have g2 := imul_nn (1105789551/10000000000) (737648949/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-61331598691/2000000000) (-148738064481/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7680102317/10000000000) (1030270639/1250000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-55087862959/10000000000) (-2690209637/625000000) hw hi15 (by norm_num)
  have hZI := isub (50723456509/10000000000) (63330028071/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3592437059/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (18665874207/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14675655977/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (28775551653/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3592437059/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14675655977/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (87/128) (11/16) (28645/2048) (665711/4194304) (3592437059/10000000000) (14675655977/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (87/128)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-41/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5237011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp61 rp62 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (1985520098711295603/204800000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (448433/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6997/2048) (625/131072) (by norm_num) hx2
  have hc2r : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-600714951/625000000) := cos_encl2 _ (6997/2048) (isub (-385497489/400000000) (-600714951/625000000) (imul_py (-962449293/1000000000) (-9624383511/10000000000) pt216.1 hd2.1 (by norm_num)) (imul_nx (-2588859/2000000000) (2588859/2000000000) pt216.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2668691211/10000000000) := sin_encl2 _ (6997/2048) (iadd (-345063549/1250000000) (-2668691211/10000000000) (imul_py (-2714615233/10000000000) (-271458437/1000000000) pt216.2 hd2.1 (by norm_num)) (imul_nx (-45893159/10000000000) (45893159/10000000000) pt216.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-600714951/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2668691211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1512332077/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6000424969/10000000000) := imul_px (-1512332077/2500000000) (-6000424969/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1732745041/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-333212977/2000000000) := imul_px (-1732745041/10000000000) (-333212977/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (987667923/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3999575031/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1732745041/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-333212977/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7951085/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp64 rp65 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (3146974900887131381/204800000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2951261/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5749/2048) (7773/1048576) (by norm_num) hx3
  have hc3r : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271421/10000000000) := cos_encl2 _ (5749/2048) (isub (-9470198591/10000000000) (-9421271421/10000000000) (imul_py (-2361466193/2500000000) (-236140131/250000000) pt217.1 hd3.1 (by norm_num)) (imul_px (-24333819/10000000000) (24333819/10000000000) pt217.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3352648151/10000000000) := sin_encl2 _ (5749/2048) (iadd (3212515257/10000000000) (3352648151/10000000000) (imul_nn (3282536607/10000000000) (3282626801/10000000000) pt217.2 hd3.1 (by norm_num)) (imul_nx (-1400427/200000000) (1400427/200000000) pt217.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3352648151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2263410697/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4464943997/10000000000) := imul_px (-2263410697/5000000000) (-4464943997/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (38062009/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1602589347/10000000000) := imul_nn (38062009/250000000) (1602589347/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-288074851/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-232684483/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-210264681/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-31737769/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (817367/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp67 rp68 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (3971040197425255191/204800000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566297/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1125/2048) (9703/1048576) (by norm_num) hx4
  have hc4r : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (428856461/500000000) := cos_encl2 _ (1125/2048) (isub (8480138201/10000000000) (428856461/500000000) (imul_nn (1705690227/2000000000) (4264408143/5000000000) pt218.1 hd4.1 (by norm_num)) (imul_px (-24156467/5000000000) (24156467/5000000000) pt218.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299964683/10000000000) := sin_encl2 _ (1125/2048) (iadd (2570949157/5000000000) (5299964683/10000000000) (imul_nn (1305204933/2500000000) (1044208653/2000000000) pt218.2 hd4.1 (by norm_num)) (imul_px (-39460709/5000000000) (39460709/5000000000) pt218.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (428856461/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299964683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3305141983/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (422418623/1250000000) := imul_nn (3305141983/10000000000) (422418623/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (2004059791/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (522040353/2500000000) := imul_nn (2004059791/10000000000) (522040353/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2728992281/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1456990009/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (179379511/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1012342937/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5618735/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp70 rp71 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (9220469800329613743/409600000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479877/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (235/64) (1403/131072) (by norm_num) hx5
  have hc5r : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1071501279/1250000000) := cos_encl2 _ (235/64) (isub (-347231263/400000000) (-1071501279/1250000000) (imul_py (-8626643007/10000000000) (-5391343/6250000) pt219.1 hd5.1 (by norm_num)) (imul_nx (-6767321/1250000000) (6767321/1250000000) pt219.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4965139627/10000000000) := sin_encl2 _ (235/64) (iadd (-5150109253/10000000000) (-4965139627/10000000000) (imul_py (-1264442329/2500000000) (-1264369891/2500000000) pt219.2 hd5.1 (by norm_num)) (imul_nx (-92339937/10000000000) (92339937/10000000000) pt219.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1071501279/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4965139627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2944004903/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2870789403/10000000000) := imul_px (-2944004903/10000000000) (-2870789403/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-349322161/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-332567737/2000000000) := imul_px (-349322161/2000000000) (-332567737/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-107506311/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8638123/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9436861/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (361847189/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4963865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp73 rp74 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (10264989999202176209/409600000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628231/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12745/2048) (3129/262144) (by norm_num) hx6
  have hc6r : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (624321451/625000000) := cos_encl2 _ (12745/2048) (isub (1994821517/2000000000) (624321451/625000000) (imul_nn (499063493/500000000) (9981980941/10000000000) pt220.1 hd6.1 (by norm_num)) (imul_nx (-286491/400000000) (286491/400000000) pt220.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60107193/1250000000) := sin_encl2 _ (12745/2048) (iadd (-719193889/10000000000) (-60107193/1250000000) (imul_py (-60004709/1000000000) (-600004343/10000000000) pt220.2 hd6.1 (by norm_num)) (imul_px (-119146799/10000000000) (119146799/10000000000) pt220.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (624321451/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-60107193/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1475516663/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2997147361/10000000000) := imul_nn (1475516663/5000000000) (2997147361/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-215787283/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-142271037/10000000000) := imul_px (-215787283/10000000000) (-142271037/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (85500647/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (380042247/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-84301489/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (27447019/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2235049/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp76 rp77 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (11148119243932537291/409600000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1092789/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4295/2048) (6731/524288) (by norm_num) hx7
  have hc7r : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-614071921/1250000000) := cos_encl2 _ (4295/2048) (isub (-641874943/1250000000) (-614071921/1250000000) (imul_py (-200959779/400000000) (-5023580437/10000000000) pt221.1 hd7.1 (by norm_num)) (imul_px (-111005069/10000000000) (111005069/10000000000) pt221.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (87108563/100000000) := sin_encl2 _ (4295/2048) (iadd (8581143999/10000000000) (87108563/100000000) (imul_nn (2161410967/2500000000) (8646356431/10000000000) pt221.2 hd7.1 (by norm_num)) (imul_nx (-64499869/10000000000) (64499869/10000000000) pt221.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-614071921/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (87108563/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-55564883/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-32722493/250000000) := imul_px (-55564883/400000000) (-32722493/250000000) hp7 hc7 (by norm_num)
  have hi7 : (1143174011/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (589116059/2500000000) := imul_nn (1143174011/5000000000) (589116059/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1346898629/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (108214891/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (529436261/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (644010097/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1020565/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (11913120592278423829/409600000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1043233/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4061/1024) (3617/262144) (by norm_num) hx8
  have hc8r : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3344657797/5000000000) := cos_encl2 _ (4061/1024) (isub (-3446259823/5000000000) (-3344657797/5000000000) (imul_py (-6791240847/10000000000) (-6790594393/10000000000) pt222.1 hd8.1 (by norm_num)) (imul_nx (-101278799/10000000000) (101278799/10000000000) pt222.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3622916117/5000000000) := sin_encl2 _ (4061/1024) (iadd (-743393877/1000000000) (-3622916117/5000000000) (imul_py (-3670117429/5000000000) (-3669768073/5000000000) pt222.2 hd8.1 (by norm_num)) (imul_nx (-11712989/1250000000) (11712989/1250000000) pt222.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3344657797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3622916117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1704569607/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-325531071/2000000000) := imul_px (-1704569607/10000000000) (-325531071/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-459616611/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-881533953/5000000000) := imul_px (-459616611/2500000000) (-881533953/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-178835489/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (103782901/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1396393/50000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (406486241/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3768191/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp82 rp83 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (3146974900888460509/102400000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2935557/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11497/2048) (7675/524288) (by norm_num) hx9
  have hc9r : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932681743/10000000000) := cos_encl2 _ (11497/2048) (isub (3875082277/5000000000) (7932681743/10000000000) (imul_nn (3920501513/5000000000) (7841843271/10000000000) pt223.1 hd9.1 (by norm_num)) (imul_nx (-11354809/1250000000) (11354809/1250000000) pt223.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044909341/5000000000) := sin_encl2 _ (11497/2048) (iadd (-6320075503/10000000000) (-3044909341/5000000000) (imul_py (-6205279537/10000000000) (-775576831/1250000000) pt223.2 hd9.1 (by norm_num)) (imul_px (-57397983/5000000000) (57397983/5000000000) pt223.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7932681743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044909341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (69628001/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (906272043/5000000000) := imul_nn (69628001/400000000) (906272043/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1444078541/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1367783543/10000000000) := imul_px (-1444078541/10000000000) (-1367783543/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1383029047/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1916326987/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1164799941/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-554811061/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1753889/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp85 rp86 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (1319150999775752719/40960000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (860301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1649/2048) (16013/1048576) (by norm_num) hx10
  have hc10r : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3519971579/5000000000) := cos_encl2 _ (1649/2048) (isub (6818939107/10000000000) (3519971579/5000000000) (imul_nn (3464518553/5000000000) (6929845159/10000000000) pt224.1 hd10.1 (by norm_num)) (imul_px (-110097999/10000000000) (110097999/10000000000) pt224.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (182883791/250000000) := sin_encl2 _ (1649/2048) (iadd (7102857053/10000000000) (182883791/250000000) (imul_nn (3604342007/5000000000) (7209524679/10000000000) pt224.2 hd10.1 (by norm_num)) (imul_px (-105826961/10000000000) (105826961/10000000000) pt224.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3519971579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (182883791/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (285140569/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1498630059/10000000000) := imul_nn (285140569/2000000000) (1498630059/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1485064369/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (389314431/2500000000) := imul_nn (1485064369/10000000000) (389314431/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (702182973/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1707478523/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (80066107/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1002446663/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (51371/262144) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp88 rp89 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (6868771008928249693/204800000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2225843/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1095/512) (16717/1048576) (by norm_num) hx11
  have hc11r : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5243335887/10000000000) := cos_encl2 _ (1095/512) (isub (-1378206423/2500000000) (-5243335887/10000000000) (imul_py (-5378422543/10000000000) (-1344434759/2500000000) pt225.1 hd11.1 (by norm_num)) (imul_px (-134403149/10000000000) (134403149/10000000000) pt225.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1703240173/2000000000) := sin_encl2 _ (1095/512) (iadd (8343637703/10000000000) (1703240173/2000000000) (imul_nn (21073459/25000000) (1053806871/1250000000) pt225.2 hd11.1 (by norm_num)) (imul_nx (-85745897/10000000000) (85745897/10000000000) pt225.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5243335887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1703240173/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1100750599/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1027509337/10000000000) := imul_px (-1100750599/10000000000) (-1027509337/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (408764851/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (425109269/2500000000) := imul_nn (408764851/2500000000) (425109269/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1707981293/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2387447709/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (244415479/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2702883739/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3098943/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp91 rp92 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (14236030196630083927/409600000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3536729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3437/1024) (17241/1048576) (by norm_num) hx12
  have hc12r : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2433425491/2500000000) := cos_encl2 _ (3437/1024) (isub (-4902566869/5000000000) (-2433425491/2500000000) (imul_py (-1954015637/2000000000) (-9768757517/10000000000) pt226.1 hd12.1 (by norm_num)) (imul_nx (-35055553/10000000000) (35055553/10000000000) pt226.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971104029/10000000000) := sin_encl2 _ (3437/1024) (iadd (-2292677319/10000000000) (-1971104029/10000000000) (imul_py (-2132034773/10000000000) (-85269863/400000000) pt226.2 hd12.1 (by norm_num)) (imul_nx (-80321273/5000000000) (80321273/5000000000) pt226.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2433425491/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971104029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-461656479/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-449481421/2500000000) := imul_px (-461656479/2500000000) (-449481421/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-53973223/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-182042689/5000000000) := imul_px (-53973223/1250000000) (-182042689/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-138644623/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (23580881/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (11902641/78125000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2338798361/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (733713/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (748565/4194304) := rpow_mid 13 (by norm_num) rp94 rp95 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (14694594868891771671/409600000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1177965/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (573/128) (4461/262144) (by norm_num) hx13
  have hc13r : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2170664883/10000000000) := cos_encl2 _ (573/128) (isub (-1250965103/5000000000) (-2170664883/10000000000) (imul_py (-23364667/100000000) (-2336128389/10000000000) pt227.1 hd13.1 (by norm_num)) (imul_nx (-82731753/5000000000) (82731753/5000000000) pt227.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9682047307/10000000000) := sin_encl2 _ (573/128) (iadd (-9762976197/10000000000) (-9682047307/10000000000) (imul_py (-9723215691/10000000000) (-9721807813/10000000000) pt227.2 hd13.1 (by norm_num)) (imul_nx (-19880253/5000000000) (19880253/5000000000) pt227.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2170664883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9682047307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-446523997/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-47464521/1250000000) := imul_px (-446523997/10000000000) (-47464521/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-435603993/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-846844193/5000000000) := imul_px (-435603993/2500000000) (-846844193/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-29258431/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (209805857/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-54719481/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (25804399/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (697671/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2848823/16777216) := rpow_mid 14 (by norm_num) rp97 rp98 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (188989493017005491/5120000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5799951/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2823/512) (18447/1048576) (by norm_num) hx14
  have hc14r : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228278083/312500000) := cos_encl2 _ (2823/512) (isub (7058975909/10000000000) (228278083/312500000) (imul_nn (1795345387/2500000000) (7182493017/10000000000) pt228.1 hd14.1 (by norm_num)) (imul_nx (-122405639/10000000000) (122405639/10000000000) pt228.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3415212113/5000000000) := sin_encl2 _ (2823/512) (iadd (-1771053987/2500000000) (-3415212113/5000000000) (imul_py (-6957858441/10000000000) (-6956781733/10000000000) pt228.2 hd14.1 (by norm_num)) (imul_px (-126357507/10000000000) (126357507/10000000000) pt228.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (228278083/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3415212113/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (587087009/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1240394313/10000000000) := imul_nn (587087009/5000000000) (1240394313/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1202921709/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-4544629/40000000) := imul_px (-1202921709/10000000000) (-4544629/40000000) hp14 hs14 (by norm_num)
  have hS14 : (294502699/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (145020017/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1421799633/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-19641891/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2662839/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2719781/16777216) := rpow_mid 15 (by norm_num) rp100 rp101 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (15514419602109181559/409600000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (224099/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (401/2048) (18787/1048576) (by norm_num) hx15
  have hc15r : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843779177/10000000000) := cos_encl2 _ (401/2048) (isub (9772490263/10000000000) (9843779177/10000000000) (imul_nn (1961469507/2000000000) (1961784381/2000000000) pt229.1 hd15.1 (by norm_num)) (imul_px (-4357159/1250000000) (4357159/1250000000) pt229.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2121264083/10000000000) := sin_encl2 _ (401/2048) (iadd (4423663/25000000) (2121264083/10000000000) (imul_nn (1945208509/10000000000) (972760387/5000000000) pt229.2 hd15.1 (by norm_num)) (imul_px (-175743309/10000000000) (175743309/10000000000) pt229.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843779177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2121264083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1551065933/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (7978953/50000000) := imul_nn (1551065933/10000000000) (7978953/50000000) hp15 hc15 (by norm_num)
  have hi15 : (280845221/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (343881473/10000000000) := imul_nn (280845221/10000000000) (343881473/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2140071331/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (304599077/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-285238603/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-73582901/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (637139/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2604367/16777216) := rpow_mid 16 (by norm_num) rp242 rp243 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (7942080394853162909/204800000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132595/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1125/1024) (19405/1048576) (by norm_num) hx16
  have hc16r : (2191275137/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4712953809/10000000000) := cos_encl2 _ (1125/1024) (isub (2191275137/5000000000) (4712953809/10000000000) (imul_nn (1136840659/2500000000) (4548141447/10000000000) pt230.1 hd16.1 (by norm_num)) (imul_px (-82406181/5000000000) (82406181/5000000000) pt230.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1102521327/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4495015949/5000000000) := sin_encl2 _ (1125/1024) (iadd (1102521327/1250000000) (4495015949/5000000000) (imul_nn (7123471/8000000) (2226465941/2500000000) pt230.2 hd16.1 (by norm_num)) (imul_px (-42084067/5000000000) (42084067/5000000000) pt230.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2191275137/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4712953809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1102521327/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4495015949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (83216837/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (731602989/10000000000) := imul_nn (83216837/1250000000) (731602989/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1339834853/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (697771979/5000000000) := imul_nn (1339834853/10000000000) (697771979/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2805806027/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3777593759/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (198880441/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (312094539/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2445675/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2500417/16777216) := rpow_mid 17 (by norm_num) rp244 rp245 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (4057869812023169051/102400000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1030757/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (997/512) (9829/524288) (by norm_num) hx17
  have hc17r : (-1925368759/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750701477/5000000000) := cos_encl2 _ (997/512) (isub (-1925368759/5000000000) (-1750701477/5000000000) (imul_py (-735278653/2000000000) (-3675747207/10000000000) pt231.1 hd17.1 (by norm_num)) (imul_px (-174344253/10000000000) (174344253/10000000000) pt231.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229127739/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368607099/10000000000) := sin_encl2 _ (997/512) (iadd (9229127739/10000000000) (9368607099/10000000000) (imul_nn (1162256287/1250000000) (4649842271/5000000000) pt231.2 hd17.1 (by norm_num)) (imul_nx (-68922557/10000000000) (68922557/10000000000) pt231.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1925368759/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1750701477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229127739/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9368607099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-143475079/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-510412077/10000000000) := imul_px (-143475079/2500000000) (-510412077/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1345363079/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (174533013/1250000000) := imul_nn (1345363079/10000000000) (174533013/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2231905711/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1633590841/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (4825761/31250000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (132232113/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-107204399/1000000000) (-357453649/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (107995253/50000000) (925624791/250000000) hT hI17 (by norm_num)
  have e3 := icmul (-2439076343/2500000000) (-8677005309/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (5385350619/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (27633079033/10000000000) := iadd (5385350619/5000000000) (27633079033/10000000000) (iadd (2052700661/1000000000) (18155042171/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6243451083/2000000000) (11435135887/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-433886621/5000000000) (-247320251/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (22871172343/10000000000) (2967061221/1250000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (7975406149/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (23737144447/10000000000) := isub (7975406149/10000000000) (23737144447/10000000000) (isub (31711895917/10000000000) (4660831679/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (87/128) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (23/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (20436421/1250000000) (94155521/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (3763469277/2000000000) (1221731091/625000000) hT hi17 (by norm_num)
  have hY := iadd (18980837753/10000000000) (9868004249/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1004325553/1250000000) (-1784760003/2500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-11453729/250000000) (-430936611/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-7603667813/10000000000) (-1670222713/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-223022461/1000000000) (-2152099609/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-196223022461/1000000000) (-195846243143/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12019920349/2500000000) (161/32) hT h2s (by norm_num)
  have g1 := imul_nx (19992457547/2000000000) (112612454597/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (323423141/500000000) (3512476887/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (21286150111/2000000000) (119637408371/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-577487193/2000000000) (-613511251/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-273979162641/10000000000) (-52696860937/2000000000) hw hi17 (by norm_num)
  have hZI := isub (3257460859/125000000) (271525117637/10000000000) g3 g4 (by norm_num)
  have hPR2 : (712208177/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (9364559021/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2518657441/2000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (28869983833/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (712208177/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2518657441/2000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (43/64) (87/128) (14) (2500417/16777216) (712208177/5000000000) (2518657441/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

end RB2_H_c102
end EM

#print axioms EM.RB2_H_c102.tile0
#print axioms EM.RB2_H_c102.tile1
#print axioms EM.RB2_H_c102.tile2
#print axioms EM.RB2_H_c102.tile3
#print axioms EM.RB2_H_c102.tile4
#print axioms EM.RB2_H_c102.tile5
#print axioms EM.RB2_H_c102.tile6
#print axioms EM.RB2_H_c102.tile7
#print axioms EM.RB2_H_c102.tile8
#print axioms EM.RB2_H_c102.tile9
