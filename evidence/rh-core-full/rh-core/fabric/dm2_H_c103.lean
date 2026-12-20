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
namespace RB2_H_c103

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

theorem pt0 : ((-962449293/1000000000) ≤ Real.cos (6997/2048) ∧ Real.cos (6997/2048) ≤ (-9624492929/10000000000)) ∧ ((-2714615233/10000000000) ≤ Real.sin (6997/2048) ∧ Real.sin (6997/2048) ≤ (-42415863/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 88 128 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (10474027/16777216) :=
  rpow_hi 2 (by norm_num) (87/128) 87 128 (10474027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2361466193/2500000000) ≤ Real.cos (5749/2048) ∧ Real.cos (5749/2048) ≤ (-9445864771/10000000000)) ∧ ((8206567/25000000) ≤ Real.sin (5749/2048) ∧ Real.sin (5749/2048) ≤ (3282626801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 88 128 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (3975545/8388608) :=
  rpow_hi 3 (by norm_num) (87/128) 87 128 (3975545/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1705763257/2000000000) ≤ Real.cos (1125/2048) ∧ Real.cos (1125/2048) ≤ (4264408143/5000000000)) ∧ ((81578801/156250000) ≤ Real.sin (1125/2048) ∧ Real.sin (1125/2048) ≤ (1044208653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 88 128 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (6538941/16777216) :=
  rpow_hi 4 (by norm_num) (87/128) 87 128 (6538941/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8626643007/10000000000) ≤ Real.cos (235/64) ∧ Real.cos (235/64) ≤ (-4313321503/5000000000)) ∧ ((-1264442329/2500000000) ≤ Real.sin (235/64) ∧ Real.sin (235/64) ≤ (-1011553863/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 88 128 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (1404685/4194304) :=
  rpow_hi 5 (by norm_num) (87/128) 87 128 (1404685/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((499099047/500000000) ≤ Real.cos (12745/2048) ∧ Real.cos (12745/2048) ≤ (9981980941/10000000000)) ∧ ((-60004709/1000000000) ≤ Real.sin (12745/2048) ∧ Real.sin (12745/2048) ≤ (-600047089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 88 128 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (2481935/8388608) :=
  rpow_hi 6 (by norm_num) (87/128) 87 128 (2481935/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-200959779/400000000) ≤ Real.cos (4295/2048) ∧ Real.cos (4295/2048) ≤ (-2511997237/5000000000)) ∧ ((864635643/1000000000) ≤ Real.sin (4295/2048) ∧ Real.sin (4295/2048) ≤ (8646356431/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 88 128 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (4470103/16777216) :=
  rpow_hi 7 (by norm_num) (87/128) 87 128 (4470103/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6791240847/10000000000) ≤ Real.cos (4061/1024) ∧ Real.cos (4061/1024) ≤ (-3395620423/5000000000)) ∧ ((-3670117429/5000000000) ≤ Real.sin (4061/1024) ∧ Real.sin (4061/1024) ≤ (-7340234857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 88 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (4082265/16777216) :=
  rpow_hi 8 (by norm_num) (87/128) 87 128 (4082265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((784184327/1000000000) ≤ Real.cos (11497/2048) ∧ Real.cos (11497/2048) ≤ (7841843271/10000000000)) ∧ ((-6205279537/10000000000) ≤ Real.sin (11497/2048) ∧ Real.sin (11497/2048) ≤ (-387829971/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 88 128 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (942049/4194304) :=
  rpow_hi 9 (by norm_num) (87/128) 87 128 (942049/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((3464922579/5000000000) ≤ Real.cos (1649/2048) ∧ Real.cos (1649/2048) ≤ (6929845159/10000000000)) ∧ ((3604762339/5000000000) ≤ Real.sin (1649/2048) ∧ Real.sin (1649/2048) ≤ (7209524679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 88 128 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (3507783/16777216) :=
  rpow_hi 10 (by norm_num) (87/128) 87 128 (3507783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-5378422543/10000000000) ≤ Real.cos (1095/512) ∧ Real.cos (1095/512) ≤ (-2689211271/5000000000)) ∧ ((8430454967/10000000000) ≤ Real.sin (1095/512) ∧ Real.sin (1095/512) ≤ (1053806871/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 88 128 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (3287749/16777216) :=
  rpow_hi 11 (by norm_num) (87/128) 87 128 (3287749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1954015637/2000000000) ≤ Real.cos (3437/1024) ∧ Real.cos (3437/1024) ≤ (-1221259773/1250000000)) ∧ ((-2132034773/10000000000) ≤ Real.sin (3437/1024) ∧ Real.sin (3437/1024) ≤ (-533008693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 88 128 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (774737/4194304) :=
  rpow_hi 12 (by norm_num) (87/128) 87 128 (774737/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-23364667/100000000) ≤ Real.cos (573/128) ∧ Real.cos (573/128) ≤ (-2336466699/10000000000)) ∧ ((-9723215691/10000000000) ≤ Real.sin (573/128) ∧ Real.sin (573/128) ≤ (-972321569/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (11/16) 88 128 (1438313/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (2934857/16777216) :=
  rpow_hi 13 (by norm_num) (87/128) 87 128 (2934857/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((897811627/1250000000) ≤ Real.cos (2823/512) ∧ Real.cos (2823/512) ≤ (7182493017/10000000000)) ∧ ((-6957858441/10000000000) ≤ Real.sin (2823/512) ∧ Real.sin (2823/512) ≤ (-173946461/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (11/16) 88 128 (2733735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (2790689/16777216) :=
  rpow_hi 14 (by norm_num) (87/128) 87 128 (2790689/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((613057619/625000000) ≤ Real.cos (401/2048) ∧ Real.cos (401/2048) ≤ (1961784381/2000000000)) ∧ ((1945520773/10000000000) ≤ Real.sin (401/2048) ∧ Real.sin (401/2048) ≤ (972760387/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (11/16) 88 128 (1303547/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((87/128):ℝ)) ≤ (665711/4194304) :=
  rpow_hi 15 (by norm_num) (87/128) 87 128 (665711/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-1955666377/2000000000) ≤ Real.cos (3433/1024) ∧ Real.cos (3433/1024) ≤ (-2444582971/2500000000)) ∧ ((-523463559/2500000000) ≤ Real.sin (3433/1024) ∧ Real.sin (3433/1024) ≤ (-418770847/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (45/64) 45 64 (10305239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 44 64 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1133046367/1250000000) ≤ Real.cos (5541/2048) ∧ Real.cos (5541/2048) ≤ (-1812874187/2000000000)) ∧ ((2111704261/5000000000) ≤ Real.sin (5541/2048) ∧ Real.sin (5541/2048) ≤ (4223408523/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (45/64) 45 64 (968621/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 44 64 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((4562613067/5000000000) ≤ Real.cos (863/2048) ∧ Real.cos (863/2048) ≤ (1825045227/2000000000)) ∧ ((4090262581/10000000000) ≤ Real.sin (863/2048) ∧ Real.sin (863/2048) ≤ (2045131291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (45/64) 45 64 (1582473/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 44 64 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-2319946911/2500000000) ≤ Real.cos (451/128) ∧ Real.cos (451/128) ≤ (-9279787643/10000000000)) ∧ ((-3726330809/10000000000) ≤ Real.sin (451/128) ∧ Real.sin (451/128) ≤ (-465791351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (45/64) 45 64 (5410737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 44 64 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((1949552583/2000000000) ≤ Real.cos (12407/2048) ∧ Real.cos (12407/2048) ≤ (2436940729/2500000000)) ∧ ((-3570947/16000000) ≤ Real.sin (12407/2048) ∧ Real.sin (12407/2048) ≤ (-1115920937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (45/64) 45 64 (4759727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 44 64 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-424726377/1250000000) ≤ Real.cos (3927/2048) ∧ Real.cos (3927/2048) ≤ (-679562203/2000000000)) ∧ ((940504547/1000000000) ≤ Real.sin (3927/2048) ∧ Real.sin (3927/2048) ≤ (9405045471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (45/64) 45 64 (533851/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 44 64 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2016626901/2500000000) ≤ Real.cos (7729/2048) ∧ Real.cos (7729/2048) ≤ (-8066507603/10000000000)) ∧ ((-5910283841/10000000000) ≤ Real.sin (7729/2048) ∧ Real.sin (7729/2048) ≤ (-18469637/31250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (45/64) 45 64 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 44 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((643256409/1000000000) ≤ Real.cos (5541/1024) ∧ Real.cos (5541/1024) ≤ (6432564091/10000000000)) ∧ ((-1914127073/2500000000) ≤ Real.sin (5541/1024) ∧ Real.sin (5541/1024) ≤ (-7656508291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (45/64) 45 64 (3579051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 44 64 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((8293944527/10000000000) ≤ Real.cos (607/1024) ∧ Real.cos (607/1024) ≤ (518371533/625000000)) ∧ ((2793317211/5000000000) ≤ Real.sin (607/1024) ∧ Real.sin (607/1024) ≤ (5586634423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (45/64) 45 64 (3323491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 44 64 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (45/64) 45 64 (3108067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 44 64 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((-9998928441/10000000000) ≤ Real.cos (1601/512) ∧ Real.cos (1601/512) ≤ (-249973211/250000000)) ∧ ((18298757/1250000000) ≤ Real.sin (1601/512) ∧ Real.sin (1601/512) ≤ (146390057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (45/64) 45 64 (2923615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((12:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3039367/16777216) :=
  rpow_hi 12 (by norm_num) (11/16) 44 64 (3039367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-4552410149/10000000000) ≤ Real.cos (8683/2048) ∧ Real.cos (8683/2048) ≤ (-1138102537/2500000000)) ∧ ((-1112960311/1250000000) ≤ Real.sin (8683/2048) ∧ Real.sin (8683/2048) ≤ (-8903682487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (45/64) 45 64 (1381809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((13:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2876631/16777216) :=
  rpow_hi 13 (by norm_num) (11/16) 44 64 (2876631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-1219943929/1250000000) ≤ Real.cos (1721/512) ∧ Real.cos (1721/512) ≤ (-9759551431/10000000000)) ∧ ((-2179714627/10000000000) ≤ Real.sin (1721/512) ∧ Real.sin (1721/512) ≤ (-1089857313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-365010503/400000000) ≤ Real.cos (5571/2048) ∧ Real.cos (5571/2048) ≤ (-4562631287/5000000000)) ∧ ((818036257/2000000000) ≤ Real.sin (5571/2048) ∧ Real.sin (5571/2048) ≤ (2045090643/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((904776619/1000000000) ≤ Real.cos (901/2048) ∧ Real.cos (901/2048) ≤ (9047766191/10000000000)) ∧ ((851772903/2000000000) ≤ Real.sin (901/2048) ∧ Real.sin (901/2048) ≤ (1064716129/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-2299877411/2500000000) ≤ Real.cos (7259/2048) ∧ Real.cos (7259/2048) ≤ (-9199509643/10000000000)) ∧ ((-784066893/2000000000) ≤ Real.sin (7259/2048) ∧ Real.sin (7259/2048) ≤ (-30627613/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((9797389739/10000000000) ≤ Real.cos (12455/2048) ∧ Real.cos (12455/2048) ≤ (489869487/500000000)) ∧ ((-250348329/1250000000) ≤ Real.sin (12455/2048) ∧ Real.sin (12455/2048) ≤ (-2002786631/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-227502401/625000000) ≤ Real.cos (995/512) ∧ Real.cos (995/512) ≤ (-728007683/2000000000)) ∧ ((1862794893/2000000000) ≤ Real.sin (995/512) ∧ Real.sin (995/512) ≤ (4656987233/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-7901903021/10000000000) ≤ Real.cos (7785/2048) ∧ Real.cos (7785/2048) ≤ (-395095151/500000000)) ∧ ((-6128615559/10000000000) ≤ Real.sin (7785/2048) ∧ Real.sin (7785/2048) ≤ (-3064307779/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((6650437697/10000000000) ≤ Real.cos (11141/2048) ∧ Real.cos (11141/2048) ≤ (3325218849/5000000000)) ∧ ((-933505477/1250000000) ≤ Real.sin (11141/2048) ∧ Real.sin (11141/2048) ≤ (-1493608763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((8121043401/10000000000) ≤ Real.cos (319/512) ∧ Real.cos (319/512) ≤ (4060521701/5000000000)) ∧ ((729390307/1250000000) ≤ Real.sin (319/512) ∧ Real.sin (319/512) ≤ (5835122457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-3694549687/10000000000) ≤ Real.cos (499/256) ∧ Real.cos (499/256) ≤ (-1847274843/5000000000)) ∧ ((580780397/625000000) ≤ Real.sin (499/256) ∧ Real.sin (499/256) ≤ (9292486353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-499918323/500000000) ≤ Real.cos (6471/2048) ∧ Real.cos (6471/2048) ≤ (-9998366459/10000000000)) ∧ ((-18074331/1000000000) ≤ Real.sin (6471/2048) ∧ Real.sin (6471/2048) ≤ (-180743309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-4249905813/10000000000) ≤ Real.cos (547/128) ∧ Real.cos (547/128) ≤ (-1062476453/2500000000)) ∧ ((-9051977717/10000000000) ≤ Real.sin (547/128) ∧ Real.sin (547/128) ≤ (-2262994429/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((111653897/200000000) ≤ Real.cos (679/128) ∧ Real.cos (679/128) ≤ (5582694851/10000000000)) ∧ ((-1659319357/2000000000) ≤ Real.sin (679/128) ∧ Real.sin (679/128) ≤ (-518537299/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (45/64) 45 64 (2623301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((14:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (683435/4194304) :=
  rpow_hi 14 (by norm_num) (11/16) 44 64 (683435/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((-2442258997/2500000000) ≤ Real.cos (6875/2048) ∧ Real.cos (6875/2048) ≤ (-9769035987/10000000000)) ∧ ((-267100633/1250000000) ≤ Real.sin (6875/2048) ∧ Real.sin (6875/2048) ≤ (-2136805063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 46 64 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((2:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2576311/4194304) :=
  rpow_hi 2 (by norm_num) (45/64) 45 64 (2576311/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-9095060703/10000000000) ≤ Real.cos (1389/512) ∧ Real.cos (1389/512) ≤ (-4547530351/5000000000)) ∧ ((5196133/12500000) ≤ Real.sin (1389/512) ∧ Real.sin (1389/512) ≤ (4156906401/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 46 64 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((3:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (7748973/16777216) :=
  rpow_hi 3 (by norm_num) (45/64) 45 64 (7748973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((908688721/1000000000) ≤ Real.cos (441/1024) ∧ Real.cos (441/1024) ≤ (9086887211/10000000000)) ∧ ((834948641/2000000000) ≤ Real.sin (441/1024) ∧ Real.sin (441/1024) ≤ (2087371603/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 46 64 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((4:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (6329897/16777216) :=
  rpow_hi 4 (by norm_num) (45/64) 45 64 (6329897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((-1154903007/1250000000) ≤ Real.cos (3619/1024) ∧ Real.cos (3619/1024) ≤ (-1847844811/2000000000)) ∧ ((-1912899557/5000000000) ≤ Real.sin (3619/1024) ∧ Real.sin (3619/1024) ≤ (-3825799113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 46 64 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((5:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2705371/8388608) :=
  rpow_hi 5 (by norm_num) (45/64) 45 64 (2705371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((1954649479/2000000000) ≤ Real.cos (12431/2048) ∧ Real.cos (12431/2048) ≤ (2443311849/2500000000)) ∧ ((-1058729823/5000000000) ≤ Real.sin (12431/2048) ∧ Real.sin (12431/2048) ≤ (-423491929/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 46 64 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((6:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (1189933/4194304) :=
  rpow_hi 6 (by norm_num) (45/64) 45 64 (1189933/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-704300889/2000000000) ≤ Real.cos (1977/1024) ∧ Real.cos (1977/1024) ≤ (-880376111/2500000000)) ∧ ((9359434087/10000000000) ≤ Real.sin (1977/1024) ∧ Real.sin (1977/1024) ≤ (1169929261/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 46 64 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((7:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (4270813/16777216) :=
  rpow_hi 7 (by norm_num) (45/64) 45 64 (4270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-319398063/400000000) ≤ Real.cos (7757/2048) ∧ Real.cos (7757/2048) ≤ (-3992475787/5000000000)) ∧ ((-3010006161/5000000000) ≤ Real.sin (7757/2048) ∧ Real.sin (7757/2048) ≤ (-6020012321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 46 64 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((8:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (3888079/16777216) :=
  rpow_hi 8 (by norm_num) (45/64) 45 64 (3888079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((1308805167/2000000000) ≤ Real.cos (1389/256) ∧ Real.cos (1389/256) ≤ (1636006459/2500000000)) ∧ ((-756146321/1000000000) ≤ Real.sin (1389/256) ∧ Real.sin (1389/256) ≤ (-7561463209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (23/32) 46 64 (3458261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((9:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (223691/1048576) :=
  rpow_hi 9 (by norm_num) (45/64) 45 64 (223691/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((1641686861/2000000000) ≤ Real.cos (1245/2048) ∧ Real.cos (1245/2048) ≤ (4104217153/5000000000)) ∧ ((285576637/500000000) ≤ Real.sin (1245/2048) ∧ Real.sin (1245/2048) ≤ (5711532741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (23/32) 46 64 (3206045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((10:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (415437/2097152) :=
  rpow_hi 10 (by norm_num) (45/64) 45 64 (415437/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((-886086027/2500000000) ≤ Real.cos (3959/2048) ∧ Real.cos (3959/2048) ≤ (-3544344107/10000000000)) ∧ ((467540439/500000000) ≤ Real.sin (3959/2048) ∧ Real.sin (3959/2048) ≤ (9350808781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (23/32) 46 64 (2993771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((11:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (388509/2097152) :=
  rpow_hi 11 (by norm_num) (45/64) 45 64 (388509/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((-9999980753/10000000000) ≤ Real.cos (3219/1024) ∧ Real.cos (3219/1024) ≤ (-624998797/625000000)) ∧ ((-19620327/10000000000) ≤ Real.sin (3219/1024) ∧ Real.sin (3219/1024) ≤ (-9810163/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (23/32) 46 64 (703069/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((12:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (730905/4194304) :=
  rpow_hi 12 (by norm_num) (45/64) 45 64 (730905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-879918047/2000000000) ≤ Real.cos (4359/1024) ∧ Real.cos (4359/1024) ≤ (-2199795117/5000000000)) ∧ ((-4490089247/5000000000) ≤ Real.sin (4359/1024) ∧ Real.sin (4359/1024) ≤ (-8980178493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (23/32) 46 64 (1327525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((13:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2763623/16777216) :=
  rpow_hi 13 (by norm_num) (45/64) 45 64 (2763623/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((5436001267/10000000000) ≤ Real.cos (2707/512) ∧ Real.cos (2707/512) ≤ (1359000317/2500000000)) ∧ ((-1049180411/1250000000) ≤ Real.sin (2707/512) ∧ Real.sin (2707/512) ≤ (-8393443287/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (23/32) 46 64 (2517329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((14:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (1311653/8388608) :=
  rpow_hi 14 (by norm_num) (45/64) 45 64 (1311653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((2498369811/2500000000) ≤ Real.cos (6397/1024) ∧ Real.cos (6397/1024) ≤ (1998695849/2000000000)) ∧ ((-72214289/2000000000) ≤ Real.sin (6397/1024) ∧ Real.sin (6397/1024) ≤ (-90267861/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (1197771/8388608) ≤ (((15:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (23/32) 46 64 (1197771/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((15:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (1249543/8388608) :=
  rpow_hi 15 (by norm_num) (45/64) 45 64 (1249543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((-1947781953/2000000000) ≤ Real.cos (6903/2048) ∧ Real.cos (6903/2048) ≤ (-2434727441/2500000000)) ∧ ((-7094257/31250000) ≤ Real.sin (6903/2048) ∧ Real.sin (6903/2048) ≤ (-2270162239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-9182263407/10000000000) ≤ Real.cos (175/64) ∧ Real.cos (175/64) ≤ (-4591131703/5000000000)) ∧ ((792112081/2000000000) ≤ Real.sin (175/64) ∧ Real.sin (175/64) ≤ (1980280203/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((4484675733/5000000000) ≤ Real.cos (469/1024) ∧ Real.cos (469/1024) ≤ (8969351467/10000000000)) ∧ ((176864849/400000000) ≤ Real.sin (469/1024) ∧ Real.sin (469/1024) ≤ (2210810613/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-4556583561/5000000000) ≤ Real.cos (7303/2048) ∧ Real.cos (7303/2048) ≤ (-9113167121/10000000000)) ∧ ((-51463253/125000000) ≤ Real.sin (7303/2048) ∧ Real.sin (7303/2048) ≤ (-4117060239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((9841634943/10000000000) ≤ Real.cos (12503/2048) ∧ Real.cos (12503/2048) ≤ (76887773/78125000)) ∧ ((-443157819/2500000000) ≤ Real.sin (12503/2048) ∧ Real.sin (12503/2048) ≤ (-70905251/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-775065473/2000000000) ≤ Real.cos (63/32) ∧ Real.cos (63/32) ≤ (-968831841/2500000000)) ∧ ((9218559421/10000000000) ≤ Real.sin (63/32) ∧ Real.sin (63/32) ≤ (4609279711/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-1546278141/2000000000) ≤ Real.cos (7841/2048) ∧ Real.cos (7841/2048) ≤ (-483211919/625000000)) ∧ ((-1268473063/2000000000) ≤ Real.sin (7841/2048) ∧ Real.sin (7841/2048) ≤ (-3171182657/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((1716585723/2500000000) ≤ Real.cos (11201/2048) ∧ Real.cos (11201/2048) ≤ (6866342893/10000000000)) ∧ ((-7270029937/10000000000) ≤ Real.sin (11201/2048) ∧ Real.sin (11201/2048) ≤ (-454376871/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((397035003/500000000) ≤ Real.cos (669/1024) ∧ Real.cos (669/1024) ≤ (7940700061/10000000000)) ∧ ((6078263119/10000000000) ≤ Real.sin (669/1024) ∧ Real.sin (669/1024) ≤ (75978289/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-3987567083/10000000000) ≤ Real.cos (4057/2048) ∧ Real.cos (4057/2048) ≤ (-1993783541/5000000000)) ∧ ((4585283763/5000000000) ≤ Real.sin (4057/2048) ∧ Real.sin (4057/2048) ≤ (9170567527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-2496776143/2500000000) ≤ Real.cos (3269/1024) ∧ Real.cos (3269/1024) ≤ (-9987104571/10000000000)) ∧ ((-507683251/10000000000) ≤ Real.sin (3269/1024) ∧ Real.sin (3269/1024) ≤ (-2030733/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-787618009/2000000000) ≤ Real.cos (4411/1024) ∧ Real.cos (4411/1024) ≤ (-984522511/2500000000)) ∧ ((-287247591/312500000) ≤ Real.sin (4411/1024) ∧ Real.sin (4411/1024) ≤ (-9191922911/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((5866908901/10000000000) ≤ Real.cos (10935/2048) ∧ Real.cos (10935/2048) ≤ (2933454451/5000000000)) ∧ ((-8098109653/10000000000) ≤ Real.sin (10935/2048) ∧ Real.sin (10935/2048) ≤ (-2024527413/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-1943485977/2000000000) ≤ Real.cos (3461/1024) ∧ Real.cos (3461/1024) ≤ (-2429357471/2500000000)) ∧ ((-1180207231/5000000000) ≤ Real.sin (3461/1024) ∧ Real.sin (3461/1024) ≤ (-2360414461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-4619646111/5000000000) ≤ Real.cos (2815/1024) ∧ Real.cos (2815/1024) ≤ (-9239292221/10000000000)) ∧ ((3825634489/10000000000) ≤ Real.sin (2815/1024) ∧ Real.sin (2815/1024) ≤ (382563449/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((177715409/200000000) ≤ Real.cos (61/128) ∧ Real.cos (61/128) ≤ (8885770451/10000000000)) ∧ ((2293637041/5000000000) ≤ Real.sin (61/128) ∧ Real.sin (61/128) ≤ (4587274083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-4512361329/5000000000) ≤ Real.cos (3673/1024) ∧ Real.cos (3673/1024) ≤ (-9024722657/10000000000)) ∧ ((-1076869913/2500000000) ≤ Real.sin (3673/1024) ∧ Real.sin (3673/1024) ≤ (-4307479651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((2470306433/2500000000) ≤ Real.cos (1569/256) ∧ Real.cos (1569/256) ≤ (9881225733/10000000000)) ∧ ((-307335519/2000000000) ≤ Real.sin (1569/256) ∧ Real.sin (1569/256) ≤ (-768338797/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-4112569357/10000000000) ≤ Real.cos (4085/2048) ∧ Real.cos (4085/2048) ≤ (-1028142339/2500000000)) ∧ ((9115194637/10000000000) ≤ Real.sin (4085/2048) ∧ Real.sin (4085/2048) ≤ (4557597319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-3777549069/5000000000) ≤ Real.cos (7897/2048) ∧ Real.cos (7897/2048) ≤ (-7555098137/10000000000)) ∧ ((-3275686651/5000000000) ≤ Real.sin (7897/2048) ∧ Real.sin (7897/2048) ≤ (-6551373301/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((141458083/200000000) ≤ Real.cos (2815/512) ∧ Real.cos (2815/512) ≤ (7072904151/10000000000)) ∧ ((-7069230997/10000000000) ≤ Real.sin (2815/512) ∧ Real.sin (2815/512) ≤ (-1767307749/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((3876539887/5000000000) ≤ Real.cos (175/256) ∧ Real.cos (175/256) ≤ (310123191/400000000)) ∧ ((1263166719/2000000000) ≤ Real.sin (175/256) ∧ Real.sin (175/256) ≤ (1578958399/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-4272153781/10000000000) ≤ Real.cos (4121/2048) ∧ Real.cos (4121/2048) ≤ (-213607689/500000000)) ∧ ((2260374721/2500000000) ≤ Real.sin (4121/2048) ∧ Real.sin (4121/2048) ≤ (1808299777/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-79717971/80000000) ≤ Real.cos (3303/1024) ∧ Real.cos (3303/1024) ≤ (-4982373187/5000000000)) ∧ ((-167789117/2000000000) ≤ Real.sin (3303/1024) ∧ Real.sin (3303/1024) ≤ (-52434099/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-906556237/2500000000) ≤ Real.cos (8891/2048) ∧ Real.cos (8891/2048) ≤ (-3626224947/10000000000)) ∧ ((-9319361171/10000000000) ≤ Real.sin (8891/2048) ∧ Real.sin (8891/2048) ≤ (-931936117/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((6147924161/10000000000) ≤ Real.cos (11007/2048) ∧ Real.cos (11007/2048) ≤ (3073962081/5000000000)) ∧ ((-394344483/500000000) ≤ Real.sin (11007/2048) ∧ Real.sin (11007/2048) ≤ (-7886889659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((199721973/200000000) ≤ Real.cos (27/512) ∧ Real.cos (27/512) ≤ (9986098651/10000000000)) ∧ ((527099367/10000000000) ≤ Real.sin (27/512) ∧ Real.sin (27/512) ≤ (65887421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp161 : (2499081/16777216) ≤ (((15:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (45/64) 45 64 (2499081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((15:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2607099/16777216) :=
  rpow_hi 15 (by norm_num) (11/16) 44 64 (2607099/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt163 : ((-486441973/500000000) ≤ Real.cos (27/8) ∧ Real.cos (27/8) ≤ (-9728839459/10000000000)) ∧ ((-3700701/16000000) ≤ Real.sin (27/8) ∧ Real.sin (27/8) ≤ (-578234531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((-9211024873/10000000000) ≤ Real.cos (5615/2048) ∧ Real.cos (5615/2048) ≤ (-1151378109/1250000000)) ∧ ((389320187/1000000000) ≤ Real.sin (5615/2048) ∧ Real.sin (5615/2048) ≤ (3893201871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((1785589033/2000000000) ≤ Real.cos (957/2048) ∧ Real.cos (957/2048) ≤ (4463972583/5000000000)) ∧ ((4504641507/10000000000) ≤ Real.sin (957/2048) ∧ Real.sin (957/2048) ≤ (1126160377/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-453420797/500000000) ≤ Real.cos (7325/2048) ∧ Real.cos (7325/2048) ≤ (-9068415939/10000000000)) ∧ ((-2107358083/5000000000) ≤ Real.sin (7325/2048) ∧ Real.sin (7325/2048) ≤ (-842943233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((9862539721/10000000000) ≤ Real.cos (783/128) ∧ Real.cos (783/128) ≤ (4931269861/5000000000)) ∧ ((-413091261/2500000000) ≤ Real.sin (783/128) ∧ Real.sin (783/128) ≤ (-1652365043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((-999130203/2500000000) ≤ Real.cos (4059/2048) ∧ Real.cos (4059/2048) ≤ (-3996520811/10000000000)) ∧ ((4583334523/5000000000) ≤ Real.sin (4059/2048) ∧ Real.sin (4059/2048) ≤ (9166669047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((-1528791763/2000000000) ≤ Real.cos (7869/2048) ∧ Real.cos (7869/2048) ≤ (-3821979407/5000000000)) ∧ ((-161186797/250000000) ≤ Real.sin (7869/2048) ∧ Real.sin (7869/2048) ≤ (-6447471879/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((3484297919/5000000000) ≤ Real.cos (5615/1024) ∧ Real.cos (5615/1024) ≤ (6968595839/10000000000)) ∧ ((-7172075853/10000000000) ≤ Real.sin (5615/1024) ∧ Real.sin (5615/1024) ≤ (-1793018963/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((490486809/625000000) ≤ Real.cos (1369/2048) ∧ Real.cos (1369/2048) ≤ (1569557789/2000000000)) ∧ ((6197758359/10000000000) ≤ Real.sin (1369/2048) ∧ Real.sin (1369/2048) ≤ (154943959/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-516295577/1250000000) ≤ Real.cos (4089/2048) ∧ Real.cos (4089/2048) ≤ (-826072923/2000000000)) ∧ ((1821428979/2000000000) ≤ Real.sin (4089/2048) ∧ Real.sin (4089/2048) ≤ (142299139/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((-9977300373/10000000000) ≤ Real.cos (1643/512) ∧ Real.cos (1643/512) ≤ (-2494325093/2500000000)) ∧ ((-134681443/2000000000) ≤ Real.sin (1643/512) ∧ Real.sin (1643/512) ≤ (-336703607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((-946238523/2500000000) ≤ Real.cos (1107/256) ∧ Real.cos (1107/256) ≤ (-3784954091/10000000000)) ∧ ((-2314007921/2500000000) ≤ Real.sin (1107/256) ∧ Real.sin (1107/256) ≤ (-9256031683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((93880387/156250000) ≤ Real.cos (10971/2048) ∧ Real.cos (10971/2048) ≤ (6008344769/10000000000)) ∧ ((-7993734619/10000000000) ≤ Real.sin (10971/2048) ∧ Real.sin (10971/2048) ≤ (-3996867309/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((4996907281/5000000000) ≤ Real.cos (3235/512) ∧ Real.cos (3235/512) ≤ (9993814563/10000000000)) ∧ ((43958519/1250000000) ≤ Real.sin (3235/512) ∧ Real.sin (3235/512) ≤ (351668153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((5941640977/10000000000) ≤ Real.cos (957/1024) ∧ Real.cos (957/1024) ≤ (2970820489/5000000000)) ∧ ((4021719237/5000000000) ≤ Real.sin (957/1024) ∧ Real.sin (957/1024) ≤ (321737539/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (1143479/8388608) ≤ (((16:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (23/32) 46 64 (1143479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((16:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2388215/16777216) :=
  rpow_hi 16 (by norm_num) (45/64) 45 64 (2388215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((-2069931559/10000000000) ≤ Real.cos (911/512) ∧ Real.cos (911/512) ≤ (-1034965779/5000000000)) ∧ ((4891711953/5000000000) ≤ Real.sin (911/512) ∧ Real.sin (911/512) ≤ (9783423907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (1094723/8388608) ≤ (((17:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (23/32) 46 64 (1094723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((17:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2288553/16777216) :=
  rpow_hi 17 (by norm_num) (45/64) 45 64 (2288553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((-1688203053/2000000000) ≤ Real.cos (5275/2048) ∧ Real.cos (5275/2048) ≤ (-263781727/312500000)) ∧ ((2680916881/5000000000) ≤ Real.sin (5275/2048) ∧ Real.sin (5275/2048) ≤ (5361833763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (262665/2097152) ≤ (((18:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (23/32) 46 64 (262665/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((18:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2198401/16777216) :=
  rpow_hi 18 (by norm_num) (45/64) 45 64 (2198401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((-392988661/400000000) ≤ Real.cos (3409/1024) ∧ Real.cos (3409/1024) ≤ (-2456179131/2500000000)) ∧ ((-116507531/625000000) ≤ Real.sin (3409/1024) ∧ Real.sin (3409/1024) ≤ (-372824099/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (505307/4194304) ≤ (((19:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (23/32) 46 64 (505307/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((19:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2116395/16777216) :=
  rpow_hi 19 (by norm_num) (45/64) 45 64 (2116395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (47/64) 47 64 (10084419/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 46 64 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (47/64) 47 64 (935931/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 46 64 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (47/64) 47 64 (6061525/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 46 64 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (47/64) 47 64 (2572667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 46 64 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (47/64) 47 64 (2250271/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 46 64 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (47/64) 47 64 (502355/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 46 64 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (47/64) 47 64 (3643451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 46 64 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (47/64) 47 64 (835387/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 46 64 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (47/64) 47 64 (773187/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((10:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1603025/8388608) :=
  rpow_hi 10 (by norm_num) (23/32) 46 64 (1603025/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (47/64) 47 64 (1441839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((11:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (187111/1048576) :=
  rpow_hi 11 (by norm_num) (23/32) 46 64 (187111/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (1352589/8388608) ≤ (((12:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (47/64) 47 64 (1352589/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((12:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2812281/16777216) :=
  rpow_hi 12 (by norm_num) (23/32) 46 64 (2812281/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (2550747/16777216) ≤ (((13:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (47/64) 47 64 (2550747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((13:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2655055/16777216) :=
  rpow_hi 13 (by norm_num) (23/32) 46 64 (2655055/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 48 64 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((2:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (1260553/2097152) :=
  rpow_hi 2 (by norm_num) (47/64) 47 64 (1260553/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 48 64 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((3:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (7487453/16777216) :=
  rpow_hi 3 (by norm_num) (47/64) 47 64 (7487453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 48 64 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((4:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3030765/8388608) :=
  rpow_hi 4 (by norm_num) (47/64) 47 64 (3030765/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 48 64 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((5:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (5145339/16777216) :=
  rpow_hi 5 (by norm_num) (47/64) 47 64 (5145339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 48 64 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((6:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (4500547/16777216) :=
  rpow_hi 6 (by norm_num) (47/64) 47 64 (4500547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 48 64 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((7:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (4018845/16777216) :=
  rpow_hi 7 (by norm_num) (47/64) 47 64 (4018845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 48 64 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((8:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (56929/262144) :=
  rpow_hi 8 (by norm_num) (47/64) 47 64 (56929/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 48 64 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((9:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3341553/16777216) :=
  rpow_hi 9 (by norm_num) (47/64) 47 64 (3341553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 48 64 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((10:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3092753/16777216) :=
  rpow_hi 10 (by norm_num) (47/64) 47 64 (3092753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 48 64 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((11:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (2883683/16777216) :=
  rpow_hi 11 (by norm_num) (47/64) 47 64 (2883683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 12 (by norm_num) (3/4) 48 64 (2602157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((12:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (2705183/16777216) :=
  rpow_hi 12 (by norm_num) (47/64) 47 64 (2705183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (2415637/16777216) ≤ (((14:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (47/64) 47 64 (2415637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((14:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1258667/8388608) :=
  rpow_hi 14 (by norm_num) (23/32) 46 64 (1258667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (87/128) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-41/128) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10474027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (1985520098711295603/204800000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (448433/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6997/2048) (625/131072) (by norm_num) hx2
  have hc2r : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-600714951/625000000) := cos_encl2 _ (6997/2048) (isub (-385497489/400000000) (-600714951/625000000) (imul_py (-962449293/1000000000) (-9624383511/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2588859/2000000000) (2588859/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2668691211/10000000000) := sin_encl2 _ (6997/2048) (iadd (-345063549/1250000000) (-2668691211/10000000000) (imul_py (-2714615233/10000000000) (-271458437/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-45893159/10000000000) (45893159/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-600714951/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2668691211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-752082301/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-238720763/400000000) := imul_px (-752082301/1250000000) (-238720763/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-215423401/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-12945837/78125000) := imul_px (-215423401/1250000000) (-12945837/78125000) hp2 hs2 (by norm_num)
  have hS2 : (497917699/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (161279237/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-215423401/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-12945837/78125000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3975545/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (3146974900887131381/204800000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2951261/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5749/2048) (7773/1048576) (by norm_num) hx3
  have hc3r : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271421/10000000000) := cos_encl2 _ (5749/2048) (isub (-9470198591/10000000000) (-9421271421/10000000000) (imul_py (-2361466193/2500000000) (-236140131/250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24333819/10000000000) (24333819/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3352648151/10000000000) := sin_encl2 _ (5749/2048) (iadd (3212515257/10000000000) (3352648151/10000000000) (imul_nn (3282536607/10000000000) (3282626801/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-1400427/200000000) (1400427/200000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3352648151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4488134463/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4426786009/10000000000) := imul_px (-4488134463/10000000000) (-4426786009/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1509469047/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (794446683/5000000000) := imul_nn (1509469047/10000000000) (794446683/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-504792871/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-98701271/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-213918161/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-6817377/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6538941/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (3971040197425255191/204800000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566297/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1125/2048) (9703/1048576) (by norm_num) hx4
  have hc4r : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (428856461/500000000) := cos_encl2 _ (1125/2048) (isub (8480138201/10000000000) (428856461/500000000) (imul_nn (1705690227/2000000000) (4264408143/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-24156467/5000000000) (24156467/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299964683/10000000000) := sin_encl2 _ (1125/2048) (iadd (2570949157/5000000000) (5299964683/10000000000) (imul_nn (1305204933/2500000000) (1044208653/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-39460709/5000000000) (39460709/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (428856461/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299964683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (653907841/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3342946883/10000000000) := imul_nn (653907841/2000000000) (3342946883/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1982472187/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (206566789/1000000000) := imul_nn (1982472187/10000000000) (206566789/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (1382373167/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2948141799/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (884277013/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (49937353/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1404685/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (9220469800329613743/409600000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479877/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (235/64) (1403/131072) (by norm_num) hx5
  have hc5r : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1071501279/1250000000) := cos_encl2 _ (235/64) (isub (-347231263/400000000) (-1071501279/1250000000) (imul_py (-8626643007/10000000000) (-5391343/6250000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-6767321/1250000000) (6767321/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4965139627/10000000000) := sin_encl2 _ (235/64) (iadd (-5150109253/10000000000) (-4965139627/10000000000) (imul_py (-1264442329/2500000000) (-1264369891/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-92339937/10000000000) (92339937/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1071501279/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4965139627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-90850619/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2834918937/10000000000) := imul_px (-90850619/312500000) (-2834918937/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1724787049/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-205257693/1250000000) := imul_px (-1724787049/10000000000) (-205257693/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-71236737/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (56611431/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (43766977/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2776817/78125000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2481935/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (10264989999202176209/409600000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628231/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12745/2048) (3129/262144) (by norm_num) hx6
  have hc6r : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (624321451/625000000) := cos_encl2 _ (12745/2048) (isub (1994821517/2000000000) (624321451/625000000) (imul_nn (499063493/500000000) (9981980941/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-286491/400000000) (286491/400000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60107193/1250000000) := sin_encl2 _ (12745/2048) (iadd (-719193889/10000000000) (-60107193/1250000000) (imul_py (-60004709/1000000000) (-600004343/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-119146799/10000000000) (119146799/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (624321451/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-60107193/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (291001261/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (369435611/1250000000) := imul_nn (291001261/1000000000) (369435611/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-106393843/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-28058681/2000000000) := imul_px (-106393843/5000000000) (-28058681/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (43242799/156250000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12274831/40000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-169020709/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (215139171/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4470103/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (11148119243932537291/409600000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1092789/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4295/2048) (6731/524288) (by norm_num) hx7
  have hc7r : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-614071921/1250000000) := cos_encl2 _ (4295/2048) (isub (-641874943/1250000000) (-614071921/1250000000) (imul_py (-200959779/400000000) (-5023580437/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-111005069/10000000000) (111005069/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (87108563/100000000) := sin_encl2 _ (4295/2048) (iadd (8581143999/10000000000) (87108563/100000000) (imul_nn (2161410967/2500000000) (8646356431/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-64499869/10000000000) (64499869/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-614071921/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (87108563/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-684081819/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-10071499/78125000) := imul_px (-684081819/5000000000) (-10071499/78125000) hp7 hc7 (by norm_num)
  have hi7 : (450370611/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (290113873/1250000000) := imul_nn (450370611/2000000000) (290113873/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (699687749/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (889777939/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1041416173/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (507210031/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4082265/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (11913120592278423829/409600000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1043233/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4061/1024) (3617/262144) (by norm_num) hx8
  have hc8r : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3344657797/5000000000) := cos_encl2 _ (4061/1024) (isub (-3446259823/5000000000) (-3344657797/5000000000) (imul_py (-6791240847/10000000000) (-6790594393/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-101278799/10000000000) (101278799/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3622916117/5000000000) := sin_encl2 _ (4061/1024) (iadd (-743393877/1000000000) (-3622916117/5000000000) (imul_py (-3670117429/5000000000) (-3669768073/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-11712989/1250000000) (11712989/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3344657797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3622916117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1677101357/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-800713367/5000000000) := imul_px (-1677101357/10000000000) (-800713367/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1808840517/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1734657199/10000000000) := imul_px (-1808840517/10000000000) (-1734657199/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-277725859/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (22266143/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (273991829/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (200348239/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (942049/4194304) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (3146974900888460509/102400000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2935557/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11497/2048) (7675/524288) (by norm_num) hx9
  have hc9r : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932681743/10000000000) := cos_encl2 _ (11497/2048) (isub (3875082277/5000000000) (7932681743/10000000000) (imul_nn (3920501513/5000000000) (7841843271/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11354809/1250000000) (11354809/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044909341/5000000000) := sin_encl2 _ (11497/2048) (iadd (-6320075503/10000000000) (-3044909341/5000000000) (imul_py (-6205279537/10000000000) (-775576831/1250000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-57397983/5000000000) (57397983/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7932681743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044909341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1711074517/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1781696059/10000000000) := imul_nn (1711074517/10000000000) (1781696059/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-709750749/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-268900963/2000000000) := imul_px (-709750749/5000000000) (-268900963/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (716674329/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1959825203/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1145509669/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-543111859/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3507783/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (1319150999775752719/40960000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (860301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1649/2048) (16013/1048576) (by norm_num) hx10
  have hc10r : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3519971579/5000000000) := cos_encl2 _ (1649/2048) (isub (6818939107/10000000000) (3519971579/5000000000) (imul_nn (3464518553/5000000000) (6929845159/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-110097999/10000000000) (110097999/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (182883791/250000000) := sin_encl2 _ (1649/2048) (iadd (7102857053/10000000000) (182883791/250000000) (imul_nn (3604342007/5000000000) (7209524679/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-105826961/10000000000) (105826961/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3519971579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (182883791/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1400285279/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (36797811/250000000) := imul_nn (1400285279/10000000000) (36797811/250000000) hp10 hc10 (by norm_num)
  have hi10 : (2917177/20000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1529494889/10000000000) := imul_nn (2917177/20000000) (1529494889/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2833633937/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3431737643/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (313078831/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (98638303/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3287749/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (6868771008928249693/204800000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2225843/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1095/512) (16717/1048576) (by norm_num) hx11
  have hc11r : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5243335887/10000000000) := cos_encl2 _ (1095/512) (isub (-1378206423/2500000000) (-5243335887/10000000000) (imul_py (-5378422543/10000000000) (-1344434759/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-134403149/10000000000) (134403149/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1703240173/2000000000) := sin_encl2 _ (1095/512) (iadd (8343637703/10000000000) (1703240173/2000000000) (imul_nn (21073459/25000000) (1053806871/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-85745897/10000000000) (85745897/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5243335887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1703240173/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1080321501/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-504219777/5000000000) := imul_px (-1080321501/10000000000) (-504219777/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1604713959/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (6675513/40000000) := imul_nn (1604713959/10000000000) (6675513/40000000) hp11 hs11 (by norm_num)
  have hS11 : (438328109/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2423298089/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (191779279/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16595383/62500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (774737/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (14236030196630083927/409600000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3536729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3437/1024) (17241/1048576) (by norm_num) hx12
  have hc12r : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2433425491/2500000000) := cos_encl2 _ (3437/1024) (isub (-4902566869/5000000000) (-2433425491/2500000000) (imul_py (-1954015637/2000000000) (-9768757517/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-35055553/10000000000) (35055553/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971104029/10000000000) := sin_encl2 _ (3437/1024) (iadd (-2292677319/10000000000) (-1971104029/10000000000) (imul_py (-2132034773/10000000000) (-85269863/400000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-80321273/5000000000) (80321273/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2433425491/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971104029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-181112287/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-881679173/5000000000) := imul_px (-181112287/1000000000) (-881679173/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-211742157/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-357085387/10000000000) := imul_px (-211742157/5000000000) (-357085387/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-28905217/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (659939743/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (373577119/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2298175893/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2934857/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (14694594868891771671/409600000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1177965/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (573/128) (4461/262144) (by norm_num) hx13
  have hc13r : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2170664883/10000000000) := cos_encl2 _ (573/128) (isub (-1250965103/5000000000) (-2170664883/10000000000) (imul_py (-23364667/100000000) (-2336128389/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-82731753/5000000000) (82731753/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9682047307/10000000000) := sin_encl2 _ (573/128) (iadd (-9762976197/10000000000) (-9682047307/10000000000) (imul_py (-9723215691/10000000000) (-9721807813/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-19880253/5000000000) (19880253/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2170664883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9682047307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-218832713/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-93045697/2500000000) := imul_px (-218832713/5000000000) (-93045697/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1707848253/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1660086453/10000000000) := imul_px (-1707848253/10000000000) (-1660086453/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-24773793/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (57551391/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-213539777/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3988059/62500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2790689/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (188989493017005491/5120000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5799951/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2823/512) (18447/1048576) (by norm_num) hx14
  have hc14r : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228278083/312500000) := cos_encl2 _ (2823/512) (isub (7058975909/10000000000) (228278083/312500000) (imul_nn (1795345387/2500000000) (7182493017/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-122405639/10000000000) (122405639/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3415212113/5000000000) := sin_encl2 _ (2823/512) (iadd (-1771053987/2500000000) (-3415212113/5000000000) (imul_py (-6957858441/10000000000) (-6956781733/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-126357507/10000000000) (126357507/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (228278083/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3415212113/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (575106427/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1215082427/10000000000) := imul_nn (575106427/5000000000) (1215082427/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1178374501/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-69560743/625000000) := imul_px (-1178374501/10000000000) (-69560743/625000000) hp14 hs14 (by norm_num)
  have hS14 : (327368497/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (751419691/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-695957139/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-29680153/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (665711/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (15514419602109181559/409600000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (224099/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (401/2048) (18787/1048576) (by norm_num) hx15
  have hc15r : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843779177/10000000000) := cos_encl2 _ (401/2048) (isub (9772490263/10000000000) (9843779177/10000000000) (imul_nn (1961469507/2000000000) (1961784381/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-4357159/1250000000) (4357159/1250000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2121264083/10000000000) := sin_encl2 _ (401/2048) (iadd (4423663/25000000) (2121264083/10000000000) (imul_nn (1945208509/10000000000) (972760387/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-175743309/10000000000) (175743309/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843779177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2121264083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (759297631/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1562383671/10000000000) := imul_nn (759297631/5000000000) (1562383671/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (2148171/78125000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (336682519/10000000000) := imul_nn (2148171/78125000) (336682519/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (67916633/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3065223053/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-111694839/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-138199929/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-49091463/500000000) (-67916633/1000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-781863873/500000000) (-966488517/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (2277892893/1000000000) (4687151013/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (615982221/1000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (20823611701/10000000000) := iadd (615982221/1000000000) (20823611701/10000000000) (iadd (-103869417/62500000) (-653035841/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15198999627/5000000000) (21456561371/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (43187477/10000000000) (89443133/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (6444513/15625000) (1010047557/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (24989988937/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (7749089389/2000000000) := isub (24989988937/10000000000) (7749089389/2000000000) (isub (15020113361/5000000000) (8573987053/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (87/128) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (23/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-25022551/500000000) (-474561019/10000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (3845897393/10000000000) (2356777633/5000000000) hT hi15 (by norm_num)
  have hY := iadd (3345446373/10000000000) (4238994247/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5310078281/2500000000) (10936685697/5000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-5392181/500000000) (-2148171/250000000) hM hi15 (by norm_num)
  have hYI := isub (5331559991/2500000000) (10990607507/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1101074219/5000000000) (-2124023437/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-981101074219/5000000000) (-979217177629/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (50265121459/10000000000) (21/4) hT h2s (by norm_num)
  have g1 := imul_py (-306571259593/10000000000) (-297406913283/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (2211391/16000000) (70703329/400000000) hwi hi15 (by norm_num)
  have hZ := iadd (-152594570109/5000000000) (-147819665029/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7633237529/10000000000) (8202514273/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-66063916213/10000000000) (-26925132079/5000000000) hw hi15 (by norm_num)
  have hZI := isub (61483501687/10000000000) (37133215243/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1172414931/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (17508447793/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14340956439/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (7123729561/2500000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1172414931/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14340956439/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (87/128) (11/16) (14) (665711/4194304) (1172414931/5000000000) (14340956439/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (1232762260624206399/128000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1760197/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3433/1024) (2501/524288) (by norm_num) hx2
  have hc2r : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9768232359/10000000000) := cos_encl2 _ (3433/1024) (isub (-4894160077/5000000000) (-9768232359/10000000000) (imul_py (-1955666377/2000000000) (-2444555157/2500000000) pt42.1 hd2.1 (by norm_num)) (imul_nx (-9988269/10000000000) (9988269/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25589813/125000000) := sin_encl2 _ (3433/1024) (iadd (-2140499607/10000000000) (-25589813/125000000) (imul_py (-523463559/2500000000) (-2093830411/10000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-46645371/10000000000) (46645371/10000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9768232359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-25589813/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-759731557/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6000040117/10000000000) := imul_px (-759731557/1250000000) (-6000040117/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-664549207/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1257463163/10000000000) := imul_px (-664549207/5000000000) (-1257463163/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (490268443/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3999959883/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-664549207/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1257463163/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (1953881955394576073/128000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2829387/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5541/2048) (7605/1048576) (by norm_num) hx3
  have hc3r : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033501447/10000000000) := cos_encl2 _ (5541/2048) (isub (-9095002023/10000000000) (-9033501447/10000000000) (imul_py (-1133046367/1250000000) (-4532066267/5000000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-30631087/10000000000) (30631087/10000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (34313197/80000000) := sin_encl2 _ (5541/2048) (iadd (4157556341/10000000000) (34313197/80000000) (imul_nn (4223297443/10000000000) (4223408523/10000000000) pt45.2 hd3.1 (by norm_num)) (imul_nx (-32870551/5000000000) (32870551/5000000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033501447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34313197/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4273484061/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1043085957/2500000000) := imul_px (-4273484061/10000000000) (-1043085957/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1920269193/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1007675013/5000000000) := imul_nn (1920269193/10000000000) (1007675013/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-351336517/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-34476789/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (591170779/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (757886863/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (2465524521250066803/128000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216079/524288) (225777/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (863/2048) (4849/524288) (by norm_num) hx4
  have hc4r : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2290763971/2500000000) := cos_encl2 _ (863/2048) (isub (9087006103/10000000000) (2290763971/2500000000) (imul_nn (2281208963/2500000000) (1825045227/2000000000) pt48.1 hd4.1 (by norm_num)) (imul_px (-37829749/10000000000) (37829749/10000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4174659367/10000000000) := sin_encl2 _ (863/2048) (iadd (4005690857/10000000000) (4174659367/10000000000) (imul_nn (2045043821/5000000000) (2045131291/5000000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-16879357/2000000000) (16879357/2000000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2290763971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4174659367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3428445293/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (706568523/2000000000) := imul_nn (3428445293/10000000000) (706568523/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (302262193/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (402387989/2500000000) := imul_nn (302262193/2000000000) (402387989/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (384638597/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (336045867/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (131405109/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2367438819/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (5724770654524775019/256000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841731/524288) (1852861/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (451/128) (5565/524288) (by norm_num) hx5
  have hc5r : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9239712139/10000000000) := cos_encl2 _ (451/128) (isub (-1164917549/1250000000) (-9239712139/10000000000) (imul_py (-2319946911/2500000000) (-9279264887/10000000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-9888187/2500000000) (9888187/2500000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90690539/250000000) := sin_encl2 _ (451/128) (iadd (-1912415071/5000000000) (-90690539/250000000) (imul_py (-3726330809/10000000000) (-3726120893/10000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-98499333/10000000000) (98499333/10000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9239712139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-90690539/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1541038663/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-46560217/156250000) := imul_px (-1541038663/5000000000) (-46560217/156250000) hp5 hc5 (by norm_num)
  have hi5 : (-632470849/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1169926297/10000000000) := imul_px (-632470849/5000000000) (-1169926297/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-99371/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (190302391/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (418770023/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (598756261/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (6373288432040869397/256000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6364973/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12407/2048) (12589/1048576) (by norm_num) hx6
  have hc6r : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774557977/10000000000) := cos_encl2 _ (12407/2048) (isub (1944053067/2000000000) (9774557977/10000000000) (imul_nn (2436765099/2500000000) (2436940729/2500000000) pt54.1 hd6.1 (by norm_num)) (imul_nx (-26795061/10000000000) (26795061/10000000000) pt54.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057325637/5000000000) := sin_encl2 _ (12407/2048) (iadd (-1174435813/5000000000) (-1057325637/5000000000) (imul_py (-3570947/16000000) (-89267241/400000000) pt54.2 hd6.1 (by norm_num)) (imul_px (-117029751/10000000000) (117029751/10000000000) pt54.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9774557977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057325637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (689414283/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2851795591/10000000000) := imul_nn (689414283/2500000000) (2851795591/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-68529971/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-599930451/10000000000) := imul_px (-68529971/1000000000) (-599930451/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1376344291/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3232400373/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9515021/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (597582071/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (6921602400186426103/256000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (249631/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3927/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-818939583/2500000000) := cos_encl2 _ (3927/2048) (isub (-879894729/2500000000) (-818939583/2500000000) (imul_py (-424726377/1250000000) (-424690779/1250000000) pt57.1 hd7.1 (by norm_num)) (imul_px (-1217679/100000000) (1217679/100000000) pt57.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9449037211/10000000000) := sin_encl2 _ (3927/2048) (iadd (468013273/500000000) (9449037211/10000000000) (imul_nn (23510643/25000000) (9405045471/10000000000) pt57.2 hd7.1 (by norm_num)) (imul_nx (-2199587/500000000) (2199587/500000000) pt57.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-818939583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9449037211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-461802269/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-41693851/500000000) := imul_px (-461802269/5000000000) (-41693851/500000000) hp7 hc7 (by norm_num)
  have hi7 : (595687279/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2479607321/10000000000) := imul_nn (595687279/2500000000) (2479607321/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (457271011/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2398523353/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (633747363/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (192324337/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (7396573563751850857/256000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3971723/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7729/2048) (14475/1048576) (by norm_num) hx8
  have hc8r : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3992075441/5000000000) := cos_encl2 _ (7729/2048) (isub (-4074047869/5000000000) (-3992075441/5000000000) (imul_py (-2016626901/2500000000) (-1008217377/1250000000) pt60.1 hd8.1 (by norm_num)) (imul_nx (-40794067/5000000000) (40794067/5000000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899183557/5000000000) := sin_encl2 _ (7729/2048) (iadd (-6021637427/10000000000) (-2899183557/5000000000) (imul_py (-5910283841/10000000000) (-59097207/100000000) pt60.2 hd8.1 (by norm_num)) (imul_nx (-55676793/5000000000) (55676793/5000000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3992075441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899183557/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1950662129/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1850305167/10000000000) := imul_px (-1950662129/10000000000) (-1850305167/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1441585919/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-671877873/5000000000) := imul_px (-1441585919/10000000000) (-671877873/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-24315617/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (274109093/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1093403533/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (866716823/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (1953881955395401297/64000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658775/1048576) (5689193/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5541/1024) (15209/1048576) (by norm_num) hx9
  have hc9r : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6543617401/10000000000) := cos_encl2 _ (5541/1024) (isub (6320834143/10000000000) (6543617401/10000000000) (imul_nn (6431887453/10000000000) (6432564091/10000000000) pt63.1 hd9.1 (by norm_num)) (imul_nx (-11105331/1000000000) (11105331/1000000000) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512480443/2000000000) := sin_encl2 _ (5541/1024) (iadd (-1549961797/2000000000) (-1512480443/2000000000) (imul_py (-1914127073/2500000000) (-1913925727/2500000000) pt63.2 hd9.1 (by norm_num)) (imul_px (-93300693/10000000000) (93300693/10000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6543617401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512480443/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1348411307/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (90293503/625000000) := imul_nn (1348411307/10000000000) (90293503/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-68439933/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1613272619/10000000000) := imul_px (-68439933/400000000) (-1613272619/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (613416611/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (996457117/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-77199349/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (120161027/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (819029517577649227/25600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (318839/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (607/1024) (8055/524288) (by norm_num) hx10
  have hc10r : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189887933/5000000000) := cos_encl2 _ (607/1024) (isub (2051783581/2500000000) (4189887933/5000000000) (imul_nn (4146482831/5000000000) (518371533/625000000) pt66.1 hd10.1 (by norm_num)) (imul_px (-42915669/5000000000) (42915669/5000000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5714060043/10000000000) := sin_encl2 _ (607/1024) (iadd (2729274729/5000000000) (5714060043/10000000000) (imul_nn (2792987539/5000000000) (5586634423/10000000000) pt66.2 hd10.1 (by norm_num)) (imul_px (-6371281/500000000) (6371281/500000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189887933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5714060043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1625796381/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (860404649/5000000000) := imul_nn (1625796381/10000000000) (860404649/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (540657043/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1173397453/10000000000) := imul_nn (540657043/5000000000) (1173397453/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2852629603/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (928430883/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (231859647/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16169481/125000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp69 rp70 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (4264656742670236369/128000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994011/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3927/2048) (16613/1048576) (by norm_num) hx11
  have hc11r : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12993507/40000000) := cos_encl2 _ (3927/2048) (isub (-3546818833/10000000000) (-12993507/40000000) (imul_py (-424726377/1250000000) (-3397384567/10000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-149007817/10000000000) (149007817/10000000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9458878321/10000000000) := sin_encl2 _ (3927/2048) (iadd (374001289/400000000) (9458878321/10000000000) (imul_nn (376154603/400000000) (9405045471/10000000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-1076657/200000000) (1076657/200000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-12993507/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9458878321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-682153123/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-30088939/500000000) := imul_px (-682153123/10000000000) (-30088939/500000000) hp11 hc11 (by norm_num)
  have hi11 : (346428473/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1819208617/10000000000) := imul_nn (346428473/2000000000) (1819208617/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (6782739/31250000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (194496547/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2195861659/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3112767097/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp72 rp73 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (8838812953292583091/256000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630773/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1601/512) (8651/524288) (by norm_num) hx12
  have hc12r : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9995151751/10000000000) := cos_encl2 _ (1601/512) (isub (-10001343947/10000000000) (-9995151751/10000000000) (imul_py (-9998928441/10000000000) (-9997567257/10000000000) pt71.1 hd12.1 (by norm_num)) (imul_px (-1207753/5000000000) (1207753/5000000000) pt71.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (155688553/5000000000) := sin_encl2 _ (1601/512) (iadd (-9308461/5000000000) (155688553/5000000000) (imul_nn (146370127/10000000000) (146390057/10000000000) pt71.2 hd12.1 (by norm_num)) (imul_nx (-164987049/10000000000) (164987049/10000000000) pt71.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9995151751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (155688553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-905923687/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-870882737/5000000000) := imul_px (-905923687/5000000000) (-870882737/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-3372649/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (56409199/10000000000) := imul_px (-3372649/10000000000) (56409199/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (179314553/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (685089639/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (219248901/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (396147037/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp75 rp76 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (9123524864487350643/256000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1106989/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8683/2048) (4435/262144) (by norm_num) hx13
  have hc13r : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100281129/2500000000) := cos_encl2 _ (8683/2048) (isub (-2351522137/5000000000) (-1100281129/2500000000) (imul_py (-4552410149/10000000000) (-4551758641/10000000000) pt74.1 hd13.1 (by norm_num)) (imul_nx (-1205073/80000000) (1205073/80000000) pt74.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8825389753/10000000000) := sin_encl2 _ (8683/2048) (iadd (-4490350497/5000000000) (-8825389753/10000000000) (imul_py (-1112960311/1250000000) (-8902408259/10000000000) pt74.2 hd13.1 (by norm_num)) (imul_nx (-38509253/5000000000) (38509253/5000000000) pt74.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1100281129/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8825389753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-806386647/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-724972899/10000000000) := imul_px (-806386647/10000000000) (-724972899/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-769918051/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-726878821/5000000000) := imul_px (-769918051/5000000000) (-726878821/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-447757541/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (645206379/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (163163227/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (857709327/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-100813497/5000000000) (17490529/1250000000) hM hS13 (by norm_num)
  have e2 := imul_nn (362732249/400000000) (11928776739/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-10483026411/10000000000) (-9424647687/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-80817359/500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (14572830023/10000000000) := iadd (-80817359/500000000) (14572830023/10000000000) (iadd (8866679231/10000000000) (2399747771/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-31136421/50000000) (1794669267/2000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-53606833/1000000000) (-48439083/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (-10008934663/5000000000) (-9449424673/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (6432660739/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (29527283991/10000000000) := isub (6432660739/5000000000) (29527283991/10000000000) (isub (-1508381967/2500000000) (1901882933/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (215226329/10000000000) (62998957/2500000000) hM hr13 (by norm_num)
  have u2 := imul_px (-21415601413/10000000000) (-10099640493/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-5300093771/2500000000) (-9973642579/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11214995541/10000000000) (-50365793/50000000) hT hr13 (by norm_num)
  have v2 := imul_nx (431584299/10000000000) (240599391/5000000000) hM hi13 (by norm_num)
  have hYI := isub (-11696194323/10000000000) (-10504742899/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-121027661711/625000000) (-1932621002197/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (52104492187/10000000000) (56500091553/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (140109785063/10000000000) (31230428903/2000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-4350044037/5000000000) (-7574730369/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (131409696989/10000000000) (74288707073/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4556091939/10000000000) (-151097379/400000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (280956255103/10000000000) (5963608411/200000000) hw hi13 (by norm_num)
  have hZI := isub (-302736512489/10000000000) (-142366844789/5000000000) g3 g4 (by norm_num)
  have hPR2 : (9199665251/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (26125436887/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16177074257/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (6710033039/2000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9199665251/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16177074257/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (11/16) (45/64) (28483/2048) (2876631/16777216) (9199665251/10000000000) (16177074257/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (9871455571931197881/1024000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3519659/1048576) (3529557/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1721/512) (4949/1048576) (by norm_num) hx2
  have hc2r : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1949831011/2000000000) := cos_encl2 _ (1721/512) (isub (-4884919553/5000000000) (-1949831011/2000000000) (imul_py (-1219943929/1250000000) (-9759442729/10000000000) pt77.1 hd2.1 (by norm_num)) (imul_nx (-5143837/5000000000) (5143837/5000000000) pt77.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2133627859/10000000000) := sin_encl2 _ (1721/512) (iadd (-556444279/2500000000) (-2133627859/10000000000) (imul_py (-2179714627/10000000000) (-544922587/2500000000) pt77.2 hd2.1 (by norm_num)) (imul_nx (-46062489/10000000000) (46062489/10000000000) pt77.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1949831011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2133627859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1516594259/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-748540259/1250000000) := imul_px (-1516594259/2500000000) (-748540259/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-691024849/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-131055981/1000000000) := imul_px (-691024849/5000000000) (-131055981/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (983405741/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (501459741/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-691024849/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-131055981/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (15645886909053615487/1024000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (177787/65536) (178757/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5571/2048) (485/65536) (by norm_num) hx3
  have hc3r : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-36378973/40000000) := cos_encl2 _ (5571/2048) (isub (-4577766007/5000000000) (-36378973/40000000) (imul_py (-365010503/400000000) (-9125012689/10000000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-30269439/10000000000) (30269439/10000000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1039428227/2500000000) := sin_encl2 _ (5571/2048) (iadd (2011268829/5000000000) (1039428227/2500000000) (imul_nn (25562933/62500000) (2045090643/5000000000) pt78.2 hd3.1 (by norm_num)) (imul_nx (-33765811/5000000000) (33765811/5000000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-36378973/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1039428227/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4301925391/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2100314927/5000000000) := imul_px (-4301925391/10000000000) (-2100314927/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1857907509/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (122099477/625000000) := imul_nn (1857907509/10000000000) (122099477/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-368302427/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-94475963/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (475857811/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (321515911/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (19742911143875640357/1024000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (225773/524288) (235539/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (901/2048) (4883/524288) (by norm_num) hx4
  have hc4r : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9087431481/10000000000) := cos_encl2 _ (901/2048) (isub (1801541697/2000000000) (9087431481/10000000000) (imul_nn (361894951/400000000) (9047766191/10000000000) pt79.1 hd4.1 (by norm_num)) (imul_px (-3966529/1000000000) (3966529/1000000000) pt79.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4343131641/10000000000) := sin_encl2 _ (901/2048) (iadd (4174412677/10000000000) (4343131641/10000000000) (imul_nn (2129339901/5000000000) (1064716129/2500000000) pt79.2 hd4.1 (by norm_num)) (imul_px (-674137/80000000) (674137/80000000) pt79.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9087431481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4343131641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1699263509/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (109490169/312500000) := imul_nn (1699263509/5000000000) (109490169/312500000) hp4 hc4 (by norm_num)
  have hi4 : (1574968183/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1674506927/10000000000) := imul_nn (1574968183/10000000000) (1674506927/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3030224591/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1657366741/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1025412997/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2317538749/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (45841620059833895661/2048000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705245/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7259/2048) (11363/1048576) (by norm_num) hx5
  have hc5r : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4578243191/5000000000) := cos_encl2 _ (7259/2048) (isub (-4620996373/5000000000) (-4578243191/5000000000) (imul_py (-2299877411/2500000000) (-2299742371/2500000000) pt80.1 hd5.1 (by norm_num)) (imul_nx (-21241551/5000000000) (21241551/5000000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3820412859/10000000000) := sin_encl2 _ (7259/2048) (iadd (-4020025883/10000000000) (-3820412859/10000000000) (imul_py (-784066893/2000000000) (-3920104277/10000000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-49845709/5000000000) (49845709/5000000000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4578243191/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3820412859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3056497037/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2953013161/10000000000) := imul_px (-3056497037/10000000000) (-2953013161/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1329496521/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-616051233/5000000000) := imul_px (-1329496521/10000000000) (-616051233/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-13136223/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (361720321/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (721329473/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1085436283/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (51034684961996087443/2048000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1597339/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12455/2048) (3099/262144) (by norm_num) hx6
  have hc6r : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9821066177/10000000000) := cos_encl2 _ (12455/2048) (isub (9773028691/10000000000) (9821066177/10000000000) (imul_nn (1224588141/1250000000) (489869487/500000000) pt81.1 hd6.1 (by norm_num)) (imul_nx (-23676437/10000000000) (23676437/10000000000) pt81.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-94341221/500000000) := sin_encl2 _ (12455/2048) (iadd (-1059304447/5000000000) (-94341221/500000000) (imul_py (-250348329/1250000000) (-1001323341/5000000000) pt81.2 hd6.1 (by norm_num)) (imul_px (-57911131/5000000000) (57911131/5000000000) pt81.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9821066177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-94341221/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2772626193/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2865364683/10000000000) := imul_nn (2772626193/10000000000) (2865364683/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-618118949/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-267647777/5000000000) := imul_px (-618118949/10000000000) (-267647777/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2746353747/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (806771251/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (25802631/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (550140729/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (55425358775515877057/2048000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2051329/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (995/512) (13569/1048576) (by norm_num) hx7
  have hc7r : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1759603513/5000000000) := cos_encl2 _ (995/512) (isub (-752113007/2000000000) (-1759603513/5000000000) (imul_py (-227502401/625000000) (-727946729/2000000000) pt82.1 hd7.1 (by norm_num)) (imul_px (-120526619/10000000000) (120526619/10000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2340269511/2500000000) := sin_encl2 _ (995/512) (iadd (1853218211/2000000000) (2340269511/2500000000) (imul_nn (9313194633/10000000000) (4656987233/5000000000) pt82.2 hd7.1 (by norm_num)) (imul_nx (-23551789/5000000000) (23551789/5000000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1759603513/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2340269511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-493421943/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-447924659/5000000000) := imul_px (-493421943/5000000000) (-447924659/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (29484701/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2456525161/10000000000) := imul_nn (29484701/125000000) (2456525161/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1759509861/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1165617843/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (615496651/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (300666589/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (59228733431640137183/2048000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (4000321/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7785/2048) (14401/1048576) (by norm_num) hx8
  have hc8r : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7816988223/10000000000) := cos_encl2 _ (7785/2048) (isub (-7986072593/10000000000) (-7816988223/10000000000) (imul_py (-7901903021/10000000000) (-1580231559/2000000000) pt83.1 hd8.1 (by norm_num)) (imul_nx (-21042393/2500000000) (21042393/2500000000) pt83.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-601951391/1000000000) := sin_encl2 _ (7785/2048) (iadd (-311856961/500000000) (-601951391/1000000000) (imul_py (-6128615559/10000000000) (-6128037571/10000000000) pt83.2 hd8.1 (by norm_num)) (imul_nx (-108523661/10000000000) (108523661/10000000000) pt83.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7816988223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-601951391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-477968407/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1811565677/10000000000) := imul_px (-477968407/2500000000) (-1811565677/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-74658863/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1395005913/10000000000) := imul_px (-74658863/500000000) (-1395005913/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-152363767/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (519670009/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7568823/78125000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1611659977/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (15645886909060223543/512000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (355551/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (11141/2048) (961/65536) (by norm_num) hx9
  have hc9r : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (270397873/400000000) := cos_encl2 _ (11141/2048) (isub (102190837/156250000) (270397873/400000000) (imul_nn (1329944539/2000000000) (3325218849/5000000000) pt84.1 hd9.1 (by norm_num)) (imul_nx (-109509127/10000000000) (109509127/10000000000) pt84.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369720911/10000000000) := sin_encl2 _ (11141/2048) (iadd (-1513112763/2000000000) (-7369720911/10000000000) (imul_py (-933505477/1250000000) (-746724091/1000000000) pt84.2 hd9.1 (by norm_num)) (imul_px (-97519999/10000000000) (97519999/10000000000) pt84.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (270397873/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369720911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (279042219/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1492457133/10000000000) := imul_nn (279042219/2000000000) (1492457133/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-104395049/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-157216829/1000000000) := imul_px (-104395049/625000000) (-157216829/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (38838979/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1006063571/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-8768893/125000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (39491687/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (6558453120372275213/204800000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (637289/1048576) (669335/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (319/512) (16023/1048576) (by norm_num) hx10
  have hc10r : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1026276037/1250000000) := cos_encl2 _ (319/512) (isub (8030930373/10000000000) (1026276037/1250000000) (imul_nn (8120095267/10000000000) (4060521701/5000000000) pt85.1 hd10.1 (by norm_num)) (imul_px (-44582447/5000000000) (44582447/5000000000) pt85.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5959217877/10000000000) := sin_encl2 _ (319/512) (iadd (5710345783/10000000000) (5959217877/10000000000) (imul_nn (5834441203/10000000000) (5835122457/10000000000) pt85.2 hd10.1 (by norm_num)) (imul_px (-6204771/500000000) (6204771/500000000) pt85.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1026276037/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5959217877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1590891171/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (842994073/5000000000) := imul_nn (1590891171/10000000000) (842994073/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (226238761/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1223741267/10000000000) := imul_nn (226238761/2000000000) (1223741267/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2833738499/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (462264411/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (85936473/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (631616477/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp69 rp70 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (34149625527544656311/1024000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1030291/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (499/256) (8339/524288) (by norm_num) hx11
  have hc11r : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3546281831/10000000000) := cos_encl2 _ (499/256) (isub (-480293777/1250000000) (-3546281831/10000000000) (imul_py (-3694549687/10000000000) (-92352059/250000000) pt86.1 hd11.1 (by norm_num)) (imul_px (-147800529/10000000000) (147800529/10000000000) pt86.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9351249571/10000000000) := sin_encl2 _ (499/256) (iadd (4616273861/5000000000) (9351249571/10000000000) (imul_nn (464565547/500000000) (9292486353/10000000000) pt86.2 hd11.1 (by norm_num)) (imul_nx (-29381609/5000000000) (29381609/5000000000) pt86.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3546281831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9351249571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-738992129/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-328483627/5000000000) := imul_px (-738992129/10000000000) (-328483627/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (855188873/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (899254289/5000000000) := imul_nn (855188873/5000000000) (899254289/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (209474637/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1520574017/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2140060111/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (765435383/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp72 rp73 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (70777596105884915429/2048000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3295803/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6471/2048) (17349/1048576) (by norm_num) hx12
  have hc12r : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1249250937/1250000000) := cos_encl2 _ (6471/2048) (isub (-625084807/625000000) (-1249250937/1250000000) (imul_py (-499918323/500000000) (-2499249487/2500000000) pt87.1 hd12.1 (by norm_num)) (imul_nx (-747613/2500000000) (747613/2500000000) pt87.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95579/62500000) := sin_encl2 _ (6471/2048) (iadd (-8654231/250000000) (-95579/62500000) (imul_py (-18074331/1000000000) (-18071857/1000000000) pt87.2 hd12.1 (by norm_num)) (imul_nx (-16542593/1000000000) (16542593/1000000000) pt87.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1249250937/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-95579/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1811849723/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-69662643/400000000) := imul_px (-1811849723/10000000000) (-69662643/400000000) hp12 hc12 (by norm_num)
  have hi12 : (-12542431/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2664911/10000000000) := imul_px (-12542431/2000000000) (-2664911/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (282896647/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1299581959/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (519336989/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3059076621/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp75 rp76 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (73057452548550241317/2048000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2231577/524288) (2249447/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (547/128) (8935/524288) (by norm_num) hx13
  have hc13r : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4095023397/10000000000) := cos_encl2 _ (547/128) (isub (-2202085533/5000000000) (-4095023397/10000000000) (imul_py (-4249905813/10000000000) (-84985773/200000000) pt88.1 hd13.1 (by norm_num)) (imul_nx (-154265253/10000000000) (154265253/10000000000) pt88.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4489117817/5000000000) := sin_encl2 _ (547/128) (iadd (-2281101323/2500000000) (-4489117817/5000000000) (imul_py (-9051977717/10000000000) (-9050663209/10000000000) pt88.2 hd13.1 (by norm_num)) (imul_nx (-2897103/400000000) (2897103/400000000) pt88.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4095023397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4489117817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-755141677/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-134910111/2000000000) := imul_px (-755141677/10000000000) (-134910111/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1564475723/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1478935099/10000000000) := imul_px (-1564475723/10000000000) (-1478935099/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-47224503/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (156257851/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (512872233/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (790070761/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp90 rp91 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (939603373992558457/25600000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5544079/1048576) (5580657/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (679/128) (18289/1048576) (by norm_num) hx14
  have hc14r : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1145480403/2000000000) := cos_encl2 _ (679/128) (isub (5437138517/10000000000) (1145480403/2000000000) (imul_nn (5581845681/10000000000) (5582694851/10000000000) pt89.1 hd14.1 (by norm_num)) (imul_nx (-36176791/2500000000) (36176791/2500000000) pt89.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049490711/2500000000) := sin_encl2 _ (679/128) (iadd (-8393968751/10000000000) (-2049490711/2500000000) (imul_py (-1659319357/2000000000) (-829533481/1000000000) pt89.2 hd14.1 (by norm_num)) (imul_px (-48685983/5000000000) (48685983/5000000000) pt89.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1145480403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049490711/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (850156003/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (933243513/10000000000) := imul_nn (850156003/10000000000) (933243513/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1367743501/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1281841047/10000000000) := imul_px (-1367743501/10000000000) (-1281841047/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (377910973/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1558274917/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-213717817/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (11932019/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-30435057/625000000) (-350601/31250000) hM hS14 (by norm_num)
  have e2 := imul_px (-11900576099/10000000000) (4152610617/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (5951092021/5000000000) (6532704591/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-485352969/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (17105827479/10000000000) := iadd (-485352969/10000000000) (17105827479/10000000000) (iadd (-12387537011/10000000000) (4040418297/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (164246189/312500000) (10846293429/5000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-93218899/10000000000) (33393409/1250000000) hM hI14 (by norm_num)
  have f3 := icmul (-9574204507/5000000000) (-8972887329/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (11467252717/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (40934214771/10000000000) := isub (11467252717/5000000000) (40934214771/10000000000) (isub (623591347/1250000000) (21785805757/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-145819299/5000000000) (-252390063/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-9520109183/5000000000) (-4456869939/2500000000) hT hi14 (by norm_num)
  have hY := iadd (-4832964241/2500000000) (-18079869819/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5911863631/5000000000) (6495794081/5000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (148651/3906250) (85483969/2000000000) hM hi14 (by norm_num)
  have hYI := isub (11396307417/10000000000) (6305520801/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1940111398697/10000000000) (-15490290699/80000000) hm hsq (by norm_num)
  have hwi := imul_nn (6519241333/1250000000) (56553649903/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-90529818867/5000000000) (-41153636331/2500000000) hw hr14 (by norm_num)
  have g2 := imul_px (-966886089/1250000000) (-1671326227/2500000000) hwi hi14 (by norm_num)
  have hZ := iadd (-94397363223/5000000000) (-21412481279/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4433897723/10000000000) (5277832691/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (248201130599/10000000000) (265357475679/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-65230894489/2500000000) (-60730824477/2500000000) g3 g4 (by norm_num)
  have hPR2 : (3715401903/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (6438028499/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (15075868097/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (8447522263/2500000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3715401903/5000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (15075868097/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (11/16) (45/64) (14255/1024) (683435/4194304) (3715401903/5000000000) (15075868097/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp93 rp94 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (1232762260624206399/128000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1764805/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6875/2048) (4805/524288) (by norm_num) hx2
  have hc2r : (-9788619401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1949808461/2000000000) := cos_encl2 _ (6875/2048) (isub (-9788619401/10000000000) (-1949808461/2000000000) (imul_py (-2442258997/2500000000) (-4884312859/5000000000) pt92.1 hd2.1 (by norm_num)) (imul_nx (-19583413/10000000000) (19583413/10000000000) pt92.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-89053457/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023591981/5000000000) := sin_encl2 _ (6875/2048) (iadd (-89053457/400000000) (-1023591981/5000000000) (imul_py (-267100633/1250000000) (-2136715323/10000000000) pt92.2 hd2.1 (by norm_num)) (imul_nx (-89531361/10000000000) (89531361/10000000000) pt92.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9788619401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1949808461/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-89053457/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1023591981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-240502623/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5923747377/10000000000) := imul_px (-240502623/400000000) (-5923747377/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-683752897/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1243917119/10000000000) := imul_px (-683752897/5000000000) (-1243917119/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (159497377/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4076252623/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-683752897/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1243917119/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp96 rp97 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (1953881955394576073/128000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (714985/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1389/512) (3817/262144) (by norm_num) hx3
  have hc3r : (-1144448521/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033569097/10000000000) := cos_encl2 _ (1389/512) (isub (-1144448521/1250000000) (-9033569097/10000000000) (imul_py (-9095060703/10000000000) (-4547048281/5000000000) pt95.1 hd3.1 (by norm_num)) (imul_px (-12105493/2000000000) (12105493/2000000000) pt95.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1006008823/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4289336847/10000000000) := sin_encl2 _ (1389/512) (iadd (1006008823/2500000000) (4289336847/10000000000) (imul_nn (2078232869/5000000000) (4156906401/10000000000) pt95.2 hd3.1 (by norm_num)) (imul_nx (-66215223/5000000000) (66215223/5000000000) pt95.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1144448521/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033569097/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1006008823/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4289336847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4228735299/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4101364177/10000000000) := imul_px (-4228735299/10000000000) (-4101364177/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (456741793/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (990568263/5000000000) := imul_nn (456741793/2500000000) (990568263/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-120650437/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-12555777/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (229730689/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (737219407/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp99 rp100 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (2465524521250066803/128000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (235393/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (441/1024) (9601/524288) (by norm_num) hx4
  have hc4r : (900891379/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832667401/2000000000) := cos_encl2 _ (441/1024) (isub (900891379/1000000000) (1832667401/2000000000) (imul_nn (70979403/78125000) (9086887211/10000000000) pt98.1 hd4.1 (by norm_num)) (imul_px (-38224897/5000000000) (38224897/5000000000) pt98.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2003820003/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4341146413/10000000000) := sin_encl2 _ (441/1024) (iadd (2003820003/5000000000) (4341146413/10000000000) (imul_nn (4174043213/10000000000) (2087371603/5000000000) pt98.2 hd4.1 (by norm_num)) (imul_px (-166403207/10000000000) (166403207/10000000000) pt98.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (900891379/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832667401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2003820003/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4341146413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (831537087/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (691449397/2000000000) := imul_nn (831537087/2500000000) (691449397/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (739823107/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (163787661/1000000000) := imul_nn (739823107/5000000000) (163787661/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (1542423737/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3432135431/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (242388449/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2375096017/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp102 rp103 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (5724770654524775019/256000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841733/524288) (1864123/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3619/1024) (11195/524288) (by norm_num) hx5
  have hc5r : (-9320915457/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-572214149/625000000) := cos_encl2 _ (3619/1024) (isub (-9320915457/10000000000) (-572214149/625000000) (imul_py (-1154903007/1250000000) (-1847423557/2000000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-81691401/10000000000) (81691401/10000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2011541061/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-113363873/312500000) := sin_encl2 _ (3619/1024) (iadd (-2011541061/5000000000) (-113363873/312500000) (imul_py (-1912899557/5000000000) (-119528967/312500000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-3082547/156250000) (3082547/156250000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9320915457/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-572214149/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2011541061/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-113363873/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-751511287/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2879344799/10000000000) := imul_px (-751511287/2500000000) (-2879344799/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-162183191/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1140879437/10000000000) := imul_px (-162183191/1250000000) (-1140879437/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (39401163/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (69098829/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (40102629/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (61710829/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (6373288432040869397/256000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6389549/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12431/2048) (24877/1048576) (by norm_num) hx6
  have hc6r : (4860130573/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4911741593/5000000000) := cos_encl2 _ (12431/2048) (isub (4860130573/5000000000) (4911741593/5000000000) (imul_nn (1221312117/1250000000) (2443311849/2500000000) pt104.1 hd6.1 (by norm_num)) (imul_nx (-5023579/1000000000) (5023579/1000000000) pt104.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2349325601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1884997779/10000000000) := sin_encl2 _ (12431/2048) (iadd (-2349325601/10000000000) (-1884997779/10000000000) (imul_py (-1058729823/5000000000) (-1058431867/5000000000) pt104.2 hd6.1 (by norm_num)) (imul_px (-46373191/2000000000) (46373191/2000000000) pt104.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860130573/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4911741593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2349325601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1884997779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2681522893/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1393471577/5000000000) := imul_nn (2681522893/10000000000) (1393471577/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-66650869/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-520013261/10000000000) := imul_px (-66650869/1000000000) (-520013261/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2760325219/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1669866893/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-12433313/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (714203319/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp108 rp109 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (6921602400186426103/256000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1997291/1048576) (2051605/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1977/1024) (27157/1048576) (by norm_num) hx7
  have hc7r : (-1881951903/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65558481/200000000) := cos_encl2 _ (1977/1024) (isub (-1881951903/5000000000) (-65558481/200000000) (imul_py (-704300889/2000000000) (-3520323411/10000000000) pt107.1 hd7.1 (by norm_num)) (imul_px (-242399361/10000000000) (242399361/10000000000) pt107.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4632545967/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4725318649/5000000000) := sin_encl2 _ (1977/1024) (iadd (4632545967/5000000000) (4725318649/5000000000) (imul_nn (1169536893/1250000000) (1169929261/1250000000) pt107.2 hd7.1 (by norm_num)) (imul_nx (-9120321/1000000000) (9120321/1000000000) pt107.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1881951903/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-65558481/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4632545967/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4725318649/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-239535113/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-809439483/10000000000) := imul_px (-239535113/2500000000) (-809439483/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2287890479/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (601439247/2500000000) := imul_nn (2287890479/10000000000) (601439247/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1802184767/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2530294303/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2263023853/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3119960307/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp111 rp112 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (7396573563751850857/256000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (4000395/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7757/2048) (28811/1048576) (by norm_num) hx8
  have hc8r : (-1630071861/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7816529733/10000000000) := cos_encl2 _ (7757/2048) (isub (-1630071861/2000000000) (-7816529733/10000000000) (imul_py (-319398063/400000000) (-7981937463/10000000000) pt110.1 hd8.1 (by norm_num)) (imul_nx (-16540773/1000000000) (16540773/1000000000) pt110.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6239409333/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22649777/39062500) := sin_encl2 _ (7757/2048) (iadd (-6239409333/10000000000) (-22649777/39062500) (imul_py (-3010006161/5000000000) (-6017739923/10000000000) pt110.2 hd8.1 (by norm_num)) (imul_nx (-219397011/10000000000) (219397011/10000000000) pt110.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1630071861/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7816529733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6239409333/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-22649777/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-377765189/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-350709667/2000000000) := imul_px (-377765189/2000000000) (-350709667/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1445967937/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-325197847/2500000000) := imul_px (-1445967937/10000000000) (-325197847/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-43320589/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (48546623/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (204263979/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1819168919/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp114 rp115 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (1953881955395401297/64000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658809/1048576) (5719879/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1389/256) (30535/1048576) (by norm_num) hx9
  have hc9r : (632105799/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1691054753/2500000000) := cos_encl2 _ (1389/256) (isub (632105799/1000000000) (1691054753/2500000000) (imul_nn (3270625583/5000000000) (1636006459/2500000000) pt113.1 hd9.1 (by norm_num)) (imul_nx (-27524147/1250000000) (27524147/1250000000) pt113.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7752028157/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-36838461/50000000) := sin_encl2 _ (1389/256) (iadd (-7752028157/10000000000) (-36838461/50000000) (imul_py (-756146321/1000000000) (-7558257147/10000000000) pt113.2 hd9.1 (by norm_num)) (imul_px (-190564947/10000000000) (190564947/10000000000) pt113.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (632105799/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1691054753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7752028157/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-36838461/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (651474843/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1442999759/10000000000) := imul_nn (651474843/5000000000) (1442999759/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-826863733/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-75934537/500000000) := imul_px (-826863733/5000000000) (-75934537/500000000) hp9 hs9 (by norm_num)
  have hS9 : (304077127/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2219745727/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-16733431/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (300478179/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp117 rp118 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (819029517577649227/25600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (334711/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1245/2048) (15991/524288) (by norm_num) hx10
  have hc10r : (8030412151/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1047829801/1250000000) := cos_encl2 _ (1245/2048) (isub (8030412151/10000000000) (1047829801/1250000000) (imul_nn (8204616253/10000000000) (4104217153/5000000000) pt116.1 hd10.1 (by norm_num)) (imul_px (-87102051/5000000000) (87102051/5000000000) pt116.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729257731/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (596189337/1000000000) := sin_encl2 _ (1245/2048) (iadd (2729257731/5000000000) (596189337/1000000000) (imul_nn (5708876091/10000000000) (5711532741/10000000000) pt116.2 hd10.1 (by norm_num)) (imul_px (-250360629/10000000000) (250360629/10000000000) pt116.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8030412151/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047829801/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729257731/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (596189337/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (767286501/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1660565449/10000000000) := imul_nn (767286501/5000000000) (1660565449/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (521547979/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (295256507/2500000000) := imul_nn (521547979/5000000000) (295256507/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (275088151/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (485038897/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (25803051/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1481504207/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp120 rp121 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (4264656742670236369/128000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (996815/524288) (1030193/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3959/2048) (16689/524288) (by norm_num) hx11
  have hc11r : (-768399327/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3244895909/10000000000) := cos_encl2 _ (3959/2048) (isub (-768399327/2000000000) (-3244895909/10000000000) (imul_py (-886086027/2500000000) (-885637109/2500000000) pt119.1 hd11.1 (by norm_num)) (imul_px (-297652527/10000000000) (297652527/10000000000) pt119.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1846649747/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4731815713/5000000000) := sin_encl2 _ (3959/2048) (iadd (1846649747/2000000000) (4731815713/5000000000) (imul_nn (467303569/500000000) (9350808781/10000000000) pt119.2 hd11.1 (by norm_num)) (imul_nx (-22564529/2000000000) (22564529/2000000000) pt119.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-768399327/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3244895909/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1846649747/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4731815713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-355875557/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-579027847/10000000000) := imul_px (-355875557/5000000000) (-579027847/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (411901359/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (109574377/625000000) := imul_nn (411901359/2500000000) (109574377/625000000) hp11 hs11 (by norm_num)
  have hS11 : (509782599/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3301283329/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (463507461/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3234694239/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (730905/4194304) := rpow_mid 12 (by norm_num) rp123 rp124 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (8838812953292583091/256000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3261787/1048576) (3330725/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3219/1024) (34469/1048576) (by norm_num) hx12
  have hc12r : (-10000625717/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999393289/1000000000) := cos_encl2 _ (3219/1024) (isub (-10000625717/10000000000) (-999393289/1000000000) (imul_py (-9999980753/10000000000) (-4997288927/5000000000) pt122.1 hd12.1 (by norm_num)) (imul_nx (-161241/2500000000) (161241/2500000000) pt122.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-69668339/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309111643/10000000000) := sin_encl2 _ (3219/1024) (iadd (-69668339/2000000000) (309111643/10000000000) (imul_py (-19620327/10000000000) (-784389/400000000) pt122.2 hd12.1 (by norm_num)) (imul_nx (-41090171/1250000000) (41090171/1250000000) pt122.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10000625717/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-999393289/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-69668339/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (309111643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-871361177/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-837615061/5000000000) := imul_px (-871361177/5000000000) (-837615061/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-7587811/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (53866207/10000000000) := imul_px (-7587811/1250000000) (53866207/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (148204021/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1626053207/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (448331839/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1644280223/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2763623/16777216) := rpow_mid 13 (by norm_num) rp126 rp127 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (9123524864487350643/256000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4499265/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4359/1024) (35649/1048576) (by norm_num) hx13
  have hc13r : (-2352447087/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-40917437/100000000) := cos_encl2 _ (4359/1024) (isub (-2352447087/5000000000) (-40917437/100000000) (imul_py (-879918047/2000000000) (-4397047639/10000000000) pt125.1 hd13.1 (by norm_num)) (imul_nx (-305303939/10000000000) (305303939/10000000000) pt125.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9129753721/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-353016539/400000000) := sin_encl2 _ (4359/1024) (iadd (-9129753721/10000000000) (-353016539/400000000) (imul_py (-4490089247/5000000000) (-4487494351/5000000000) pt125.2 hd13.1 (by norm_num)) (imul_nx (-149575227/10000000000) (149575227/10000000000) pt125.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2352447087/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-40917437/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9129753721/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-353016539/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-387506299/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-80941499/1250000000) := imul_px (-387506299/5000000000) (-80941499/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1503896557/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1396650913/10000000000) := imul_px (-1503896557/10000000000) (-1396650913/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-119651139/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (195704243/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (289430799/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1891909533/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1311653/8388608) := rpow_mid 14 (by norm_num) rp129 rp130 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (117339086517976703/3200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5507215/1048576) (5580657/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2707/512) (36721/1048576) (by norm_num) hx14
  have hc14r : (5138730601/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (28649693/50000000) := cos_encl2 _ (2707/512) (isub (5138730601/10000000000) (28649693/50000000) (imul_nn (5432667933/10000000000) (1359000317/2500000000) pt128.1 hd14.1 (by norm_num)) (imul_nx (-73484333/2500000000) (73484333/2500000000) pt128.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8583811371/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8197928379/10000000000) := sin_encl2 _ (2707/512) (iadd (-8583811371/10000000000) (-8197928379/10000000000) (imul_py (-1049180411/1250000000) (-4194148231/5000000000) pt128.2 hd14.1 (by norm_num)) (imul_px (-190368083/10000000000) (190368083/10000000000) pt128.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5138730601/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (28649693/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8583811371/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8197928379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (771038267/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (223985051/2500000000) := imul_nn (771038267/10000000000) (223985051/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-671087619/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1230054071/10000000000) := imul_px (-671087619/5000000000) (-1230054071/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (292433711/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1874461419/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1052744439/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (330927731/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1197771/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1249543/8388608) := rpow_mid 15 (by norm_num) rp132 rp133 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (9632534565317220947/256000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6512871/1048576) (6588185/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6397/1024) (37657/1048576) (by norm_num) hx15
  have hc15r : (9974067921/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10006446229/10000000000) := cos_encl2 _ (6397/1024) (isub (9974067921/10000000000) (10006446229/10000000000) (imul_nn (1997406981/2000000000) (1998695849/2000000000) pt131.1 hd15.1 (by norm_num)) (imul_nx (-1620873/1250000000) (1620873/1250000000) pt131.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-359981203/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-486911/2500000000) := sin_encl2 _ (6397/1024) (iadd (-359981203/5000000000) (-486911/2500000000) (imul_py (-72214289/2000000000) (-72167721/2000000000) pt131.2 hd15.1 (by norm_num)) (imul_px (-358890961/10000000000) (358890961/10000000000) pt131.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974067921/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10006446229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-359981203/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-486911/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (178018947/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (298106309/2000000000) := imul_nn (178018947/1250000000) (298106309/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-107243537/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-55619/2000000000) := imul_px (-107243537/10000000000) (-55619/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1716585287/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (841248241/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-144998497/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (661577367/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-998982287/10000000000) (-482789611/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-16148074803/10000000000) (1841950267/2000000000) hT hI15 (by norm_num)
  have e3 := icmul (534056841/250000000) (894318927/400000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (84304331/200000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (31084934899/10000000000) := iadd (84304331/200000000) (31084934899/10000000000) (iadd (-1714705709/1000000000) (2181740431/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (23851147913/10000000000) (9368745059/2000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-196405781/10000000000) (344371431/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-321730611/2000000000) (-166857/400000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (23510947907/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (48648784131/10000000000) := isub (23510947907/10000000000) (48648784131/10000000000) (isub (11753388241/5000000000) (11760032769/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-442501553/10000000000) (-40054263/1000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-1492926387/10000000000) (-3863999/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-96771397/500000000) (-404406629/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (19787918577/10000000000) (1296846141/625000000) hT hr15 (by norm_num)
  have v2 := imul_nx (39107/5000000000) (15918963/5000000000) hM hi15 (by norm_num)
  have hYI := isub (19756080651/10000000000) (10374730021/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-388009584427/2000000000) (-966278762817/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (56446533203/10000000000) (12180786133/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-72292565669/2500000000) (-34403185573/1250000000) hw hr15 (by norm_num)
  have g2 := imul_px (-130631059/2000000000) (-1569749/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-289823417971/10000000000) (-275227054333/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4019420961/5000000000) (2269480747/2500000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (26871729/5000000000) (1300360007/625000000) hw hi15 (by norm_num)
  have hZI := isub (-1276691819/1000000000) (902417953/1000000000) g3 g4 (by norm_num)
  have hPR2 : (701822441/2500000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (30523609679/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6532645281/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (38820878137/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (701822441/2500000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6532645281/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (45/64) (23/32) (14255/1024) (1249543/8388608) (701822441/2500000000) (6532645281/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (988081305886874457/102400000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3529533/1048576) (3539139/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6903/2048) (4803/1048576) (by norm_num) hx2
  have hc2r : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2432102281/2500000000) := cos_encl2 _ (6903/2048) (isub (-9749308239/10000000000) (-2432102281/2500000000) (imul_py (-1947781953/2000000000) (-4869403799/5000000000) pt134.1 hd2.1 (by norm_num)) (imul_nx (-5199237/5000000000) (5199237/5000000000) pt134.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-278191171/1250000000) := sin_encl2 _ (6903/2048) (iadd (-462954259/2000000000) (-278191171/1250000000) (imul_py (-7094257/31250000) (-2270138423/10000000000) pt134.2 hd2.1 (by norm_num)) (imul_nx (-8921811/2000000000) (8921811/2000000000) pt134.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2432102281/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-278191171/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-756703603/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5975579089/10000000000) := imul_px (-756703603/1250000000) (-5975579089/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-143730877/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1367009403/10000000000) := imul_px (-143730877/1000000000) (-1367009403/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (493296397/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4024420911/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-143730877/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1367009403/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (1566071817495062239/102400000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859429/1048576) (2874971/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (175/64) (7771/1048576) (by norm_num) hx3
  have hc3r : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9152659521/10000000000) := cos_encl2 _ (175/64) (isub (-9211615133/10000000000) (-9152659521/10000000000) (imul_py (-9182263407/10000000000) (-9182011247/10000000000) pt135.1 hd3.1 (by norm_num)) (imul_px (-14675863/5000000000) (14675863/5000000000) pt135.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4028610189/10000000000) := sin_encl2 _ (175/64) (iadd (3892401859/10000000000) (4028610189/10000000000) (imul_nn (1980225821/5000000000) (1980280203/5000000000) pt135.2 hd3.1 (by norm_num)) (imul_nx (-68049783/10000000000) (68049783/10000000000) pt135.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9152659521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4028610189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4328277261/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2113689951/5000000000) := imul_px (-4328277261/10000000000) (-2113689951/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (112362569/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (946464959/5000000000) := imul_nn (112362569/625000000) (946464959/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-76381217/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-202958991/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (180246167/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (105184103/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (1976162611775074629/102400000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (235315/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (469/1024) (4813/524288) (by norm_num) hx4
  have hc4r : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1801988451/2000000000) := cos_encl2 _ (469/1024) (isub (8928382737/10000000000) (1801988451/2000000000) (imul_nn (358758941/400000000) (8969351467/10000000000) pt136.1 hd4.1 (by norm_num)) (imul_px (-10147697/2500000000) (10147697/2500000000) pt136.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125990123/2500000000) := sin_encl2 _ (469/1024) (iadd (867819129/2000000000) (1125990123/2500000000) (imul_nn (4421434911/10000000000) (2210810613/5000000000) pt136.2 hd4.1 (by norm_num)) (imul_px (-41169633/5000000000) (41169633/5000000000) pt136.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1801988451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1125990123/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (336859813/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1736904607/5000000000) := imul_nn (336859813/1000000000) (1736904607/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1637101579/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (868257477/5000000000) := imul_nn (1637101579/10000000000) (868257477/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (597338409/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3270850223/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1997593913/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2262435469/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (4588507488346959117/204800000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (931991/262144) (937577/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7303/2048) (2793/262144) (by norm_num) hx5
  have hc5r : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534392429/5000000000) := cos_encl2 _ (7303/2048) (isub (-9157032133/10000000000) (-4534392429/5000000000) (imul_py (-4556583561/5000000000) (-9112649869/10000000000) pt137.1 hd5.1 (by norm_num)) (imul_nx (-43865011/10000000000) (43865011/10000000000) pt137.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4019730781/10000000000) := sin_encl2 _ (7303/2048) (iadd (-4214156019/10000000000) (-4019730781/10000000000) (imul_py (-51463253/125000000) (-12865083/31250000) pt137.2 hd5.1 (by norm_num)) (imul_nx (-97095779/10000000000) (97095779/10000000000) pt137.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534392429/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4019730781/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3028398999/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-182795561/625000000) := imul_px (-3028398999/10000000000) (-182795561/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-87106183/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-81023969/625000000) := imul_px (-87106183/625000000) (-81023969/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-20853477/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (346121247/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (120778997/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (193210393/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (5108306246766521971/204800000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3194481/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12503/2048) (6287/524288) (by norm_num) hx6
  have hc6r : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931445727/5000000000) := cos_encl2 _ (12503/2048) (isub (4909835419/5000000000) (4931445727/5000000000) (imul_nn (2460231837/2500000000) (76887773/78125000) pt138.1 hd6.1 (by norm_num)) (imul_nx (-2125651/1000000000) (2125651/1000000000) pt138.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-413621963/2500000000) := sin_encl2 _ (12503/2048) (iadd (-7562589/40000000) (-413621963/2500000000) (imul_py (-443157819/2500000000) (-886251913/5000000000) pt138.2 hd6.1 (by norm_num)) (imul_px (-59007987/5000000000) (59007987/5000000000) pt138.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931445727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-413621963/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (87058083/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1151027/4000000) := imul_nn (87058083/312500000) (1151027/4000000) hp6 hc6 (by norm_num)
  have hi6 : (-551609547/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-469381243/10000000000) := imul_px (-551609547/10000000000) (-469381243/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1372075851/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3223688747/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (26142719/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (248335361/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (5547789834954034529/204800000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050767/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (63/32) (13617/1048576) (by norm_num) hx7
  have hc7r : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-938821673/2500000000) := cos_encl2 _ (63/32) (isub (-3995041267/10000000000) (-938821673/2500000000) (imul_py (-775065473/2000000000) (-1937500297/5000000000) pt139.1 hd7.1 (by norm_num)) (imul_px (-59856951/5000000000) (59856951/5000000000) pt139.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9268885133/10000000000) := sin_encl2 _ (63/32) (iadd (2291864099/2500000000) (9268885133/10000000000) (imul_nn (9217782107/10000000000) (4609279711/5000000000) pt139.2 hd7.1 (by norm_num)) (imul_nx (-50325711/10000000000) (50325711/10000000000) pt139.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-938821673/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9268885133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-524187457/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-238986439/2500000000) := imul_px (-524187457/5000000000) (-238986439/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1166833821/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (486466397/2000000000) := imul_nn (1166833821/5000000000) (486466397/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (423944197/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2267742991/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (59648827/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2929002707/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (5928487835326546751/204800000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4000163/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7841/2048) (14429/1048576) (by norm_num) hx8
  have hc8r : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382169209/500000000) := cos_encl2 _ (7841/2048) (isub (-7818665247/10000000000) (-382169209/500000000) (imul_py (-1546278141/2000000000) (-3865329361/5000000000) pt140.1 hd8.1 (by norm_num)) (imul_nx (-43637271/5000000000) (43637271/5000000000) pt140.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3117688261/5000000000) := sin_encl2 _ (7841/2048) (iadd (-6448753633/10000000000) (-3117688261/5000000000) (imul_py (-1268473063/2000000000) (-158544121/250000000) pt140.2 hd8.1 (by norm_num)) (imul_nx (-53194159/5000000000) (53194159/5000000000) pt140.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-382169209/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3117688261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-374359229/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-885666707/5000000000) := imul_px (-374359229/2000000000) (-885666707/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-771918979/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-361257871/2500000000) := imul_px (-771918979/5000000000) (-361257871/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-176019357/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (496409577/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (421057561/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1483971223/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (1566071817495723671/51200000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2875133/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11201/2048) (7677/524288) (by norm_num) hx9
  have hc9r : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6972795873/10000000000) := cos_encl2 _ (11201/2048) (isub (422447113/625000000) (6972795873/10000000000) (imul_nn (1716401697/2500000000) (6866342893/10000000000) pt141.1 hd9.1 (by norm_num)) (imul_nx (-5322649/500000000) (5322649/500000000) pt141.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7168708649/10000000000) := sin_encl2 _ (11201/2048) (iadd (-7370571843/10000000000) (-7168708649/10000000000) (imul_py (-7270029937/10000000000) (-1453850111/2000000000) pt141.2 hd9.1 (by norm_num)) (imul_px (-50270953/5000000000) (50270953/5000000000) pt141.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6972795873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7168708649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (180239649/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (769724911/5000000000) := imul_nn (180239649/1250000000) (769724911/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1627270569/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1529286733/10000000000) := imul_px (-1627270569/10000000000) (-1529286733/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (253179567/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2035859399/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-785155447/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4531551/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (656467010012335661/20480000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (10455/16384) (10953/16384) hx10r (by norm_num)
  have hd10 := dtrig _ (669/1024) (249/16384) (by norm_num) hx10
  have hc10r : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8033076009/10000000000) := cos_encl2 _ (669/1024) (isub (7847407073/10000000000) (8033076009/10000000000) (imul_nn (7939783021/10000000000) (7940700061/10000000000) pt142.1 hd10.1 (by norm_num)) (imul_px (-23093987/2500000000) (23093987/2500000000) pt142.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3099471963/5000000000) := sin_encl2 _ (669/1024) (iadd (5956880359/10000000000) (3099471963/5000000000) (imul_nn (1215512233/2000000000) (75978289/125000000) pt142.2 hd10.1 (by norm_num)) (imul_px (-60340403/5000000000) (60340403/5000000000) pt142.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8033076009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3099471963/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1554536031/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1649613559/10000000000) := imul_nn (1554536031/10000000000) (1649613559/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (236006239/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (25459393/200000000) := imul_nn (236006239/2000000000) (25459393/200000000) hp10 hs10 (by norm_num)
  have hS10 : (1410216933/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1842736479/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (98718937/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (61382707/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp69 rp70 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (3418199711372742167/102400000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1030187/524288) (1046997/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4057/2048) (8405/524288) (by norm_num) hx11
  have hc11r : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30720311/80000000) := cos_encl2 _ (4057/2048) (isub (-1033645721/2500000000) (-30720311/80000000) (imul_py (-3987567083/10000000000) (-996763669/2500000000) pt143.1 hd11.1 (by norm_num)) (imul_px (-147015801/10000000000) (147015801/10000000000) pt143.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9234493273/10000000000) := sin_encl2 _ (4057/2048) (iadd (1821092671/2000000000) (9234493273/10000000000) (imul_nn (9169389101/10000000000) (9170567527/10000000000) pt143.2 hd11.1 (by norm_num)) (imul_nx (-31962873/5000000000) (31962873/5000000000) pt143.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-30720311/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9234493273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-397598349/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-355693641/5000000000) := imul_px (-397598349/5000000000) (-355693641/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1686834703/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (888026527/5000000000) := imul_nn (1686834703/10000000000) (888026527/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (126577323/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (743521419/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2081710451/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1501853597/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp72 rp73 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (7084468858542916613/204800000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3330059/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3269/1024) (17397/1048576) (by norm_num) hx12
  have hc12r : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307017/10000000000) := cos_encl2 _ (3269/1024) (isub (-4997763791/5000000000) (-9977307017/10000000000) (imul_py (-2496776143/2500000000) (-9985730027/10000000000) pt144.1 hd12.1 (by norm_num)) (imul_nx (-842301/1000000000) (842301/1000000000) pt144.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85479151/2500000000) := sin_encl2 _ (3269/1024) (iadd (-673380023/10000000000) (-85479151/2500000000) (imul_py (-507683251/10000000000) (-7931459/156250000) pt144.2 hd12.1 (by norm_num)) (imul_nx (-41424193/2500000000) (41424193/2500000000) pt144.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-85479151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1810793679/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-217331979/1250000000) := imul_px (-1810793679/10000000000) (-217331979/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-30497447/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2979137/500000000) := imul_px (-30497447/2500000000) (-2979137/500000000) hp12 hs12 (by norm_num)
  have hS12 : (214443489/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (308857461/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1959720663/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1472062227/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp75 rp76 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (7312670618120167749/204800000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498883/1048576) (4534845/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4411/1024) (17981/1048576) (by norm_num) hx13
  have hc13r : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1889943889/5000000000) := cos_encl2 _ (4411/1024) (isub (-511964163/1250000000) (-1889943889/5000000000) (imul_py (-787618009/2000000000) (-3937511037/10000000000) pt145.1 hd13.1 (by norm_num)) (imul_nx (-157623259/10000000000) (157623259/10000000000) pt145.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-570190063/625000000) := sin_encl2 _ (4411/1024) (iadd (-9259453351/10000000000) (-570190063/625000000) (imul_py (-287247591/312500000) (-9190571447/10000000000) pt145.2 hd13.1 (by norm_num)) (imul_nx (-67530439/10000000000) (67530439/10000000000) pt145.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1889943889/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-570190063/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-351126667/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-622640007/10000000000) := imul_px (-351126667/5000000000) (-622640007/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-79381557/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1502788087/10000000000) := imul_px (-79381557/500000000) (-1502788087/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-97561969/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (612789837/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (372089523/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1441336367/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp90 rp91 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (94049405584130329/2560000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1395075/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10935/2048) (4605/262144) (by norm_num) hx14
  have hc14r : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6009165811/10000000000) := cos_encl2 _ (10935/2048) (isub (2861873381/5000000000) (6009165811/10000000000) (imul_nn (5866003671/10000000000) (2933454451/5000000000) pt146.1 hd14.1 (by norm_num)) (imul_nx (-142256909/10000000000) (142256909/10000000000) pt146.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1998449511/2500000000) := sin_encl2 _ (10935/2048) (iadd (-820117177/1000000000) (-1998449511/2500000000) (imul_py (-8098109653/10000000000) (-8096860161/10000000000) pt146.2 hd14.1 (by norm_num)) (imul_px (-103062117/10000000000) (103062117/10000000000) pt146.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6009165811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1998449511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (894970333/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (12239439/125000000) := imul_nn (894970333/10000000000) (12239439/125000000) hp14 hc14 (by norm_num)
  have hi14 : (-668164233/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-24998353/200000000) := imul_px (-668164233/5000000000) (-24998353/200000000) hp14 hs14 (by norm_num)
  have hS14 : (50895061/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1591944957/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-964238943/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (191418717/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-1243707/25000000) (-120875769/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-1343578453/1000000000) (533448821/2000000000) hT hI14 (by norm_num)
  have e3 := icmul (6264792331/5000000000) (85676073/62500000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-350920667/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (1015908751/625000000) := iadd (-350920667/2500000000) (1015908751/625000000) (iadd (-1393326733/1000000000) (159148021/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5668039801/10000000000) (22182291621/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-1196367/200000000) (30132467/1000000000) hM hI14 (by norm_num)
  have f3 := icmul (-4677149631/2500000000) (-174988471/100000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (22865562231/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (8190141699/2000000000) := isub (22865562231/10000000000) (8190141699/2000000000) (isub (5366715131/10000000000) (22242109971/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-12239439/400000000) (-265694317/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-9310255233/5000000000) (-869998833/500000000) hT hi14 (by norm_num)
  have hY := iadd (-18926496441/10000000000) (-17665670977/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1245879111/1000000000) (3410906941/2500000000) hT hr14 (by norm_num)
  have v2 := imul_nx (185534651/5000000000) (208801323/5000000000) hM hi14 (by norm_num)
  have hYI := isub (752574279/625000000) (6636279231/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-971891843081/5000000000) (-242494393587/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (2610168457/500000000) (14151802063/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-743463183/39062500) (-173620230543/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-7564582377/10000000000) (-6524991247/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-7915646289/400000000) (-18014522179/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2336023333/5000000000) (5542723779/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (30309802257/1250000000) (259753347157/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-255081300491/10000000000) (-236935694277/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1250245853/2000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (24645495251/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (588437677/400000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (134079131/40000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1250245853/2000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (588437677/400000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (11/16) (45/64) (28537/2048) (683435/4194304) (1250245853/2000000000) (588437677/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (55299/16384) (55453/16384) hx2r (by norm_num)
  have hd2 := dtrig _ (3461/1024) (77/16384) (by norm_num) hx2
  have hc2r : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706229311/10000000000) := cos_encl2 _ (3461/1024) (isub (-4864261571/5000000000) (-9706229311/10000000000) (imul_py (-1943485977/2000000000) (-1214665321/1250000000) pt147.1 hd2.1 (by norm_num)) (imul_nx (-11093257/10000000000) (11093257/10000000000) pt147.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2314719319/10000000000) := sin_encl2 _ (3461/1024) (iadd (-150380221/625000000) (-2314719319/10000000000) (imul_py (-1180207231/5000000000) (-2360388393/10000000000) pt147.2 hd2.1 (by norm_num)) (imul_nx (-22834537/5000000000) (22834537/5000000000) pt147.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706229311/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2314719319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6040722753/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2980977679/5000000000) := imul_px (-6040722753/10000000000) (-2980977679/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-747003597/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-177724181/1250000000) := imul_px (-747003597/5000000000) (-177724181/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3959277247/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2019022321/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-747003597/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-177724181/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437481/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2815/1024) (3799/524288) (by norm_num) hx3
  have hc3r : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302832263/2500000000) := cos_encl2 _ (2815/1024) (isub (-9267012837/10000000000) (-2302832263/2500000000) (imul_py (-4619646111/5000000000) (-9239049667/10000000000) pt148.1 hd3.1 (by norm_num)) (imul_px (-5544123/2000000000) (5544123/2000000000) pt148.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3892582563/10000000000) := sin_encl2 _ (2815/1024) (iadd (3758585983/10000000000) (3892582563/10000000000) (imul_nn (478191757/1250000000) (382563449/1000000000) pt148.2 hd3.1 (by norm_num)) (imul_nx (-66948073/10000000000) (66948073/10000000000) pt148.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302832263/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3892582563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2177153537/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2127238931/5000000000) := imul_px (-2177153537/5000000000) (-2127238931/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (347198993/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (914507193/5000000000) := imul_nn (347198993/2000000000) (914507193/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-395029827/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-10821661/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (241987771/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (203610469/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (19780341091625852223/1024000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (489875/1048576) (509549/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (61/128) (9837/1048576) (by norm_num) hx4
  have hc4r : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8928805019/10000000000) := cos_encl2 _ (61/128) (isub (8842344869/10000000000) (8928805019/10000000000) (imul_nn (8885379437/10000000000) (8885770451/10000000000) pt149.1 hd4.1 (by norm_num)) (imul_px (-5379321/1250000000) (5379321/1250000000) pt149.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4670634111/10000000000) := sin_encl2 _ (61/128) (iadd (2251856097/5000000000) (4670634111/10000000000) (imul_nn (2293536111/5000000000) (4587274083/10000000000) pt149.2 hd4.1 (by norm_num)) (imul_px (-20840007/2500000000) (20840007/2500000000) pt149.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8928805019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4670634111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (166806841/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3442526519/10000000000) := imul_nn (166806841/500000000) (3442526519/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (339841983/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (7034283/39062500) := imul_nn (339841983/2000000000) (7034283/39062500) hp4 hs4 (by norm_num)
  have hS4 : (2941106993/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3226093299/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (970598843/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1103998693/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (45928529707105286679/2048000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3749835/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3673/1024) (11317/1048576) (by norm_num) hx5
  have hc5r : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561106723/625000000) := cos_encl2 _ (3673/1024) (isub (-9071212133/10000000000) (-561106723/625000000) (imul_py (-4512361329/5000000000) (-9024197043/10000000000) pt150.1 hd5.1 (by norm_num)) (imul_nx (-1859579/400000000) (1859579/400000000) pt150.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26311421/62500000) := sin_encl2 _ (3673/1024) (iadd (-1101220267/2500000000) (-26311421/62500000) (imul_py (-1076869913/2500000000) (-538403597/1250000000) pt150.2 hd5.1 (by norm_num)) (imul_nx (-12175177/1250000000) (12175177/1250000000) pt150.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-561106723/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-26311421/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1500008373/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2895356089/10000000000) := imul_px (-1500008373/5000000000) (-2895356089/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1456775211/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-339422653/2500000000) := imul_px (-1456775211/10000000000) (-339422653/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-58909753/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (33073721/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19376899/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (425153387/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (51131439973334351977/2048000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6439145/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1569/256) (12521/1048576) (by norm_num) hx6
  have hc6r : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899575133/10000000000) := cos_encl2 _ (1569/256) (isub (9862171867/10000000000) (9899575133/10000000000) (imul_nn (9880521267/10000000000) (9881225733/10000000000) pt151.1 hd6.1 (by norm_num)) (imul_nx (-91747/50000000) (91747/50000000) pt151.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354644189/2500000000) := sin_encl2 _ (1569/256) (iadd (-827334439/5000000000) (-354644189/2500000000) (imul_py (-307335519/2000000000) (-1536568039/10000000000) pt151.2 hd6.1 (by norm_num)) (imul_px (-117991283/10000000000) (117991283/10000000000) pt151.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9899575133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354644189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (699479069/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (144413511/500000000) := imul_nn (699479069/2500000000) (144413511/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-60345151/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-402452831/10000000000) := imul_px (-60345151/1250000000) (-402452831/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2739006523/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (321900743/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1661267/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (447853943/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (263131/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4085/2048) (1691/131072) (by norm_num) hx7
  have hc7r : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3994629183/10000000000) := cos_encl2 _ (4085/2048) (isub (-2115083637/5000000000) (-3994629183/10000000000) (imul_py (-4112569357/10000000000) (-41122271/100000000) pt152.1 hd7.1 (by norm_num)) (imul_px (-117597917/10000000000) (117597917/10000000000) pt152.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1833650431/2000000000) := sin_encl2 _ (4085/2048) (iadd (1132672317/1250000000) (1833650431/2000000000) (imul_nn (9114436053/10000000000) (4557597319/5000000000) pt152.2 hd7.1 (by norm_num)) (imul_nx (-53057517/10000000000) (53057517/10000000000) pt152.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3994629183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1833650431/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1110076457/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1016872779/10000000000) := imul_px (-1110076457/10000000000) (-1016872779/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2306664463/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (96236959/400000000) := imul_nn (2306664463/10000000000) (96236959/400000000) hp7 hs7 (by norm_num)
  have hS7 : (814465033/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2202134651/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (230832573/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1426888959/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4028761/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7897/2048) (14503/1048576) (by norm_num) hx8
  have hc8r : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7463762537/10000000000) := cos_encl2 _ (7897/2048) (isub (-7645711091/10000000000) (-7463762537/10000000000) (imul_py (-3777549069/5000000000) (-755437549/1000000000) pt153.1 hd8.1 (by norm_num)) (imul_nx (-90612953/10000000000) (90612953/10000000000) pt153.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-128925021/200000000) := sin_encl2 _ (7897/2048) (iadd (-415991807/625000000) (-128925021/200000000) (imul_py (-3275686651/5000000000) (-327537333/500000000) pt153.2 hd8.1 (by norm_num)) (imul_nx (-10449561/1000000000) (10449561/1000000000) pt153.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7463762537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-128925021/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-7321563/40000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1729706589/10000000000) := imul_px (-7321563/40000000) (-1729706589/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-39835539/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-37347527/250000000) := imul_px (-39835539/250000000) (-37347527/250000000) hp8 hs8 (by norm_num)
  have hS8 : (-50365171/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (236214031/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (71490417/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (679938419/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (15675549440854249877/512000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1437481/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2815/512) (3799/262144) (by norm_num) hx9
  have hc9r : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587675847/5000000000) := cos_encl2 _ (2815/512) (isub (1742428471/2500000000) (3587675847/5000000000) (imul_nn (7072161427/10000000000) (7072904151/10000000000) pt154.1 hd9.1 (by norm_num)) (imul_nx (-102447543/10000000000) (102447543/10000000000) pt154.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393197577/2000000000) := sin_encl2 _ (2815/512) (iadd (-7171731771/10000000000) (-1393197577/2000000000) (imul_py (-7069230997/10000000000) (-7068488659/10000000000) pt154.2 hd9.1 (by norm_num)) (imul_px (-51250387/5000000000) (51250387/5000000000) pt154.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587675847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1393197577/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (297367113/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (792084989/5000000000) := imul_nn (297367113/2000000000) (792084989/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-791685387/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-297208141/2000000000) := imul_px (-791685387/5000000000) (-297208141/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1285374881/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (51414951/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-217116651/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-126163867/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (6570887079874438007/204800000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350403/524288) (366397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (175/256) (7997/524288) (by norm_num) hx10
  have hc10r : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7849415609/10000000000) := cos_encl2 _ (175/256) (isub (7655842039/10000000000) (7849415609/10000000000) (imul_nn (7752177873/10000000000) (310123191/400000000) pt155.1 hd10.1 (by norm_num)) (imul_px (-48167917/5000000000) (48167917/5000000000) pt155.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3217045921/5000000000) := sin_encl2 _ (175/256) (iadd (19365127/31250000) (3217045921/5000000000) (imul_nn (3157549443/5000000000) (1578958399/2500000000) pt155.2 hd10.1 (by norm_num)) (imul_px (-59129123/5000000000) (59129123/5000000000) pt155.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7849415609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3217045921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (75829393/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1611898407/10000000000) := imul_nn (75829393/500000000) (1611898407/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1227566247/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1321257901/10000000000) := imul_nn (1227566247/10000000000) (1321257901/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2801962741/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3668496447/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (359099643/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (597547017/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp69 rp70 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093221/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4121/2048) (16731/1048576) (by norm_num) hx11
  have hc11r : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063672237/5000000000) := cos_encl2 _ (4121/2048) (isub (-4416419259/10000000000) (-2063672237/5000000000) (imul_py (-4272153781/10000000000) (-133487811/312500000) pt156.1 hd11.1 (by norm_num)) (imul_px (-72132739/5000000000) (72132739/5000000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9109665051/10000000000) := sin_encl2 _ (4121/2048) (iadd (8972181773/10000000000) (9109665051/10000000000) (imul_nn (9040347939/10000000000) (1808299777/2000000000) pt156.2 hd11.1 (by norm_num)) (imul_nx (-34083083/5000000000) (34083083/5000000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2063672237/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9109665051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-106175221/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-764612147/10000000000) := imul_px (-106175221/1250000000) (-764612147/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1662143593/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1752045073/10000000000) := imul_nn (1662143593/10000000000) (1752045073/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1952560973/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (29038843/100000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (505310809/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2947139107/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp72 rp73 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3399703/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3303/1024) (17431/1048576) (by norm_num) hx12
  have hc12r : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9949423331/10000000000) := cos_encl2 _ (3303/1024) (isub (-1995738517/2000000000) (-9949423331/10000000000) (imul_py (-79717971/80000000) (-9963369541/10000000000) pt157.1 hd12.1 (by norm_num)) (imul_nx (-1394621/1000000000) (1394621/1000000000) pt157.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-336590367/5000000000) := sin_encl2 _ (3303/1024) (iadd (-1004594517/10000000000) (-336590367/5000000000) (imul_py (-167789117/2000000000) (-419414833/5000000000) pt157.2 hd12.1 (by norm_num)) (imul_nx (-41412233/2500000000) (41412233/2500000000) pt157.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9949423331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-336590367/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-361548769/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-216724599/1250000000) := imul_px (-361548769/2000000000) (-216724599/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-36398547/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-11730917/1000000000) := imul_px (-36398547/2000000000) (-11730917/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (18102141/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (292521877/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1839250501/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2829829937/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp75 rp76 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (73195959813853113663/2048000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4534341/1048576) (4570043/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8891/2048) (17851/1048576) (by norm_num) hx13
  have hc13r : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1733523147/5000000000) := cos_encl2 _ (8891/2048) (isub (-236554883/625000000) (-1733523147/5000000000) (imul_py (-906556237/2500000000) (-1812849737/5000000000) pt158.1 hd13.1 (by norm_num)) (imul_nx (-7932659/500000000) (7932659/500000000) pt158.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-925627771/1000000000) := sin_encl2 _ (8891/2048) (iadd (-9381094171/10000000000) (-925627771/1000000000) (imul_py (-9319361171/10000000000) (-931801071/1000000000) pt158.2 hd13.1 (by norm_num)) (imul_nx (-61733/10000000) (61733/10000000) pt158.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1733523147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-925627771/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-324478679/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-3569421/62500000) := imul_px (-324478679/5000000000) (-3569421/62500000) hp13 hc13 (by norm_num)
  have hi13 : (-25132621/156250000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-190591929/1250000000) := imul_px (-25132621/156250000) (-190591929/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-50414023/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (149745037/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (230762757/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (261018901/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp90 rp91 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (941384737690048123/25600000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (706755/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (11007/2048) (2307/131072) (by norm_num) hx14
  have hc14r : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6286741411/10000000000) := cos_encl2 _ (11007/2048) (isub (6008154611/10000000000) (6286741411/10000000000) (imul_nn (307348593/500000000) (3073962081/5000000000) pt159.1 hd14.1 (by norm_num)) (imul_nx (-138817249/10000000000) (138817249/10000000000) pt159.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7777458301/10000000000) := sin_encl2 _ (11007/2048) (iadd (-1599019871/2000000000) (-7777458301/10000000000) (imul_py (-394344483/500000000) (-1971416999/2500000000) pt159.2 hd14.1 (by norm_num)) (imul_px (-21641939/2000000000) (21641939/2000000000) pt159.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6286741411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7777458301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (939440607/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (32012009/312500000) := imul_nn (939440607/10000000000) (32012009/312500000) hp14 hc14 (by norm_num)
  have hi14 : (-260550057/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-152011321/1250000000) := imul_px (-260550057/2000000000) (-152011321/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (435300377/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (405841109/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-133998441/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (89003937/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2499081/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2607099/16777216) := rpow_mid 15 (by norm_num) rp161 rp162 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36361/1048576) (74231/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/512) (18935/1048576) (by norm_num) hx15
  have hc15r : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995616919/10000000000) := cos_encl2 _ (27/512) (isub (9974952223/10000000000) (9995616919/10000000000) (imul_nn (9984470491/10000000000) (9986098651/10000000000) pt160.1 hd15.1 (by norm_num)) (imul_px (-2379567/2500000000) (2379567/2500000000) pt160.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176856643/2500000000) := sin_encl2 _ (27/512) (iadd (346686223/10000000000) (176856643/2500000000) (imul_nn (527013427/10000000000) (65887421/1250000000) pt160.2 hd15.1 (by norm_num)) (imul_px (-45081801/2500000000) (45081801/2500000000) pt160.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995616919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (176856643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (297167463/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1553270989/10000000000) := imul_nn (297167463/2000000000) (1553270989/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (25820641/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (109930701/10000000000) := imul_nn (25820641/5000000000) (109930701/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (480284423/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (127065417/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-510173123/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (99467319/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-992698571/10000000000) (-71292219/1250000000) hM hS15 (by norm_num)
  have e2 := imul_px (-14231040123/10000000000) (2774594239/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (891502389/400000000) (4659812967/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (7063821031/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (12751660661/5000000000) := iadd (7063821031/10000000000) (12751660661/5000000000) (iadd (-7611869347/5000000000) (2204256487/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (26769290193/10000000000) (44305378067/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-2486683/400000000) (159429101/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (77461923/1000000000) (329792103/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (6200367869/2500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (5449115739/1250000000) := isub (6200367869/2500000000) (5449115739/1250000000) (isub (26450431991/10000000000) (22183772571/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-97079437/2000000000) (-27569247/625000000) hM hr15 (by norm_num)
  have u2 := imul_nn (719573859/10000000000) (95827043/625000000) hT hi15 (by norm_num)
  have hY := iadd (117088337/5000000000) (17064449/156250000) u1 u2 (by norm_num)
  have v1 := imul_nn (2587972379/1250000000) (338498173/156250000) hT hr15 (by norm_num)
  have v2 := imul_py (-6870669/2000000000) (-3066201/2000000000) hM hi15 (by norm_num)
  have hYI := isub (20719110037/10000000000) (21698236417/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1947459449769/10000000000) (-1943627436161/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (52252807617/10000000000) (28330383301/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-302493226559/10000000000) (-28879141711/1000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (269840197/10000000000) (31143789/500000000) hwi hi15 (by norm_num)
  have hZ := iadd (-151111693181/5000000000) (-28816854133/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7763917137/10000000000) (4400476249/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-21408558249/10000000000) (-10037141253/10000000000) hw hi15 (by norm_num)
  have hZI := isub (1780105839/1000000000) (30209510747/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4838739849/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (4757059329/2000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2810249607/2000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (3340120151/1000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4838739849/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2810249607/2000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (11/16) (45/64) (7141/512) (2607099/16777216) (4838739849/10000000000) (2810249607/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp93 rp94 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (988081305886874457/102400000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3529167/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (27/8) (9777/1048576) (by norm_num) hx2
  have hc2r : (-4875202733/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2426712637/2500000000) := cos_encl2 _ (27/8) (isub (-4875202733/5000000000) (-2426712637/2500000000) (imul_py (-486441973/500000000) (-4864208277/5000000000) pt163.1 hd2.1 (by norm_num)) (imul_nx (-10783003/5000000000) (10783003/5000000000) pt163.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403650543/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-555531291/2500000000) := sin_encl2 _ (27/8) (iadd (-2403650543/10000000000) (-555531291/2500000000) (imul_py (-3700701/16000000) (-1156418791/5000000000) pt163.2 hd2.1 (by norm_num)) (imul_nx (-45356209/5000000000) (45356209/5000000000) pt163.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4875202733/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2426712637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403650543/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-555531291/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-748636629/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5898110673/10000000000) := imul_px (-748636629/1250000000) (-5898110673/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1476419291/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-337553877/2500000000) := imul_px (-1476419291/10000000000) (-337553877/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (501363371/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4101889327/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1476419291/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-337553877/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp96 rp97 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (1566071817495062239/102400000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1429801/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5615/2048) (7639/524288) (by norm_num) hx3
  have hc3r : (-579234359/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-572082643/625000000) := cos_encl2 _ (5615/2048) (isub (-579234359/625000000) (-572082643/625000000) (imul_py (-9211024873/10000000000) (-9210047159/10000000000) pt164.1 hd3.1 (by norm_num)) (imul_px (-56724871/10000000000) (56724871/10000000000) pt164.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758581813/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (100685217/250000000) := sin_encl2 _ (5615/2048) (iadd (3758581813/10000000000) (100685217/250000000) (imul_nn (1946394311/5000000000) (3893201871/10000000000) pt164.2 hd3.1 (by norm_num)) (imul_nx (-134206809/10000000000) (134206809/10000000000) pt164.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-579234359/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-572082643/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758581813/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (100685217/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4280539903/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4155733767/10000000000) := imul_px (-4280539903/10000000000) (-4155733767/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (341289531/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1860158511/10000000000) := imul_nn (341289531/2000000000) (1860158511/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-53926587/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1346111/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (57507091/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (509943003/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp99 rp100 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (1976162611775074629/102400000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (509257/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (957/2048) (19273/1048576) (by norm_num) hx4
  have hc4r : (2210910261/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9010741221/10000000000) := cos_encl2 _ (957/2048) (isub (2210910261/2500000000) (9010741221/10000000000) (imul_nn (8926437099/10000000000) (4463972583/5000000000) pt165.1 hd4.1 (by norm_num)) (imul_px (-16559211/2000000000) (16559211/2000000000) pt165.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4339783497/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (933747723/2000000000) := sin_encl2 _ (957/2048) (iadd (4339783497/10000000000) (933747723/2000000000) (imul_nn (1125970151/2500000000) (1126160377/2500000000) pt165.2 hd4.1 (by norm_num)) (imul_px (-164097107/10000000000) (164097107/10000000000) pt165.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2210910261/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9010741221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4339783497/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (933747723/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3265128597/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3399673929/10000000000) := imul_nn (3265128597/10000000000) (3399673929/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (801137853/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (352294857/2000000000) := imul_nn (801137853/5000000000) (352294857/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1497747831/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3345829489/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (183230407/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (283927161/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp102 rp103 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (4588507488346959117/204800000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (931991/262144) (943209/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7325/2048) (5609/262144) (by norm_num) hx5
  have hc5r : (-2289649173/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8976159353/10000000000) := cos_encl2 _ (7325/2048) (isub (-2289649173/2500000000) (-8976159353/10000000000) (imul_py (-453420797/500000000) (-1813268021/2000000000) pt166.1 hd5.1 (by norm_num)) (imul_nx (-5636297/625000000) (5636297/625000000) pt166.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-440874977/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2009858889/5000000000) := sin_encl2 _ (7325/2048) (iadd (-440874977/1000000000) (-2009858889/5000000000) (imul_py (-2107358083/5000000000) (-2106875691/5000000000) pt166.2 hd5.1 (by norm_num)) (imul_nx (-48508401/2500000000) (48508401/2500000000) pt166.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2289649173/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8976159353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-440874977/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2009858889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2953696477/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1411483019/5000000000) := imul_px (-2953696477/10000000000) (-1411483019/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-142184541/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-316046271/2500000000) := imul_px (-142184541/1000000000) (-316046271/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (8359837/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (522863451/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (20522933/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (251808051/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (5108306246766521971/204800000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389333/1048576) (6439339/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (783/128) (25003/1048576) (by norm_num) hx6
  have hc6r : (2455083941/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9901939903/10000000000) := cos_encl2 _ (783/128) (isub (2455083941/2500000000) (9901939903/10000000000) (imul_nn (1971947189/2000000000) (4931269861/5000000000) pt167.1 hd6.1 (by norm_num)) (imul_nx (-39400181/10000000000) (39400181/10000000000) pt167.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-471883633/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416725811/10000000000) := sin_encl2 _ (783/128) (iadd (-471883633/2500000000) (-1416725811/10000000000) (imul_py (-413091261/2500000000) (-1651895299/10000000000) pt167.2 hd6.1 (by norm_num)) (imul_px (-14698093/625000000) (14698093/625000000) pt167.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2455083941/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9901939903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-471883633/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1416725811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (135456521/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (702300373/2500000000) := imul_nn (135456521/500000000) (702300373/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-535497577/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-19541567/500000000) := imul_px (-535497577/10000000000) (-19541567/500000000) hp6 hs6 (by norm_num)
  have hS6 : (550185921/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3332064943/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-125038917/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (19262527/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp108 rp109 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (5547789834954034529/204800000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2051091/1048576) (2105325/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4059/2048) (27117/1048576) (by norm_num) hx7
  have hc7r : (-4233578083/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1879063571/5000000000) := cos_encl2 _ (4059/2048) (isub (-4233578083/10000000000) (-1879063571/5000000000) (imul_py (-999130203/2500000000) (-3995184413/10000000000) pt168.1 hd7.1 (by norm_num)) (imul_px (-237057271/10000000000) (237057271/10000000000) pt168.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906025063/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9270022219/10000000000) := sin_encl2 _ (4059/2048) (iadd (906025063/1000000000) (9270022219/10000000000) (imul_nn (4581801901/5000000000) (9166669047/10000000000) pt168.2 hd7.1 (by norm_num)) (imul_nx (-25838293/2500000000) (25838293/2500000000) pt168.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4233578083/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1879063571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906025063/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9270022219/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1077700873/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-928019211/10000000000) := imul_px (-1077700873/10000000000) (-928019211/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (111865383/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2359779561/10000000000) := imul_nn (111865383/500000000) (2359779561/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (418307183/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (601011433/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2112268743/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (119047217/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp111 rp112 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (5928487835326546751/204800000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4000089/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7869/2048) (28839/1048576) (by norm_num) hx8
  have hc8r : (-3910641861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7463742901/10000000000) := cos_encl2 _ (7869/2048) (isub (-3910641861/5000000000) (-7463742901/10000000000) (imul_py (-1528791763/2000000000) (-238783369/312500000) pt169.1 hd8.1 (by norm_num)) (imul_nx (-177324907/10000000000) (177324907/10000000000) pt169.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-832212973/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-623480149/1000000000) := sin_encl2 _ (7869/2048) (iadd (-832212973/1250000000) (-623480149/1000000000) (imul_py (-161186797/250000000) (-3222516697/5000000000) pt169.2 hd8.1 (by norm_num)) (imul_nx (-6569747/312500000) (6569747/312500000) pt169.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3910641861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7463742901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-832212973/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-623480149/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1812563479/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-418601169/2500000000) := imul_px (-1812563479/10000000000) (-418601169/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1542906659/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-699352919/5000000000) := imul_px (-1542906659/10000000000) (-699352919/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-139334747/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (22801283/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (142340521/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1577474587/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp114 rp115 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (1566071817495723671/51200000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1429801/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5615/1024) (7639/262144) (by norm_num) hx9
  have hc9r : (6756639407/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3588796759/5000000000) := cos_encl2 _ (5615/1024) (isub (6756639407/10000000000) (3588796759/5000000000) (imul_nn (3482818543/5000000000) (6968595839/10000000000) pt170.1 hd9.1 (by norm_num)) (imul_nx (-208997679/10000000000) (208997679/10000000000) pt170.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1843786007/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6965962531/10000000000) := sin_encl2 _ (5615/1024) (iadd (-1843786007/2500000000) (-6965962531/10000000000) (imul_py (-7172075853/10000000000) (-3584515353/5000000000) pt170.2 hd9.1 (by norm_num)) (imul_px (-8122727/400000000) (8122727/400000000) pt170.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6756639407/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3588796759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1843786007/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6965962531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (696367697/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (306236853/2000000000) := imul_nn (696367697/5000000000) (306236853/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-49166481/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1435882839/10000000000) := imul_px (-49166481/312500000) (-1435882839/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1253400647/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2260825321/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-250991327/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (35397937/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp117 rp118 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (656467010012335661/20480000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (334531/524288) (366397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1369/2048) (15933/524288) (by norm_num) hx10
  have hc10r : (306232661/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4018068747/5000000000) := cos_encl2 _ (1369/2048) (isub (306232661/400000000) (4018068747/5000000000) (imul_nn (3922082537/5000000000) (1569557789/2000000000) pt171.1 hd10.1 (by norm_num)) (imul_px (-188348549/10000000000) (188348549/10000000000) pt171.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5956403797/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1287250197/2000000000) := sin_encl2 _ (1369/2048) (iadd (5956403797/10000000000) (1287250197/2000000000) (imul_nn (3097448211/5000000000) (154943959/250000000) pt171.2 hd10.1 (by norm_num)) (imul_px (-1907941/80000000) (1907941/80000000) pt171.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (306232661/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4018068747/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5956403797/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1287250197/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (731494793/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (795962537/5000000000) := imul_nn (731494793/5000000000) (795962537/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (71140001/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1274994279/10000000000) := imul_nn (71140001/625000000) (1274994279/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2716390233/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (770550079/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33568677/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1416586027/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp120 rp121 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (3418199711372742167/102400000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1030187/524288) (1063381/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4089/2048) (16597/524288) (by norm_num) hx11
  have hc11r : (-4418662811/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3839996861/10000000000) := cos_encl2 _ (4089/2048) (isub (-4418662811/10000000000) (-3839996861/10000000000) (imul_py (-516295577/1250000000) (-258018441/625000000) pt172.1 hd11.1 (by norm_num)) (imul_px (-57659639/2000000000) (57659639/2000000000) pt172.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4485914877/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4618948407/5000000000) := sin_encl2 _ (4089/2048) (iadd (4485914877/5000000000) (4618948407/5000000000) (imul_nn (1137822709/1250000000) (142299139/156250000) pt172.2 hd11.1 (by norm_num)) (imul_nx (-65375959/5000000000) (65375959/5000000000) pt172.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4418662811/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3839996861/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4485914877/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4618948407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-81858171/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-342609621/5000000000) := imul_px (-81858171/1000000000) (-342609621/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1600957139/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (213921431/1250000000) := imul_nn (1600957139/10000000000) (213921431/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1897808523/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3167531153/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1735231847/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (125118299/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (730905/4194304) := rpow_mid 12 (by norm_num) rp123 rp124 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (7084468858542916613/204800000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1699619/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1643/512) (17187/524288) (by norm_num) hx12
  have hc12r : (-499968787/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1989972807/2000000000) := cos_encl2 _ (1643/512) (isub (-499968787/500000000) (-1989972807/2000000000) (imul_py (-9977300373/10000000000) (-4985969701/5000000000) pt173.1 hd12.1 (by norm_num)) (imul_nx (-22075367/10000000000) (22075367/10000000000) pt173.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-200095819/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-345973501/10000000000) := sin_encl2 _ (1643/512) (iadd (-200095819/2000000000) (-345973501/10000000000) (imul_py (-134681443/2000000000) (-673045381/10000000000) pt173.2 hd12.1 (by norm_num)) (imul_nx (-8176797/250000000) (8176797/250000000) pt173.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-499968787/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1989972807/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-200095819/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-345973501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-435626133/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1667843093/10000000000) := imul_px (-435626133/2500000000) (-1667843093/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-8717241/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-14498427/2500000000) := imul_px (-8717241/500000000) (-14498427/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (155303991/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (74984403/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1560887027/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3069963767/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2763623/16777216) := rpow_mid 13 (by norm_num) rp126 rp127 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (7312670618120167749/204800000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2249367/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (1107/256) (17769/524288) (by norm_num) hx13
  have hc13r : (-4098656537/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-173453893/500000000) := cos_encl2 _ (1107/256) (isub (-4098656537/10000000000) (-173453893/500000000) (imul_py (-946238523/2500000000) (-756556061/2000000000) pt174.1 hd13.1 (by norm_num)) (imul_nx (-62740489/2000000000) (62740489/2000000000) pt174.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9384310129/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4561218643/5000000000) := sin_encl2 _ (1107/256) (iadd (-9384310129/10000000000) (-4561218643/5000000000) (imul_py (-2314007921/2500000000) (-9250715731/10000000000) pt174.2 hd13.1 (by norm_num)) (imul_nx (-25655689/2000000000) (25655689/2000000000) pt174.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4098656537/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-173453893/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9384310129/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4561218643/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-168787561/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-548993061/10000000000) := imul_px (-168787561/2500000000) (-548993061/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-772914151/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-288731183/2000000000) := imul_px (-772914151/5000000000) (-288731183/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-519846253/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (950694999/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (602349/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (406576963/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1311653/8388608) := rpow_mid 14 (by norm_num) rp129 rp130 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (94049405584130329/2560000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2826829/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10971/2048) (18253/524288) (by norm_num) hx14
  have hc14r : (5726402943/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143322659/5000000000) := cos_encl2 _ (10971/2048) (isub (5726402943/10000000000) (3143322659/5000000000) (imul_nn (1501175873/2500000000) (6008344769/10000000000) pt175.1 hd14.1 (by norm_num)) (imul_nx (-278300549/10000000000) (278300549/10000000000) pt175.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8202914149/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3889855297/5000000000) := sin_encl2 _ (10971/2048) (iadd (-8202914149/10000000000) (-3889855297/5000000000) (imul_py (-7993734619/10000000000) (-1997222531/2500000000) pt175.2 hd14.1 (by norm_num)) (imul_px (-20917953/1000000000) (20917953/1000000000) pt175.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5726402943/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3143322659/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8202914149/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3889855297/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (859215271/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (491493773/5000000000) := imul_nn (859215271/10000000000) (491493773/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1282617683/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-145912849/1250000000) := imul_px (-1282617683/10000000000) (-145912849/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (169684509/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (386736509/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-633779479/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (22950253/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1197771/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1249543/8388608) := rpow_mid 15 (by norm_num) rp132 rp133 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (7720651123339723621/204800000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587743/1048576) (6662817/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3235/512) (37537/1048576) (by norm_num) hx15
  have hc15r : (2493705493/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5003201803/5000000000) := cos_encl2 _ (3235/512) (isub (2493705493/2500000000) (5003201803/5000000000) (imul_nn (1997482203/2000000000) (9993814563/10000000000) pt176.1 hd15.1 (by norm_num)) (imul_px (-12589043/10000000000) (12589043/10000000000) pt176.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3158241/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (141885491/2000000000) := sin_encl2 _ (3235/512) (iadd (-3158241/5000000000) (141885491/2000000000) (imul_nn (17572141/500000000) (351668153/10000000000) pt176.2 hd15.1 (by norm_num)) (imul_px (-178879651/5000000000) (178879651/5000000000) pt176.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2493705493/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5003201803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3158241/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (141885491/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1424259243/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (372631299/2500000000) := imul_nn (1424259243/10000000000) (372631299/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-470443/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2641857/250000000) := imul_px (-470443/5000000000) (2641857/250000000) hp15 hs15 (by norm_num)
  have hS15 : (1763628261/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3424207741/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-317124961/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (28233967/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1143479/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2388215/16777216) := rpow_mid 16 (by norm_num) rp178 rp179 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (3952325223551469271/102400000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (470711/524288) (509257/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (957/1024) (19273/524288) (by norm_num) hx16
  have hc16r : (5641946987/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6237320433/10000000000) := cos_encl2 _ (957/1024) (isub (5641946987/10000000000) (6237320433/10000000000) (imul_nn (2968813221/5000000000) (2970820489/5000000000) pt177.1 hd16.1 (by norm_num)) (imul_px (-59135891/2000000000) (59135891/2000000000) pt177.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7819587151/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (206546379/250000000) := sin_encl2 _ (957/1024) (iadd (7819587151/10000000000) (206546379/250000000) (imul_nn (2009500959/2500000000) (321737539/400000000) pt177.2 hd16.1 (by norm_num)) (imul_px (-43683337/2000000000) (43683337/2000000000) pt177.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5641946987/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6237320433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7819587151/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (206546379/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (19226813/250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (443937249/5000000000) := imul_nn (19226813/250000000) (443937249/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1065913879/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (588032199/5000000000) := imul_nn (1065913879/10000000000) (588032199/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2532700781/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4312082239/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-40517193/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (870371869/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1094723/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2288553/16777216) := rpow_mid 17 (by norm_num) rp181 rp182 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (2019372810975397969/51200000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (913183/524288) (952545/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (911/512) (19681/524288) (by norm_num) hx17
  have hc17r : (-152324181/625000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-106326113/625000000) := cos_encl2 _ (911/512) (isub (-152324181/625000000) (-106326113/625000000) (imul_py (-2069931559/10000000000) (-413694629/2000000000) pt180.1 hd17.1 (by norm_num)) (imul_px (-367255337/10000000000) (367255337/10000000000) pt180.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (151544197/156250000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465281523/2500000000) := sin_encl2 _ (911/512) (iadd (151544197/156250000) (2465281523/2500000000) (imul_nn (9776530793/10000000000) (9783423907/10000000000) pt180.2 hd17.1 (by norm_num)) (imul_nx (-15540437/2000000000) (15540437/2000000000) pt180.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-152324181/625000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-106326113/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (151544197/156250000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2465281523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-166226369/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-111005441/5000000000) := imul_px (-166226369/5000000000) (-111005441/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1265708297/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1345140321/10000000000) := imul_nn (1265708297/10000000000) (1345140321/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2200248043/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4090071357/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (265780583/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3085884059/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (262665/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2198401/16777216) := rpow_mid 18 (by norm_num) rp184 rp185 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (1030056235219910453/25600000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2660715/1048576) (2740885/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5275/2048) (40085/1048576) (by norm_num) hx18
  have hc18r : (-4322993817/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4114937559/5000000000) := cos_encl2 _ (5275/2048) (isub (-4322993817/5000000000) (-4114937559/5000000000) (imul_py (-1688203053/2000000000) (-8434847487/10000000000) pt183.1 hd18.1 (by norm_num)) (imul_px (-204972369/10000000000) (204972369/10000000000) pt183.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5035232489/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (568451719/1000000000) := sin_encl2 _ (5275/2048) (iadd (5035232489/10000000000) (568451719/1000000000) (imul_nn (1339478979/2500000000) (5361833763/10000000000) pt183.2 hd18.1 (by norm_num)) (imul_nx (-322683427/10000000000) (322683427/10000000000) pt183.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4322993817/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4114937559/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5035232489/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (568451719/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-566463109/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-206155791/2000000000) := imul_px (-566463109/5000000000) (-206155791/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (315327487/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (744870203/10000000000) := imul_nn (315327487/5000000000) (744870203/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (42692873/400000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1529646201/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (846888653/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1915377131/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (505307/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2116395/16777216) := rpow_mid 19 (by norm_num) rp187 rp188 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (8394595529600837649/204800000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (862485/262144) (882923/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3409/1024) (10219/262144) (by norm_num) hx19
  have hc19r : (-24743461/25000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9744583697/10000000000) := cos_encl2 _ (3409/1024) (isub (-24743461/25000000) (-9744583697/10000000000) (imul_py (-392988661/400000000) (-2454312893/2500000000) pt186.1 hd19.1 (by norm_num)) (imul_nx (-581343/80000000) (581343/80000000) pt186.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2247111441/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739856583/5000000000) := sin_encl2 _ (3409/1024) (iadd (-2247111441/10000000000) (-739856583/5000000000) (imul_py (-116507531/625000000) (-1862704111/10000000000) pt186.2 hd19.1 (by norm_num)) (imul_nx (-76598189/2000000000) (76598189/2000000000) pt186.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-24743461/25000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9744583697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2247111441/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-739856583/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-49941003/400000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-586987299/5000000000) := imul_px (-49941003/400000000) (-586987299/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-56693261/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-178267817/10000000000) := imul_px (-56693261/2000000000) (-178267817/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-724813/40000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (471329451/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1410311001/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (730497289/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-139925931/2500000000) (10758943/2000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (1963279621/1000000000) (50942198641/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-948879057/400000000) (-11152758681/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (-4648883939/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (14345237997/5000000000) := iadd (-4648883939/10000000000) (14345237997/5000000000) (iadd (9536546243/5000000000) (12748998339/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-126364493/500000000) (131475141/50000000) hT hS19 (by norm_num)
  have f2 := imul_py (-542165957/5000000000) (-396649969/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-1077171959/2000000000) (-3387088523/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (157056079/1250000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (32765219909/10000000000) := isub (157056079/1250000000) (32765219909/10000000000) (isub (-2130639891/10000000000) (13689680057/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (66036071/2000000000) (185327941/5000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-988394963/2500000000) (-99265927/400000000) hT hi19 (by norm_num)
  have hY := iadd (-3623399497/10000000000) (-2110992293/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-17413510861/10000000000) (-8171390573/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (50137823/10000000000) (4207703/500000000) hM hi19 (by norm_num)
  have hYI := isub (-17497664921/10000000000) (-16392918969/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1947395973207/10000000000) (-1939891672133/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (28276824951/5000000000) (6101928711/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (45547670919/2000000000) (243137270351/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-864845593/5000000000) (-1008169571/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (226008663409/10000000000) (12106455039/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3809205501/5000000000) (-165981371/250000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (432275317/125000000) (5520211409/1000000000) hw hi19 (by norm_num)
  have hZI := isub (-15705131273/2500000000) (-206106401/50000000) g3 g4 (by norm_num)
  have hPR2 : (-1301060863/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (7891036371/2500000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9177379497/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (20666628641/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_zero
  have hdI : (9177379497/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (45/64) (23/32) (7141/512) (2116395/16777216) (0) (9177379497/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (47/64)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-17/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp189 rp190 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (1232762260624206399/128000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1764805/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6875/2048) (4805/524288) (by norm_num) hx2
  have hc2r : (-9788619401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1949808461/2000000000) := cos_encl2 _ (6875/2048) (isub (-9788619401/10000000000) (-1949808461/2000000000) (imul_py (-2442258997/2500000000) (-4884312859/5000000000) pt92.1 hd2.1 (by norm_num)) (imul_nx (-19583413/10000000000) (19583413/10000000000) pt92.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-89053457/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023591981/5000000000) := sin_encl2 _ (6875/2048) (iadd (-89053457/400000000) (-1023591981/5000000000) (imul_py (-267100633/1250000000) (-2136715323/10000000000) pt92.2 hd2.1 (by norm_num)) (imul_nx (-89531361/10000000000) (89531361/10000000000) pt92.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9788619401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1949808461/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-89053457/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1023591981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-594779827/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5859936919/10000000000) := imul_px (-594779827/1000000000) (-5859936919/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-676387517/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-307629419/2500000000) := imul_px (-676387517/5000000000) (-307629419/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (405220173/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4140063081/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-676387517/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-307629419/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp191 rp192 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (1953881955394576073/128000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (714985/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1389/512) (3817/262144) (by norm_num) hx3
  have hc3r : (-1144448521/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033569097/10000000000) := cos_encl2 _ (1389/512) (isub (-1144448521/1250000000) (-9033569097/10000000000) (imul_py (-9095060703/10000000000) (-4547048281/5000000000) pt95.1 hd3.1 (by norm_num)) (imul_px (-12105493/2000000000) (12105493/2000000000) pt95.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1006008823/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4289336847/10000000000) := sin_encl2 _ (1389/512) (iadd (1006008823/2500000000) (4289336847/10000000000) (imul_nn (2078232869/5000000000) (4156906401/10000000000) pt95.2 hd3.1 (by norm_num)) (imul_nx (-66215223/5000000000) (66215223/5000000000) pt95.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1144448521/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033569097/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1006008823/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4289336847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4156765237/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-806312309/2000000000) := imul_px (-4156765237/10000000000) (-806312309/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1795873343/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (973709497/5000000000) := imul_nn (1795873343/10000000000) (973709497/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-104563507/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3390673/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (443098309/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (358450659/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp193 rp194 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (2465524521250066803/128000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (235393/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (441/1024) (9601/524288) (by norm_num) hx4
  have hc4r : (900891379/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832667401/2000000000) := cos_encl2 _ (441/1024) (isub (900891379/1000000000) (1832667401/2000000000) (imul_nn (70979403/78125000) (9086887211/10000000000) pt98.1 hd4.1 (by norm_num)) (imul_px (-38224897/5000000000) (38224897/5000000000) pt98.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2003820003/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4341146413/10000000000) := sin_encl2 _ (441/1024) (iadd (2003820003/5000000000) (4341146413/10000000000) (imul_nn (4174043213/10000000000) (2087371603/5000000000) pt98.2 hd4.1 (by norm_num)) (imul_px (-166403207/10000000000) (166403207/10000000000) pt98.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (900891379/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832667401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2003820003/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4341146413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3254875907/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1691582557/5000000000) := imul_nn (3254875907/10000000000) (1691582557/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1447940473/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (801390099/5000000000) := imul_nn (1447940473/10000000000) (801390099/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (7875781/25000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (69833333/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (945519391/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (579920379/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp195 rp196 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (5724770654524775019/256000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841733/524288) (1864123/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3619/1024) (11195/524288) (by norm_num) hx5
  have hc5r : (-9320915457/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-572214149/625000000) := cos_encl2 _ (3619/1024) (isub (-9320915457/10000000000) (-572214149/625000000) (imul_py (-1154903007/1250000000) (-1847423557/2000000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-81691401/10000000000) (81691401/10000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2011541061/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-113363873/312500000) := sin_encl2 _ (3619/1024) (iadd (-2011541061/5000000000) (-113363873/312500000) (imul_py (-1912899557/5000000000) (-119528967/312500000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-3082547/156250000) (3082547/156250000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9320915457/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-572214149/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2011541061/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-113363873/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1465696613/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2807839313/10000000000) := imul_px (-1465696613/5000000000) (-2807839313/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1265244357/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1112546901/10000000000) := imul_px (-1265244357/10000000000) (-1112546901/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (109459587/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (683827337/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (25031777/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (241426923/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp197 rp198 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (6373288432040869397/256000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6389549/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12431/2048) (24877/1048576) (by norm_num) hx6
  have hc6r : (4860130573/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4911741593/5000000000) := cos_encl2 _ (12431/2048) (isub (4860130573/5000000000) (4911741593/5000000000) (imul_nn (1221312117/1250000000) (2443311849/2500000000) pt104.1 hd6.1 (by norm_num)) (imul_nx (-5023579/1000000000) (5023579/1000000000) pt104.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2349325601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1884997779/10000000000) := sin_encl2 _ (12431/2048) (iadd (-2349325601/10000000000) (-1884997779/10000000000) (imul_py (-1058729823/5000000000) (-1058431867/5000000000) pt104.2 hd6.1 (by norm_num)) (imul_px (-46373191/2000000000) (46373191/2000000000) pt104.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860130573/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4911741593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2349325601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1884997779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2607491227/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2710001627/10000000000) := imul_nn (2607491227/10000000000) (2710001627/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-648107813/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-505656699/10000000000) := imul_px (-648107813/10000000000) (-505656699/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2826410401/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (848457241/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5578347/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (175369479/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp199 rp200 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (6921602400186426103/256000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1997291/1048576) (2051605/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1977/1024) (27157/1048576) (by norm_num) hx7
  have hc7r : (-1881951903/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65558481/200000000) := cos_encl2 _ (1977/1024) (isub (-1881951903/5000000000) (-65558481/200000000) (imul_py (-704300889/2000000000) (-3520323411/10000000000) pt107.1 hd7.1 (by norm_num)) (imul_px (-242399361/10000000000) (242399361/10000000000) pt107.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4632545967/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4725318649/5000000000) := sin_encl2 _ (1977/1024) (iadd (4632545967/5000000000) (4725318649/5000000000) (imul_nn (1169536893/1250000000) (1169929261/1250000000) pt107.2 hd7.1 (by norm_num)) (imul_nx (-9120321/1000000000) (9120321/1000000000) pt107.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1881951903/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-65558481/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4632545967/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4725318649/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-929446803/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-24537467/312500000) := imul_px (-929446803/10000000000) (-24537467/312500000) hp7 hc7 (by norm_num)
  have hi7 : (2219374303/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2333711241/10000000000) := imul_nn (2219374303/10000000000) (2333711241/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (948481799/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (130431501/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (439412183/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3035189157/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp201 rp202 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (7396573563751850857/256000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (4000395/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7757/2048) (28811/1048576) (by norm_num) hx8
  have hc8r : (-1630071861/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7816529733/10000000000) := cos_encl2 _ (7757/2048) (isub (-1630071861/2000000000) (-7816529733/10000000000) (imul_py (-319398063/400000000) (-7981937463/10000000000) pt110.1 hd8.1 (by norm_num)) (imul_nx (-16540773/1000000000) (16540773/1000000000) pt110.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6239409333/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22649777/39062500) := sin_encl2 _ (7757/2048) (iadd (-6239409333/10000000000) (-22649777/39062500) (imul_py (-3010006161/5000000000) (-6017739923/10000000000) pt110.2 hd8.1 (by norm_num)) (imul_nx (-219397011/10000000000) (219397011/10000000000) pt110.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1630071861/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7816529733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6239409333/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-22649777/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1828441581/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-848744603/5000000000) := imul_px (-1828441581/10000000000) (-848744603/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-279948283/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-125920643/1000000000) := imul_px (-279948283/2000000000) (-125920643/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (68522017/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (455570407/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1594639/20000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1775982727/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp203 rp204 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (1953881955395401297/64000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658809/1048576) (5719879/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1389/256) (30535/1048576) (by norm_num) hx9
  have hc9r : (632105799/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1691054753/2500000000) := cos_encl2 _ (1389/256) (isub (632105799/1000000000) (1691054753/2500000000) (imul_nn (3270625583/5000000000) (1636006459/2500000000) pt113.1 hd9.1 (by norm_num)) (imul_nx (-27524147/1250000000) (27524147/1250000000) pt113.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7752028157/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-36838461/50000000) := sin_encl2 _ (1389/256) (iadd (-7752028157/10000000000) (-36838461/50000000) (imul_py (-756146321/1000000000) (-7558257147/10000000000) pt113.2 hd9.1 (by norm_num)) (imul_px (-190564947/10000000000) (190564947/10000000000) pt113.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (632105799/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1691054753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7752028157/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-36838461/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1258976381/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1394299783/10000000000) := imul_nn (1258976381/10000000000) (1394299783/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-319583123/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1467436381/10000000000) := imul_px (-319583123/2000000000) (-1467436381/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (663749199/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2305440597/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-160119223/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (154273173/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp205 rp206 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (819029517577649227/25600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (334711/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1245/2048) (15991/524288) (by norm_num) hx10
  have hc10r : (8030412151/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1047829801/1250000000) := cos_encl2 _ (1245/2048) (isub (8030412151/10000000000) (1047829801/1250000000) (imul_nn (8204616253/10000000000) (4104217153/5000000000) pt116.1 hd10.1 (by norm_num)) (imul_px (-87102051/5000000000) (87102051/5000000000) pt116.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729257731/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (596189337/1000000000) := sin_encl2 _ (1245/2048) (iadd (2729257731/5000000000) (596189337/1000000000) (imul_nn (5708876091/10000000000) (5711532741/10000000000) pt116.2 hd10.1 (by norm_num)) (imul_px (-250360629/10000000000) (250360629/10000000000) pt116.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8030412151/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047829801/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729257731/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (596189337/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (92521463/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1601884239/10000000000) := imul_nn (92521463/625000000) (1601884239/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1006234453/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (142411353/1250000000) := imul_nn (1006234453/10000000000) (142411353/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1403920903/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (976831209/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (102819169/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (144783717/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp207 rp208 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (4264656742670236369/128000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (996815/524288) (1030193/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3959/2048) (16689/524288) (by norm_num) hx11
  have hc11r : (-768399327/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3244895909/10000000000) := cos_encl2 _ (3959/2048) (isub (-768399327/2000000000) (-3244895909/10000000000) (imul_py (-886086027/2500000000) (-885637109/2500000000) pt119.1 hd11.1 (by norm_num)) (imul_px (-297652527/10000000000) (297652527/10000000000) pt119.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1846649747/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4731815713/5000000000) := sin_encl2 _ (3959/2048) (iadd (1846649747/2000000000) (4731815713/5000000000) (imul_nn (467303569/500000000) (9350808781/10000000000) pt119.2 hd11.1 (by norm_num)) (imul_nx (-22564529/2000000000) (22564529/2000000000) pt119.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-768399327/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3244895909/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1846649747/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4731815713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-685577233/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-69716833/1250000000) := imul_px (-685577233/10000000000) (-69716833/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (793508179/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1688718357/10000000000) := imul_nn (793508179/5000000000) (1688718357/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2122264573/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (837397543/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (224081837/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3136555527/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1352589/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2812281/16777216) := rpow_mid 12 (by norm_num) rp209 rp210 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (8838812953292583091/256000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3261787/1048576) (3330725/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3219/1024) (34469/1048576) (by norm_num) hx12
  have hc12r : (-10000625717/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999393289/1000000000) := cos_encl2 _ (3219/1024) (isub (-10000625717/10000000000) (-999393289/1000000000) (imul_py (-9999980753/10000000000) (-4997288927/5000000000) pt122.1 hd12.1 (by norm_num)) (imul_nx (-161241/2500000000) (161241/2500000000) pt122.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-69668339/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309111643/10000000000) := sin_encl2 _ (3219/1024) (iadd (-69668339/2000000000) (309111643/10000000000) (imul_py (-19620327/10000000000) (-784389/400000000) pt122.2 hd12.1 (by norm_num)) (imul_nx (-41090171/1250000000) (41090171/1250000000) pt122.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10000625717/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-999393289/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-69668339/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (309111643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-838177493/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1611433469/10000000000) := imul_px (-838177493/5000000000) (-1611433469/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-58390781/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (51814843/10000000000) := imul_px (-58390781/10000000000) (51814843/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (445909587/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1738156703/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (346852783/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (318837037/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2550747/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2655055/16777216) := rpow_mid 13 (by norm_num) rp211 rp212 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (9123524864487350643/256000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4499265/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4359/1024) (35649/1048576) (by norm_num) hx13
  have hc13r : (-2352447087/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-40917437/100000000) := cos_encl2 _ (4359/1024) (isub (-2352447087/5000000000) (-40917437/100000000) (imul_py (-879918047/2000000000) (-4397047639/10000000000) pt125.1 hd13.1 (by norm_num)) (imul_nx (-305303939/10000000000) (305303939/10000000000) pt125.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9129753721/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-353016539/400000000) := sin_encl2 _ (4359/1024) (iadd (-9129753721/10000000000) (-353016539/400000000) (imul_py (-4490089247/5000000000) (-4487494351/5000000000) pt125.2 hd13.1 (by norm_num)) (imul_nx (-149575227/10000000000) (149575227/10000000000) pt125.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2352447087/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-40917437/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9129753721/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-353016539/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-744566489/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-311046927/5000000000) := imul_px (-744566489/10000000000) (-311046927/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-722408243/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-670891909/5000000000) := imul_px (-722408243/5000000000) (-670891909/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-149328451/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1116062849/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (289447429/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (230823319/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-313892677/10000000000) (41998627/5000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (4021736347/10000000000) (25706143847/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-9679364357/10000000000) (-4043610051/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-5971520687/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (17702920999/10000000000) := iadd (-5971520687/10000000000) (17702920999/10000000000) (iadd (370784367/1000000000) (25790141101/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4157572401/10000000000) (15536597571/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-129838117/2500000000) (-76884473/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-9391307159/5000000000) (-8721594817/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (6681250853/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (34838564357/10000000000) := isub (6681250853/5000000000) (34838564357/10000000000) (isub (-510085991/1250000000) (16055950039/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (47/64) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (165243679/10000000000) (104704663/5000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-20113143563/10000000000) (-18643457189/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-4986974971/2500000000) (-18434047863/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5182517237/5000000000) (-4321851247/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (178205663/5000000000) (406354637/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-10771389111/10000000000) (-450005691/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-258178711/1250000000) (-1909179687/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-48499489069/250000000) (-1932489166259/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (30394287109/5000000000) (32627105713/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (4808758533/400000000) (72222188589/5000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-1885607209/2000000000) (-203912813/250000000) hwi hi13 (by norm_num)
  have hZ := iadd (1384886591/125000000) (68143932329/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-485860991/1000000000) (-3781619841/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (129649134587/5000000000) (140145722739/5000000000) hw hi13 (by norm_num)
  have hZI := isub (-71287513847/2500000000) (-52615977803/2000000000) g3 g4 (by norm_num)
  have hPR2 : (791140299/2000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (285505111/100000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3206934729/2000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (38537849369/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (791140299/2000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3206934729/2000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (23/32) (47/64) (14255/1024) (2655055/16777216) (791140299/2000000000) (3206934729/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (47/64) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-17/64) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1260553/2097152) := rpow_mid 2 (by norm_num) rp213 rp214 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (1232762260624206399/128000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1764805/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6875/2048) (4805/524288) (by norm_num) hx2
  have hc2r : (-9788619401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1949808461/2000000000) := cos_encl2 _ (6875/2048) (isub (-9788619401/10000000000) (-1949808461/2000000000) (imul_py (-2442258997/2500000000) (-4884312859/5000000000) pt92.1 hd2.1 (by norm_num)) (imul_nx (-19583413/10000000000) (19583413/10000000000) pt92.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-89053457/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023591981/5000000000) := sin_encl2 _ (6875/2048) (iadd (-89053457/400000000) (-1023591981/5000000000) (imul_py (-267100633/1250000000) (-2136715323/10000000000) pt92.2 hd2.1 (by norm_num)) (imul_nx (-89531361/10000000000) (89531361/10000000000) pt92.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9788619401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1949808461/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-89053457/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1023591981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-45966631/78125000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5796813889/10000000000) := imul_px (-45966631/78125000) (-5796813889/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-669101491/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1217262583/10000000000) := imul_px (-669101491/5000000000) (-1217262583/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (32158369/78125000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4203186111/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-669101491/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1217262583/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7487453/16777216) := rpow_mid 3 (by norm_num) rp215 rp216 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (1953881955394576073/128000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (714985/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1389/512) (3817/262144) (by norm_num) hx3
  have hc3r : (-1144448521/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033569097/10000000000) := cos_encl2 _ (1389/512) (isub (-1144448521/1250000000) (-9033569097/10000000000) (imul_py (-9095060703/10000000000) (-4547048281/5000000000) pt95.1 hd3.1 (by norm_num)) (imul_px (-12105493/2000000000) (12105493/2000000000) pt95.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1006008823/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4289336847/10000000000) := sin_encl2 _ (1389/512) (iadd (1006008823/2500000000) (4289336847/10000000000) (imul_nn (2078232869/5000000000) (4156906401/10000000000) pt95.2 hd3.1 (by norm_num)) (imul_nx (-66215223/5000000000) (66215223/5000000000) pt95.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1144448521/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033569097/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1006008823/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4289336847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4086019761/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-495368407/1250000000) := imul_px (-4086019761/10000000000) (-495368407/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (882654433/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (478568793/2500000000) := imul_nn (882654433/5000000000) (478568793/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (30251471/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (48047771/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (106776471/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (697012589/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3030765/8388608) := rpow_mid 4 (by norm_num) rp217 rp218 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (2465524521250066803/128000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (235393/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (441/1024) (9601/524288) (by norm_num) hx4
  have hc4r : (900891379/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832667401/2000000000) := cos_encl2 _ (441/1024) (isub (900891379/1000000000) (1832667401/2000000000) (imul_nn (70979403/78125000) (9086887211/10000000000) pt98.1 hd4.1 (by norm_num)) (imul_px (-38224897/5000000000) (38224897/5000000000) pt98.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2003820003/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4341146413/10000000000) := sin_encl2 _ (441/1024) (iadd (2003820003/5000000000) (4341146413/10000000000) (imul_nn (4174043213/10000000000) (2087371603/5000000000) pt98.2 hd4.1 (by norm_num)) (imul_px (-166403207/10000000000) (166403207/10000000000) pt98.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (900891379/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832667401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2003820003/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4341146413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3185130619/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1655335491/5000000000) := imul_nn (3185130619/10000000000) (1655335491/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (141691409/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (78421799/500000000) := imul_nn (141691409/1000000000) (78421799/500000000) hp4 hs4 (by norm_num)
  have hS4 : (321538209/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3550909837/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (922009987/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2265448569/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5145339/16777216) := rpow_mid 5 (by norm_num) rp219 rp220 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (5724770654524775019/256000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841733/524288) (1864123/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3619/1024) (11195/524288) (by norm_num) hx5
  have hc5r : (-9320915457/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-572214149/625000000) := cos_encl2 _ (3619/1024) (isub (-9320915457/10000000000) (-572214149/625000000) (imul_py (-1154903007/1250000000) (-1847423557/2000000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-81691401/10000000000) (81691401/10000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2011541061/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-113363873/312500000) := sin_encl2 _ (3619/1024) (iadd (-2011541061/5000000000) (-113363873/312500000) (imul_py (-1912899557/5000000000) (-119528967/312500000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-3082547/156250000) (3082547/156250000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9320915457/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-572214149/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2011541061/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-113363873/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1429297621/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1369054777/5000000000) := imul_px (-1429297621/5000000000) (-1369054777/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-61691169/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-27122949/250000000) := imul_px (-61691169/500000000) (-27122949/250000000) hp5 hs5 (by norm_num)
  have hS5 : (11149589/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (812800283/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (305098297/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1180530609/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4500547/16777216) := rpow_mid 6 (by norm_num) rp221 rp222 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (6373288432040869397/256000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6389549/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12431/2048) (24877/1048576) (by norm_num) hx6
  have hc6r : (4860130573/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4911741593/5000000000) := cos_encl2 _ (12431/2048) (isub (4860130573/5000000000) (4911741593/5000000000) (imul_nn (1221312117/1250000000) (2443311849/2500000000) pt104.1 hd6.1 (by norm_num)) (imul_nx (-5023579/1000000000) (5023579/1000000000) pt104.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2349325601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1884997779/10000000000) := sin_encl2 _ (12431/2048) (iadd (-2349325601/10000000000) (-1884997779/10000000000) (imul_py (-1058729823/5000000000) (-1058431867/5000000000) pt104.2 hd6.1 (by norm_num)) (imul_px (-46373191/2000000000) (46373191/2000000000) pt104.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860130573/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4911741593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2349325601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1884997779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (633875897/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2635183799/10000000000) := imul_nn (633875897/2500000000) (2635183799/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-157553707/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-19667861/400000000) := imul_px (-157553707/2500000000) (-19667861/400000000) hp6 hs6 (by norm_num)
  have hS6 : (723072609/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1723992041/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-10009117/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (172208521/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4018845/16777216) := rpow_mid 7 (by norm_num) rp223 rp224 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (6921602400186426103/256000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1997291/1048576) (2051605/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1977/1024) (27157/1048576) (by norm_num) hx7
  have hc7r : (-1881951903/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65558481/200000000) := cos_encl2 _ (1977/1024) (isub (-1881951903/5000000000) (-65558481/200000000) (imul_py (-704300889/2000000000) (-3520323411/10000000000) pt107.1 hd7.1 (by norm_num)) (imul_px (-242399361/10000000000) (242399361/10000000000) pt107.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4632545967/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4725318649/5000000000) := sin_encl2 _ (1977/1024) (iadd (4632545967/5000000000) (4725318649/5000000000) (imul_nn (1169536893/1250000000) (1169929261/1250000000) pt107.2 hd7.1 (by norm_num)) (imul_nx (-9120321/1000000000) (9120321/1000000000) pt107.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1881951903/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-65558481/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4632545967/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4725318649/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-901612401/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-152336887/2000000000) := imul_px (-901612401/10000000000) (-152336887/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2152910259/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2263822941/10000000000) := imul_nn (2152910259/10000000000) (2263822941/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (398135607/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2686299647/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (85315681/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (118106281/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 8 (by norm_num) rp225 rp226 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (7396573563751850857/256000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (4000395/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7757/2048) (28811/1048576) (by norm_num) hx8
  have hc8r : (-1630071861/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7816529733/10000000000) := cos_encl2 _ (7757/2048) (isub (-1630071861/2000000000) (-7816529733/10000000000) (imul_py (-319398063/400000000) (-7981937463/10000000000) pt110.1 hd8.1 (by norm_num)) (imul_nx (-16540773/1000000000) (16540773/1000000000) pt110.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6239409333/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22649777/39062500) := sin_encl2 _ (7757/2048) (iadd (-6239409333/10000000000) (-22649777/39062500) (imul_py (-3010006161/5000000000) (-6017739923/10000000000) pt110.2 hd8.1 (by norm_num)) (imul_nx (-219397011/10000000000) (219397011/10000000000) pt110.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1630071861/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7816529733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6239409333/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-22649777/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-176998827/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1643221933/10000000000) := imul_px (-176998827/1000000000) (-1643221933/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1354993187/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-609475341/5000000000) := imul_px (-1354993187/10000000000) (-609475341/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (44137953/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (521538857/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (388949419/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1733706343/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3341553/16777216) := rpow_mid 9 (by norm_num) rp227 rp228 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (1953881955395401297/64000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658809/1048576) (5719879/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1389/256) (30535/1048576) (by norm_num) hx9
  have hc9r : (632105799/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1691054753/2500000000) := cos_encl2 _ (1389/256) (isub (632105799/1000000000) (1691054753/2500000000) (imul_nn (3270625583/5000000000) (1636006459/2500000000) pt113.1 hd9.1 (by norm_num)) (imul_nx (-27524147/1250000000) (27524147/1250000000) pt113.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7752028157/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-36838461/50000000) := sin_encl2 _ (1389/256) (iadd (-7752028157/10000000000) (-36838461/50000000) (imul_py (-756146321/1000000000) (-7558257147/10000000000) pt113.2 hd9.1 (by norm_num)) (imul_px (-190564947/10000000000) (190564947/10000000000) pt113.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (632105799/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1691054753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7752028157/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-36838461/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (24329743/200000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (84202723/625000000) := imul_nn (24329743/200000000) (84202723/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-1543987569/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-354477957/2500000000) := imul_px (-1543987569/10000000000) (-354477957/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (287435383/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1195160641/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-766088731/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (63158903/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3092753/16777216) := rpow_mid 10 (by norm_num) rp229 rp230 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (819029517577649227/25600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (334711/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1245/2048) (15991/524288) (by norm_num) hx10
  have hc10r : (8030412151/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1047829801/1250000000) := cos_encl2 _ (1245/2048) (isub (8030412151/10000000000) (1047829801/1250000000) (imul_nn (8204616253/10000000000) (4104217153/5000000000) pt116.1 hd10.1 (by norm_num)) (imul_px (-87102051/5000000000) (87102051/5000000000) pt116.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729257731/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (596189337/1000000000) := sin_encl2 _ (1245/2048) (iadd (2729257731/5000000000) (596189337/1000000000) (imul_nn (5708876091/10000000000) (5711532741/10000000000) pt116.2 hd10.1 (by norm_num)) (imul_px (-250360629/10000000000) (250360629/10000000000) pt116.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8030412151/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047829801/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729257731/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (596189337/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (178503791/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1545276051/10000000000) := imul_nn (178503791/1250000000) (1545276051/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (485337831/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (219805999/2000000000) := imul_nn (485337831/5000000000) (219805999/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2865207243/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3935597333/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (204586931/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (141482451/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2883683/16777216) := rpow_mid 11 (by norm_num) rp231 rp232 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (4264656742670236369/128000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (996815/524288) (1030193/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3959/2048) (16689/524288) (by norm_num) hx11
  have hc11r : (-768399327/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3244895909/10000000000) := cos_encl2 _ (3959/2048) (isub (-768399327/2000000000) (-3244895909/10000000000) (imul_py (-886086027/2500000000) (-885637109/2500000000) pt119.1 hd11.1 (by norm_num)) (imul_px (-297652527/10000000000) (297652527/10000000000) pt119.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1846649747/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4731815713/5000000000) := sin_encl2 _ (3959/2048) (iadd (1846649747/2000000000) (4731815713/5000000000) (imul_nn (467303569/500000000) (9350808781/10000000000) pt119.2 hd11.1 (by norm_num)) (imul_nx (-22564529/2000000000) (22564529/2000000000) pt119.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-768399327/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3244895909/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1846649747/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4731815713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-660365843/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-268612301/5000000000) := imul_px (-660365843/10000000000) (-268612301/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2445849/16000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (325323499/2000000000) := imul_nn (2445849/16000000) (325323499/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (11024207/50000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3398372731/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (433310639/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (608288401/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2705183/16777216) := rpow_mid 12 (by norm_num) rp233 rp234 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (8838812953292583091/256000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3261787/1048576) (3330725/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3219/1024) (34469/1048576) (by norm_num) hx12
  have hc12r : (-10000625717/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999393289/1000000000) := cos_encl2 _ (3219/1024) (isub (-10000625717/10000000000) (-999393289/1000000000) (imul_py (-9999980753/10000000000) (-4997288927/5000000000) pt122.1 hd12.1 (by norm_num)) (imul_nx (-161241/2500000000) (161241/2500000000) pt122.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-69668339/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309111643/10000000000) := sin_encl2 _ (3219/1024) (iadd (-69668339/2000000000) (309111643/10000000000) (imul_py (-19620327/10000000000) (-784389/400000000) pt122.2 hd12.1 (by norm_num)) (imul_nx (-41090171/1250000000) (41090171/1250000000) pt122.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10000625717/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-999393289/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-69668339/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (309111643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-161251561/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1550065423/10000000000) := imul_px (-161251561/1000000000) (-1550065423/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-7020891/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (49841617/10000000000) := imul_px (-7020891/1250000000) (49841617/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (59232579/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (462076827/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (419268857/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1545641811/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-490956629/10000000000) (-148081447/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (11651088471/5000000000) (1344795167/312500000) hT hI12 (by norm_num)
  have e3 := icmul (-483754683/250000000) (-4650196269/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (3461032993/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (24284578821/10000000000) := iadd (3461032993/10000000000) (24284578821/10000000000) (iadd (22811220313/10000000000) (42885363897/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8230089199/10000000000) (6432524579/2500000000) hT hS12 (by norm_num)
  have f2 := imul_py (-821122213/10000000000) (-419268857/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (-21062673/312500000) (149524851/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (2012814663/2500000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5445045213/2000000000) := isub (2012814663/2500000000) (5445045213/2000000000) (isub (1081169757/1250000000) (26551220529/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (47/64) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (15/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (77503271/2000000000) (428324459/10000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-156379377/2000000000) (693840089/10000000000) hT hi12 (by norm_num)
  have hY := iadd (-39438053/1000000000) (280541137/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5611916509/2500000000) (-21537432459/10000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (-661959/500000000) (7459697/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-2246258543/1000000000) (-21524193279/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-51/256) (-47/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-484976580143/2500000000) (-241551990509/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (32565307617/5000000000) (17401123047/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (11981484427/400000000) (312812922387/10000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-390948443/10000000000) (69384009/2000000000) hwi hi12 (by norm_num)
  have hZ := iadd (37393270279/1250000000) (2446561269/78125000) g1 g2 (by norm_num)
  have g3 := imul_px (-5611916509/5000000000) (-2019134293/2000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (-1933761357/2000000000) (5447948331/5000000000) hw hi12 (by norm_num)
  have hZI := isub (-276496621/125000000) (-10671617/250000000) g3 g4 (by norm_num)
  have hPR2 : (4977354623/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (13328245107/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (18659746057/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (19226777221/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4977354623/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (18659746057/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (47/64) (3/4) (14255/1024) (2705183/16777216) (4977354623/10000000000) (18659746057/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (47/64)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-17/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp189 rp190 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (988081305886874457/102400000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3529167/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (27/8) (9777/1048576) (by norm_num) hx2
  have hc2r : (-4875202733/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2426712637/2500000000) := cos_encl2 _ (27/8) (isub (-4875202733/5000000000) (-2426712637/2500000000) (imul_py (-486441973/500000000) (-4864208277/5000000000) pt163.1 hd2.1 (by norm_num)) (imul_nx (-10783003/5000000000) (10783003/5000000000) pt163.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403650543/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-555531291/2500000000) := sin_encl2 _ (27/8) (iadd (-2403650543/10000000000) (-555531291/2500000000) (imul_py (-3700701/16000000) (-1156418791/5000000000) pt163.2 hd2.1 (by norm_num)) (imul_nx (-45356209/5000000000) (45356209/5000000000) pt163.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4875202733/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2426712637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403650543/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-555531291/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5924578573/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2917288187/5000000000) := imul_px (-5924578573/10000000000) (-2917288187/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-292103063/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-66783551/500000000) := imul_px (-292103063/2000000000) (-66783551/500000000) hp2 hs2 (by norm_num)
  have hS2 : (4075421427/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2082711813/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-292103063/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-66783551/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp191 rp192 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (1566071817495062239/102400000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1429801/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5615/2048) (7639/524288) (by norm_num) hx3
  have hc3r : (-579234359/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-572082643/625000000) := cos_encl2 _ (5615/2048) (isub (-579234359/625000000) (-572082643/625000000) (imul_py (-9211024873/10000000000) (-9210047159/10000000000) pt164.1 hd3.1 (by norm_num)) (imul_px (-56724871/10000000000) (56724871/10000000000) pt164.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758581813/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (100685217/250000000) := sin_encl2 _ (5615/2048) (iadd (3758581813/10000000000) (100685217/250000000) (imul_nn (1946394311/5000000000) (3893201871/10000000000) pt164.2 hd3.1 (by norm_num)) (imul_nx (-134206809/10000000000) (134206809/10000000000) pt164.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-579234359/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-572082643/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758581813/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (100685217/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4207688163/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4085005799/10000000000) := imul_px (-4207688163/10000000000) (-4085005799/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (26209453/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (914249969/5000000000) := imul_nn (26209453/156250000) (914249969/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-8266671/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (80417827/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (216889677/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (246414459/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp193 rp194 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (1976162611775074629/102400000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (509257/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (957/2048) (19273/1048576) (by norm_num) hx4
  have hc4r : (2210910261/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9010741221/10000000000) := cos_encl2 _ (957/2048) (isub (2210910261/2500000000) (9010741221/10000000000) (imul_nn (8926437099/10000000000) (4463972583/5000000000) pt165.1 hd4.1 (by norm_num)) (imul_px (-16559211/2000000000) (16559211/2000000000) pt165.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4339783497/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (933747723/2000000000) := sin_encl2 _ (957/2048) (iadd (4339783497/10000000000) (933747723/2000000000) (imul_nn (1125970151/2500000000) (1126160377/2500000000) pt165.2 hd4.1 (by norm_num)) (imul_px (-164097107/10000000000) (164097107/10000000000) pt165.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2210910261/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9010741221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4339783497/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (933747723/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3195163683/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3326825733/10000000000) := imul_nn (3195163683/10000000000) (3326825733/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1567942271/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1723729423/10000000000) := imul_nn (1567942271/10000000000) (1723729423/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3062896947/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (85181089/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (446207987/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2216558341/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp195 rp196 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (4588507488346959117/204800000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (931991/262144) (943209/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7325/2048) (5609/262144) (by norm_num) hx5
  have hc5r : (-2289649173/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8976159353/10000000000) := cos_encl2 _ (7325/2048) (isub (-2289649173/2500000000) (-8976159353/10000000000) (imul_py (-453420797/500000000) (-1813268021/2000000000) pt166.1 hd5.1 (by norm_num)) (imul_nx (-5636297/625000000) (5636297/625000000) pt166.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-440874977/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2009858889/5000000000) := sin_encl2 _ (7325/2048) (iadd (-440874977/1000000000) (-2009858889/5000000000) (imul_py (-2107358083/5000000000) (-2106875691/5000000000) pt166.2 hd5.1 (by norm_num)) (imul_nx (-48508401/2500000000) (48508401/2500000000) pt166.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2289649173/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8976159353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-440874977/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2009858889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2880344579/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2752860659/10000000000) := imul_px (-2880344579/10000000000) (-2752860659/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1386535397/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1232790383/10000000000) := imul_px (-1386535397/10000000000) (-1232790383/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (11409523/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (654382901/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (398296551/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (491883979/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp197 rp198 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (5108306246766521971/204800000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389333/1048576) (6439339/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (783/128) (25003/1048576) (by norm_num) hx6
  have hc6r : (2455083941/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9901939903/10000000000) := cos_encl2 _ (783/128) (isub (2455083941/2500000000) (9901939903/10000000000) (imul_nn (1971947189/2000000000) (4931269861/5000000000) pt167.1 hd6.1 (by norm_num)) (imul_nx (-39400181/10000000000) (39400181/10000000000) pt167.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-471883633/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416725811/10000000000) := sin_encl2 _ (783/128) (iadd (-471883633/2500000000) (-1416725811/10000000000) (imul_py (-413091261/2500000000) (-1651895299/10000000000) pt167.2 hd6.1 (by norm_num)) (imul_px (-14698093/625000000) (14698093/625000000) pt167.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2455083941/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9901939903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-471883633/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1416725811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (658584141/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (136582273/500000000) := imul_nn (658584141/2500000000) (136582273/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-520713637/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-190020621/5000000000) := imul_px (-520713637/10000000000) (-190020621/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (704222233/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3386028361/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-61208543/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (150931679/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp199 rp200 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (5547789834954034529/204800000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2051091/1048576) (2105325/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4059/2048) (27117/1048576) (by norm_num) hx7
  have hc7r : (-4233578083/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1879063571/5000000000) := cos_encl2 _ (4059/2048) (isub (-4233578083/10000000000) (-1879063571/5000000000) (imul_py (-999130203/2500000000) (-3995184413/10000000000) pt168.1 hd7.1 (by norm_num)) (imul_px (-237057271/10000000000) (237057271/10000000000) pt168.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906025063/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9270022219/10000000000) := sin_encl2 _ (4059/2048) (iadd (906025063/1000000000) (9270022219/10000000000) (imul_nn (4581801901/5000000000) (9166669047/10000000000) pt168.2 hd7.1 (by norm_num)) (imul_nx (-25838293/2500000000) (25838293/2500000000) pt168.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4233578083/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1879063571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906025063/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9270022219/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1045426721/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-900227527/10000000000) := imul_px (-1045426721/10000000000) (-900227527/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2170306303/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2289110711/10000000000) := imul_nn (2170306303/10000000000) (2289110711/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1771462211/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1242900417/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2047889217/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2892837427/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp201 rp202 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (5928487835326546751/204800000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4000089/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7869/2048) (28839/1048576) (by norm_num) hx8
  have hc8r : (-3910641861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7463742901/10000000000) := cos_encl2 _ (7869/2048) (isub (-3910641861/5000000000) (-7463742901/10000000000) (imul_py (-1528791763/2000000000) (-238783369/312500000) pt169.1 hd8.1 (by norm_num)) (imul_nx (-177324907/10000000000) (177324907/10000000000) pt169.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-832212973/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-623480149/1000000000) := sin_encl2 _ (7869/2048) (iadd (-832212973/1250000000) (-623480149/1000000000) (imul_py (-161186797/250000000) (-3222516697/5000000000) pt169.2 hd8.1 (by norm_num)) (imul_nx (-6569747/312500000) (6569747/312500000) pt169.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3910641861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7463742901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-832212973/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-623480149/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-175461717/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-202609461/1250000000) := imul_px (-175461717/1000000000) (-202609461/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-746790539/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1353990657/10000000000) := imul_px (-746790539/5000000000) (-1353990657/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (16845041/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (432462573/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (554308139/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (153884677/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp203 rp204 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (1566071817495723671/51200000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1429801/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5615/1024) (7639/262144) (by norm_num) hx9
  have hc9r : (6756639407/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3588796759/5000000000) := cos_encl2 _ (5615/1024) (isub (6756639407/10000000000) (3588796759/5000000000) (imul_nn (3482818543/5000000000) (6968595839/10000000000) pt170.1 hd9.1 (by norm_num)) (imul_nx (-208997679/10000000000) (208997679/10000000000) pt170.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1843786007/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6965962531/10000000000) := sin_encl2 _ (5615/1024) (iadd (-1843786007/2500000000) (-6965962531/10000000000) (imul_py (-7172075853/10000000000) (-3584515353/5000000000) pt170.2 hd9.1 (by norm_num)) (imul_px (-8122727/400000000) (8122727/400000000) pt170.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6756639407/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3588796759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1843786007/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6965962531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1345731907/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (73975407/500000000) := imul_nn (1345731907/10000000000) (73975407/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1520228973/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1387423167/10000000000) := imul_px (-1520228973/10000000000) (-1387423167/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (340644237/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1172216643/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-482960417/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (151423603/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp205 rp206 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (656467010012335661/20480000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (334531/524288) (366397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1369/2048) (15933/524288) (by norm_num) hx10
  have hc10r : (306232661/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4018068747/5000000000) := cos_encl2 _ (1369/2048) (isub (306232661/400000000) (4018068747/5000000000) (imul_nn (3922082537/5000000000) (1569557789/2000000000) pt171.1 hd10.1 (by norm_num)) (imul_px (-188348549/10000000000) (188348549/10000000000) pt171.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5956403797/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1287250197/2000000000) := sin_encl2 _ (1369/2048) (iadd (5956403797/10000000000) (1287250197/2000000000) (imul_nn (3097448211/5000000000) (154943959/250000000) pt171.2 hd10.1 (by norm_num)) (imul_px (-1907941/80000000) (1907941/80000000) pt171.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (306232661/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4018068747/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5956403797/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1287250197/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (705644823/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1535669483/10000000000) := imul_nn (705644823/5000000000) (1535669483/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1098016257/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (76871151/625000000) := imul_nn (1098016257/10000000000) (76871151/625000000) hp10 hs10 (by norm_num)
  have hS10 : (1386933297/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3880102769/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (132095423/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1381362019/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp207 rp208 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (3418199711372742167/102400000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1030187/524288) (1063381/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4089/2048) (16597/524288) (by norm_num) hx11
  have hc11r : (-4418662811/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3839996861/10000000000) := cos_encl2 _ (4089/2048) (isub (-4418662811/10000000000) (-3839996861/10000000000) (imul_py (-516295577/1250000000) (-258018441/625000000) pt172.1 hd11.1 (by norm_num)) (imul_px (-57659639/2000000000) (57659639/2000000000) pt172.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4485914877/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4618948407/5000000000) := sin_encl2 _ (4089/2048) (iadd (4485914877/5000000000) (4618948407/5000000000) (imul_nn (1137822709/1250000000) (142299139/156250000) pt172.2 hd11.1 (by norm_num)) (imul_nx (-65375959/5000000000) (65375959/5000000000) pt172.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4418662811/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3839996861/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4485914877/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4618948407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-3153917/40000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-26400839/400000000) := imul_px (-3153917/40000000) (-26400839/400000000) hp11 hc11 (by norm_num)
  have hi11 : (771041753/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (824218803/5000000000) := imul_nn (771041753/5000000000) (824218803/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (124086709/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1610040897/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1674178929/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (24238397/80000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1352589/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2812281/16777216) := rpow_mid 12 (by norm_num) rp209 rp210 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (7084468858542916613/204800000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1699619/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1643/512) (17187/524288) (by norm_num) hx12
  have hc12r : (-499968787/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1989972807/2000000000) := cos_encl2 _ (1643/512) (isub (-499968787/500000000) (-1989972807/2000000000) (imul_py (-9977300373/10000000000) (-4985969701/5000000000) pt173.1 hd12.1 (by norm_num)) (imul_nx (-22075367/10000000000) (22075367/10000000000) pt173.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-200095819/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-345973501/10000000000) := sin_encl2 _ (1643/512) (iadd (-200095819/2000000000) (-345973501/10000000000) (imul_py (-134681443/2000000000) (-673045381/10000000000) pt173.2 hd12.1 (by norm_num)) (imul_nx (-8176797/250000000) (8176797/250000000) pt173.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-499968787/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1989972807/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-200095819/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-345973501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1676145459/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-320865551/2000000000) := imul_px (-1676145459/10000000000) (-320865551/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-167705319/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-55785173/10000000000) := imul_px (-167705319/10000000000) (-55785173/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (61848377/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1615754039/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (150647361/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (743503613/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2550747/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2655055/16777216) := rpow_mid 13 (by norm_num) rp211 rp212 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (7312670618120167749/204800000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2249367/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (1107/256) (17769/524288) (by norm_num) hx13
  have hc13r : (-4098656537/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-173453893/500000000) := cos_encl2 _ (1107/256) (isub (-4098656537/10000000000) (-173453893/500000000) (imul_py (-946238523/2500000000) (-756556061/2000000000) pt174.1 hd13.1 (by norm_num)) (imul_nx (-62740489/2000000000) (62740489/2000000000) pt174.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9384310129/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4561218643/5000000000) := sin_encl2 _ (1107/256) (iadd (-9384310129/10000000000) (-4561218643/5000000000) (imul_py (-2314007921/2500000000) (-9250715731/10000000000) pt174.2 hd13.1 (by norm_num)) (imul_nx (-25655689/2000000000) (25655689/2000000000) pt174.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4098656537/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-173453893/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9384310129/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4561218643/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-324313597/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-527426001/10000000000) := imul_px (-324313597/5000000000) (-527426001/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1485100957/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1386942239/10000000000) := imul_px (-1485100957/10000000000) (-1386942239/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-339385309/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (544164019/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (21372653/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1587072213/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2415637/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1258667/8388608) := rpow_mid 14 (by norm_num) rp235 rp236 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (94049405584130329/2560000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2826829/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10971/2048) (18253/524288) (by norm_num) hx14
  have hc14r : (5726402943/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143322659/5000000000) := cos_encl2 _ (10971/2048) (isub (5726402943/10000000000) (3143322659/5000000000) (imul_nn (1501175873/2500000000) (6008344769/10000000000) pt175.1 hd14.1 (by norm_num)) (imul_nx (-278300549/10000000000) (278300549/10000000000) pt175.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8202914149/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3889855297/5000000000) := sin_encl2 _ (10971/2048) (iadd (-8202914149/10000000000) (-3889855297/5000000000) (imul_py (-7993734619/10000000000) (-1997222531/2500000000) pt175.2 hd14.1 (by norm_num)) (imul_px (-20917953/1000000000) (20917953/1000000000) pt175.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5726402943/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3143322659/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8202914149/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3889855297/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (164901147/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (943278433/10000000000) := imul_nn (164901147/2000000000) (943278433/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-307701151/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1120147511/10000000000) := imul_px (-307701151/2500000000) (-1120147511/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (242560213/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2031606471/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1209431951/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (233462351/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-14284733/250000000) (-128860113/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-4217067169/2500000000) (3256161423/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (1154308029/1000000000) (6602949031/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-2948288853/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (3917872159/2000000000) := iadd (-2948288853/5000000000) (3917872159/2000000000) (iadd (-4359914499/2500000000) (6383462733/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (337665609/500000000) (28335355097/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-131322573/10000000000) (340152737/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-2153908057/1250000000) (-7841032577/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (22095224597/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (22848971063/5000000000) := isub (22095224597/10000000000) (22848971063/5000000000) (isub (6413159443/10000000000) (2846667767/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (47/64) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-13264853/500000000) (-43801867/2000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-3433271749/2000000000) (-3118691947/2000000000) hT hi14 (by norm_num)
  have hY := iadd (-3486331161/2000000000) (-1581246907/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5738930299/5000000000) (822259679/625000000) hT hr14 (by norm_num)
  have v2 := imul_nx (148769591/5000000000) (69232759/2000000000) hM hi14 (by norm_num)
  have hYI := isub (11131696803/10000000000) (6429307841/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-258178711/1250000000) (-1909179687/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-243415951729/1250000000) (-969911656379/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7612991333/1250000000) (32688903809/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-45921803503/2500000000) (-1279516357/80000000) hw hr14 (by norm_num)
  have g2 := imul_px (-4023365331/5000000000) (-3411069317/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-95866972337/5000000000) (-166761683259/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5021564011/10000000000) (6166947593/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (54322206389/2500000000) (239677979261/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-938625661/40000000) (-211121877963/10000000000) g3 g4 (by norm_num)
  have hPR2 : (217095837/2500000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (27312559631/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14269152379/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (971885397/250000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (217095837/2500000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14269152379/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (23/32) (47/64) (7141/512) (1258667/8388608) (217095837/2500000000) (14269152379/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

end RB2_H_c103
end EM

#print axioms EM.RB2_H_c103.tile0
#print axioms EM.RB2_H_c103.tile1
#print axioms EM.RB2_H_c103.tile2
#print axioms EM.RB2_H_c103.tile3
#print axioms EM.RB2_H_c103.tile4
#print axioms EM.RB2_H_c103.tile5
#print axioms EM.RB2_H_c103.tile6
#print axioms EM.RB2_H_c103.tile7
#print axioms EM.RB2_H_c103.tile8
#print axioms EM.RB2_H_c103.tile9
