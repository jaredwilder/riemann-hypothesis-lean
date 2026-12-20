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
namespace RB2_H_c104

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

theorem pt0 : ((-486441973/500000000) ≤ Real.cos (27/8) ∧ Real.cos (27/8) ≤ (-9728839459/10000000000)) ∧ ((-3700701/16000000) ≤ Real.sin (27/8) ∧ Real.sin (27/8) ≤ (-578234531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 48 64 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (1260553/2097152) :=
  rpow_hi 2 (by norm_num) (47/64) 47 64 (1260553/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9211024873/10000000000) ≤ Real.cos (5615/2048) ∧ Real.cos (5615/2048) ≤ (-1151378109/1250000000)) ∧ ((389320187/1000000000) ≤ Real.sin (5615/2048) ∧ Real.sin (5615/2048) ≤ (3893201871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 48 64 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (7487453/16777216) :=
  rpow_hi 3 (by norm_num) (47/64) 47 64 (7487453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1785589033/2000000000) ≤ Real.cos (957/2048) ∧ Real.cos (957/2048) ≤ (4463972583/5000000000)) ∧ ((4504641507/10000000000) ≤ Real.sin (957/2048) ∧ Real.sin (957/2048) ≤ (1126160377/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 48 64 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3030765/8388608) :=
  rpow_hi 4 (by norm_num) (47/64) 47 64 (3030765/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-453420797/500000000) ≤ Real.cos (7325/2048) ∧ Real.cos (7325/2048) ≤ (-9068415939/10000000000)) ∧ ((-2107358083/5000000000) ≤ Real.sin (7325/2048) ∧ Real.sin (7325/2048) ≤ (-842943233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 48 64 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (5145339/16777216) :=
  rpow_hi 5 (by norm_num) (47/64) 47 64 (5145339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9862539721/10000000000) ≤ Real.cos (783/128) ∧ Real.cos (783/128) ≤ (4931269861/5000000000)) ∧ ((-413091261/2500000000) ≤ Real.sin (783/128) ∧ Real.sin (783/128) ≤ (-1652365043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 48 64 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (4500547/16777216) :=
  rpow_hi 6 (by norm_num) (47/64) 47 64 (4500547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-999130203/2500000000) ≤ Real.cos (4059/2048) ∧ Real.cos (4059/2048) ≤ (-3996520811/10000000000)) ∧ ((4583334523/5000000000) ≤ Real.sin (4059/2048) ∧ Real.sin (4059/2048) ≤ (9166669047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 48 64 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (4018845/16777216) :=
  rpow_hi 7 (by norm_num) (47/64) 47 64 (4018845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1528791763/2000000000) ≤ Real.cos (7869/2048) ∧ Real.cos (7869/2048) ≤ (-3821979407/5000000000)) ∧ ((-161186797/250000000) ≤ Real.sin (7869/2048) ∧ Real.sin (7869/2048) ≤ (-6447471879/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 48 64 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (56929/262144) :=
  rpow_hi 8 (by norm_num) (47/64) 47 64 (56929/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3484297919/5000000000) ≤ Real.cos (5615/1024) ∧ Real.cos (5615/1024) ≤ (6968595839/10000000000)) ∧ ((-7172075853/10000000000) ≤ Real.sin (5615/1024) ∧ Real.sin (5615/1024) ≤ (-1793018963/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 48 64 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3341553/16777216) :=
  rpow_hi 9 (by norm_num) (47/64) 47 64 (3341553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((490486809/625000000) ≤ Real.cos (1369/2048) ∧ Real.cos (1369/2048) ≤ (1569557789/2000000000)) ∧ ((6197758359/10000000000) ≤ Real.sin (1369/2048) ∧ Real.sin (1369/2048) ≤ (154943959/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 48 64 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3092753/16777216) :=
  rpow_hi 10 (by norm_num) (47/64) 47 64 (3092753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-516295577/1250000000) ≤ Real.cos (4089/2048) ∧ Real.cos (4089/2048) ≤ (-826072923/2000000000)) ∧ ((1821428979/2000000000) ≤ Real.sin (4089/2048) ∧ Real.sin (4089/2048) ≤ (142299139/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 48 64 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (2883683/16777216) :=
  rpow_hi 11 (by norm_num) (47/64) 47 64 (2883683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9977300373/10000000000) ≤ Real.cos (1643/512) ∧ Real.cos (1643/512) ≤ (-2494325093/2500000000)) ∧ ((-134681443/2000000000) ≤ Real.sin (1643/512) ∧ Real.sin (1643/512) ≤ (-336703607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 12 (by norm_num) (3/4) 48 64 (2602157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (2705183/16777216) :=
  rpow_hi 12 (by norm_num) (47/64) 47 64 (2705183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9696309001/10000000000) ≤ Real.cos (1735/512) ∧ Real.cos (1735/512) ≤ (-9696309/10000000)) ∧ ((-1222864647/5000000000) ≤ Real.sin (1735/512) ∧ Real.sin (1735/512) ≤ (-2445729293/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (45/64) 45 64 (10305239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 44 64 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-1858867707/2000000000) ≤ Real.cos (1415/512) ∧ Real.cos (1415/512) ≤ (-4647169267/5000000000)) ∧ ((230617981/625000000) ≤ Real.sin (1415/512) ∧ Real.sin (1415/512) ≤ (3689887697/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (45/64) 45 64 (968621/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 44 64 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1760289861/2000000000) ≤ Real.cos (1013/2048) ∧ Real.cos (1013/2048) ≤ (4400724653/5000000000)) ∧ ((1186762669/2500000000) ≤ Real.sin (1013/2048) ∧ Real.sin (1013/2048) ≤ (4747050677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (45/64) 45 64 (1582473/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 44 64 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-8930103541/10000000000) ≤ Real.cos (3695/1024) ∧ Real.cos (3695/1024) ≤ (-446505177/500000000)) ∧ ((-4500361181/10000000000) ≤ Real.sin (3695/1024) ∧ Real.sin (3695/1024) ≤ (-225018059/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (45/64) 45 64 (5410737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 44 64 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((30982889/31250000) ≤ Real.cos (1575/256) ∧ Real.cos (1575/256) ≤ (9914524481/10000000000)) ∧ ((-1304685527/10000000000) ≤ Real.sin (1575/256) ∧ Real.sin (1575/256) ≤ (-652342763/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (45/64) 45 64 (4759727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 44 64 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4342659397/10000000000) ≤ Real.cos (4137/2048) ∧ Real.cos (4137/2048) ≤ (-1085664849/2500000000)) ∧ ((9007847099/10000000000) ≤ Real.sin (4137/2048) ∧ Real.sin (4137/2048) ≤ (90078471/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (45/64) 45 64 (533851/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 44 64 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-3686578561/5000000000) ≤ Real.cos (7953/2048) ∧ Real.cos (7953/2048) ≤ (-7373157121/10000000000)) ∧ ((-337774163/500000000) ≤ Real.sin (7953/2048) ∧ Real.sin (7953/2048) ≤ (-6755483259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (45/64) 45 64 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 44 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((3636797881/5000000000) ≤ Real.cos (11319/2048) ∧ Real.cos (11319/2048) ≤ (7273595763/10000000000)) ∧ ((-343128273/500000000) ≤ Real.sin (11319/2048) ∧ Real.sin (11319/2048) ≤ (-6862565459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (45/64) 45 64 (3579051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 44 64 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((7558354481/10000000000) ≤ Real.cos (731/1024) ∧ Real.cos (731/1024) ≤ (3779177241/5000000000)) ∧ ((6547616171/10000000000) ≤ Real.sin (731/1024) ∧ Real.sin (731/1024) ≤ (1636904043/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (45/64) 45 64 (3323491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 44 64 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-4450113/9765625) ≤ Real.cos (2093/1024) ∧ Real.cos (2093/1024) ≤ (-4556915711/10000000000)) ∧ ((278168043/312500000) ≤ Real.sin (2093/1024) ∧ Real.sin (2093/1024) ≤ (8901377377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (45/64) 45 64 (3108067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 44 64 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-9931973333/10000000000) ≤ Real.cos (6673/2048) ∧ Real.cos (6673/2048) ≤ (-2482993333/2500000000)) ∧ ((-1164433653/10000000000) ≤ Real.sin (6673/2048) ∧ Real.sin (6673/2048) ≤ (-291108413/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (45/64) 45 64 (2923615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((12:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3039367/16777216) :=
  rpow_hi 12 (by norm_num) (11/16) 44 64 (3039367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-3310244073/10000000000) ≤ Real.cos (35/8) ∧ Real.cos (35/8) ≤ (-413780509/1250000000)) ∧ ((-2359055481/2500000000) ≤ Real.sin (35/8) ∧ Real.sin (35/8) ≤ (-9436221923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (45/64) 45 64 (1381809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((13:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2876631/16777216) :=
  rpow_hi 13 (by norm_num) (11/16) 44 64 (2876631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((401099857/625000000) ≤ Real.cos (5539/1024) ∧ Real.cos (5539/1024) ≤ (6417597713/10000000000)) ∧ ((-7669057283/10000000000) ≤ Real.sin (5539/1024) ∧ Real.sin (5539/1024) ≤ (-3834528641/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (45/64) 45 64 (2623301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((14:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (683435/4194304) :=
  rpow_hi 14 (by norm_num) (11/16) 44 64 (683435/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((4980269547/5000000000) ≤ Real.cos (91/1024) ∧ Real.cos (91/1024) ≤ (1992107819/2000000000)) ∧ ((11093783/125000000) ≤ Real.sin (91/1024) ∧ Real.sin (91/1024) ≤ (887502641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2499081/16777216) ≤ (((15:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (45/64) 45 64 (2499081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((15:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2607099/16777216) :=
  rpow_hi 15 (by norm_num) (11/16) 44 64 (2607099/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-9673202181/10000000000) ≤ Real.cos (6959/2048) ∧ Real.cos (6959/2048) ≤ (-483660109/500000000)) ∧ ((-507115749/2000000000) ≤ Real.sin (6959/2048) ∧ Real.sin (6959/2048) ≤ (-316947343/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-4672827193/5000000000) ≤ Real.cos (5689/2048) ∧ Real.cos (5689/2048) ≤ (-1869130877/2000000000)) ∧ ((711582577/2000000000) ≤ Real.sin (5689/2048) ∧ Real.sin (5689/2048) ≤ (1778956443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((68080121/78125000) ≤ Real.cos (525/1024) ∧ Real.cos (525/1024) ≤ (8714255489/10000000000)) ∧ ((4905277899/10000000000) ≤ Real.sin (525/1024) ∧ Real.sin (525/1024) ≤ (49052779/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-1766730439/2000000000) ≤ Real.cos (7433/2048) ∧ Real.cos (7433/2048) ≤ (-4416826097/5000000000)) ∧ ((-1171713193/2500000000) ≤ Real.sin (7433/2048) ∧ Real.sin (7433/2048) ≤ (-4686852771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((9942377267/10000000000) ≤ Real.cos (1581/256) ∧ Real.cos (1581/256) ≤ (2485594317/2500000000)) ∧ ((-1071976807/10000000000) ≤ Real.sin (1581/256) ∧ Real.sin (1581/256) ≤ (-535988403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-142946641/312500000) ≤ Real.cos (2095/1024) ∧ Real.cos (2095/1024) ≤ (-4574292511/10000000000)) ∧ ((4446230089/5000000000) ≤ Real.sin (2095/1024) ∧ Real.sin (2095/1024) ≤ (8892460179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-7182307053/10000000000) ≤ Real.cos (4005/1024) ∧ Real.cos (4005/1024) ≤ (-1795576763/2500000000)) ∧ ((-6958050403/10000000000) ≤ Real.sin (4005/1024) ∧ Real.sin (4005/1024) ≤ (-3479025201/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((373574873/500000000) ≤ Real.cos (11379/2048) ∧ Real.cos (11379/2048) ≤ (7471497461/10000000000)) ∧ ((-6646557433/10000000000) ≤ Real.sin (11379/2048) ∧ Real.sin (11379/2048) ≤ (-830819679/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((1839175657/2500000000) ≤ Real.cos (381/512) ∧ Real.cos (381/512) ≤ (7356702629/10000000000)) ∧ ((169334961/250000000) ≤ Real.sin (381/512) ∧ Real.sin (381/512) ≤ (6773398441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-2418543881/5000000000) ≤ Real.cos (4251/2048) ∧ Real.cos (4251/2048) ≤ (-4837087761/10000000000)) ∧ ((8752290099/10000000000) ≤ Real.sin (4251/2048) ∧ Real.sin (4251/2048) ≤ (87522901/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-4944285717/5000000000) ≤ Real.cos (1685/512) ∧ Real.cos (1685/512) ≤ (-9888571433/10000000000)) ∧ ((-297735117/2000000000) ≤ Real.sin (1685/512) ∧ Real.sin (1685/512) ≤ (-5815139/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-149525303/500000000) ≤ Real.cos (9029/2048) ∧ Real.cos (9029/2048) ≤ (-2990506059/10000000000)) ∧ ((-9542372531/10000000000) ≤ Real.sin (9029/2048) ∧ Real.sin (9029/2048) ≤ (-954237253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((667955893/1000000000) ≤ Real.cos (11149/2048) ∧ Real.cos (11149/2048) ≤ (6679558931/10000000000)) ∧ ((-7442008633/10000000000) ≤ Real.sin (11149/2048) ∧ Real.sin (11149/2048) ≤ (-930251079/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((2480646063/2500000000) ≤ Real.cos (255/2048) ∧ Real.cos (255/2048) ≤ (9922584253/10000000000)) ∧ ((124190247/1000000000) ≤ Real.sin (255/2048) ∧ Real.sin (255/2048) ≤ (1241902471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((5183474727/10000000000) ≤ Real.cos (2101/2048) ∧ Real.cos (2101/2048) ≤ (647934341/1250000000)) ∧ ((1710340197/2000000000) ≤ Real.sin (2101/2048) ∧ Real.sin (2101/2048) ≤ (4275850493/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (1194105/8388608) ≤ (((16:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (45/64) 45 64 (1194105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((16:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2493951/16777216) :=
  rpow_hi 16 (by norm_num) (11/16) 44 64 (2493951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((-2972033049/10000000000) ≤ Real.cos (3835/2048) ∧ Real.cos (3835/2048) ≤ (-371504131/1250000000)) ∧ ((2387035551/2500000000) ≤ Real.sin (3835/2048) ∧ Real.sin (3835/2048) ≤ (1909628441/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (572137/4194304) ≤ (((17:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (45/64) 45 64 (572137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((17:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2392141/16777216) :=
  rpow_hi 17 (by norm_num) (11/16) 44 64 (2392141/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 46 64 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((2:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2576311/4194304) :=
  rpow_hi 2 (by norm_num) (45/64) 45 64 (2576311/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 46 64 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((3:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (7748973/16777216) :=
  rpow_hi 3 (by norm_num) (45/64) 45 64 (7748973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 46 64 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((4:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (6329897/16777216) :=
  rpow_hi 4 (by norm_num) (45/64) 45 64 (6329897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 46 64 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((5:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2705371/8388608) :=
  rpow_hi 5 (by norm_num) (45/64) 45 64 (2705371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 46 64 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((6:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (1189933/4194304) :=
  rpow_hi 6 (by norm_num) (45/64) 45 64 (1189933/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 46 64 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((7:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (4270813/16777216) :=
  rpow_hi 7 (by norm_num) (45/64) 45 64 (4270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 46 64 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((8:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (3888079/16777216) :=
  rpow_hi 8 (by norm_num) (45/64) 45 64 (3888079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (23/32) 46 64 (3458261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((9:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (223691/1048576) :=
  rpow_hi 9 (by norm_num) (45/64) 45 64 (223691/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (23/32) 46 64 (3206045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((10:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (415437/2097152) :=
  rpow_hi 10 (by norm_num) (45/64) 45 64 (415437/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (23/32) 46 64 (2993771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((11:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (388509/2097152) :=
  rpow_hi 11 (by norm_num) (45/64) 45 64 (388509/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (23/32) 46 64 (703069/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((12:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (730905/4194304) :=
  rpow_hi 12 (by norm_num) (45/64) 45 64 (730905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (23/32) 46 64 (1327525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((13:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2763623/16777216) :=
  rpow_hi 13 (by norm_num) (45/64) 45 64 (2763623/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (23/32) 46 64 (2517329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((14:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (1311653/8388608) :=
  rpow_hi 14 (by norm_num) (45/64) 45 64 (1311653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((-2412315701/2500000000) ≤ Real.cos (3489/1024) ∧ Real.cos (3489/1024) ≤ (-9649262803/10000000000)) ∧ ((-2625209963/10000000000) ≤ Real.sin (3489/1024) ∧ Real.sin (3489/1024) ≤ (-1312604981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-375870709/400000000) ≤ Real.cos (5719/2048) ∧ Real.cos (5719/2048) ≤ (-2349191931/2500000000)) ∧ ((342063683/1000000000) ≤ Real.sin (5719/2048) ∧ Real.sin (5719/2048) ≤ (3420636831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((8621744799/10000000000) ≤ Real.cos (17/32) ∧ Real.cos (17/32) ≤ (10777181/12500000)) ∧ ((1266528637/2500000000) ≤ Real.sin (17/32) ∧ Real.sin (17/32) ≤ (5066114549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-4365463603/5000000000) ≤ Real.cos (7477/2048) ∧ Real.cos (7477/2048) ≤ (-1746185441/2000000000)) ∧ ((-1218885509/2500000000) ≤ Real.sin (7477/2048) ∧ Real.sin (7477/2048) ≤ (-975108407/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((2491294279/2500000000) ≤ Real.cos (12697/2048) ∧ Real.cos (12697/2048) ≤ (9965177117/10000000000)) ∧ ((-16676271/200000000) ≤ Real.sin (12697/2048) ∧ Real.sin (12697/2048) ≤ (-833813549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-4798578967/10000000000) ≤ Real.cos (2121/1024) ∧ Real.cos (2121/1024) ≤ (-2399289483/5000000000)) ∧ ((2193365563/2500000000) ≤ Real.sin (2121/1024) ∧ Real.sin (2121/1024) ≤ (8773462253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-3494693351/5000000000) ≤ Real.cos (4033/1024) ∧ Real.cos (4033/1024) ≤ (-6989386701/10000000000)) ∧ ((-7151816101/10000000000) ≤ Real.sin (4033/1024) ∧ Real.sin (4033/1024) ≤ (-71518161/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((3829924367/5000000000) ≤ Real.cos (5719/1024) ∧ Real.cos (5719/1024) ≤ (1531969747/2000000000)) ∧ ((-1285717191/2000000000) ≤ Real.sin (5719/1024) ∧ Real.sin (5719/1024) ≤ (-3214292977/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((3572446811/5000000000) ≤ Real.cos (1587/2048) ∧ Real.cos (1587/2048) ≤ (7144893623/10000000000)) ∧ ((6996463043/10000000000) ≤ Real.sin (1587/2048) ∧ Real.sin (1587/2048) ≤ (1749115761/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-2556193867/5000000000) ≤ Real.cos (1079/512) ∧ Real.cos (1079/512) ≤ (-5112387733/10000000000)) ∧ ((4297193609/5000000000) ≤ Real.sin (1079/512) ∧ Real.sin (1079/512) ≤ (8594387219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-1229323391/1250000000) ≤ Real.cos (6807/2048) ∧ Real.cos (6807/2048) ≤ (-9834587127/10000000000)) ∧ ((-1811324387/10000000000) ≤ Real.sin (6807/2048) ∧ Real.sin (6807/2048) ≤ (-905662193/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-2662667589/10000000000) ≤ Real.cos (9099/2048) ∧ Real.cos (9099/2048) ≤ (-665666897/2500000000)) ∧ ((-75304639/78125000) ≤ Real.sin (9099/2048) ∧ Real.sin (9099/2048) ≤ (-9638993791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((1733373251/2500000000) ≤ Real.cos (2805/512) ∧ Real.cos (2805/512) ≤ (1386698601/2000000000)) ∧ ((-7206016567/10000000000) ≤ Real.sin (2805/512) ∧ Real.sin (2805/512) ≤ (-3603008283/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((4936011889/5000000000) ≤ Real.cos (41/256) ∧ Real.cos (41/256) ≤ (9872023779/10000000000)) ∧ ((1594724589/10000000000) ≤ Real.sin (41/256) ∧ Real.sin (41/256) ≤ (159472459/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((4866896677/10000000000) ≤ Real.cos (17/16) ∧ Real.cos (17/16) ≤ (2433448339/5000000000)) ∧ ((8735749351/10000000000) ≤ Real.sin (17/16) ∧ Real.sin (17/16) ≤ (1091968669/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-3324231153/10000000000) ≤ Real.cos (3911/2048) ∧ Real.cos (3911/2048) ≤ (-207764447/625000000)) ∧ ((9431303581/10000000000) ≤ Real.sin (3911/2048) ∧ Real.sin (3911/2048) ≤ (4715651791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-962449293/1000000000) ≤ Real.cos (6997/2048) ∧ Real.cos (6997/2048) ≤ (-9624492929/10000000000)) ∧ ((-2714615233/10000000000) ≤ Real.sin (6997/2048) ∧ Real.sin (6997/2048) ≤ (-42415863/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-2361466193/2500000000) ≤ Real.cos (5749/2048) ∧ Real.cos (5749/2048) ≤ (-9445864771/10000000000)) ∧ ((8206567/25000000) ≤ Real.sin (5749/2048) ∧ Real.sin (5749/2048) ≤ (3282626801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((1705763257/2000000000) ≤ Real.cos (1125/2048) ∧ Real.cos (1125/2048) ≤ (4264408143/5000000000)) ∧ ((81578801/156250000) ≤ Real.sin (1125/2048) ∧ Real.sin (1125/2048) ≤ (1044208653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-8626643007/10000000000) ≤ Real.cos (235/64) ∧ Real.cos (235/64) ≤ (-4313321503/5000000000)) ∧ ((-1264442329/2500000000) ≤ Real.sin (235/64) ∧ Real.sin (235/64) ≤ (-1011553863/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((499099047/500000000) ≤ Real.cos (12745/2048) ∧ Real.cos (12745/2048) ≤ (9981980941/10000000000)) ∧ ((-60004709/1000000000) ≤ Real.sin (12745/2048) ∧ Real.sin (12745/2048) ≤ (-600047089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-200959779/400000000) ≤ Real.cos (4295/2048) ∧ Real.cos (4295/2048) ≤ (-2511997237/5000000000)) ∧ ((864635643/1000000000) ≤ Real.sin (4295/2048) ∧ Real.sin (4295/2048) ≤ (8646356431/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-6791240847/10000000000) ≤ Real.cos (4061/1024) ∧ Real.cos (4061/1024) ≤ (-3395620423/5000000000)) ∧ ((-3670117429/5000000000) ≤ Real.sin (4061/1024) ∧ Real.sin (4061/1024) ≤ (-7340234857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((784184327/1000000000) ≤ Real.cos (11497/2048) ∧ Real.cos (11497/2048) ≤ (7841843271/10000000000)) ∧ ((-6205279537/10000000000) ≤ Real.sin (11497/2048) ∧ Real.sin (11497/2048) ≤ (-387829971/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((3464922579/5000000000) ≤ Real.cos (1649/2048) ∧ Real.cos (1649/2048) ≤ (6929845159/10000000000)) ∧ ((3604762339/5000000000) ≤ Real.sin (1649/2048) ∧ Real.sin (1649/2048) ≤ (7209524679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-5378422543/10000000000) ≤ Real.cos (1095/512) ∧ Real.cos (1095/512) ≤ (-2689211271/5000000000)) ∧ ((8430454967/10000000000) ≤ Real.sin (1095/512) ∧ Real.sin (1095/512) ≤ (1053806871/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-1954015637/2000000000) ≤ Real.cos (3437/1024) ∧ Real.cos (3437/1024) ≤ (-1221259773/1250000000)) ∧ ((-2132034773/10000000000) ≤ Real.sin (3437/1024) ∧ Real.sin (3437/1024) ≤ (-533008693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-23364667/100000000) ≤ Real.cos (573/128) ∧ Real.cos (573/128) ≤ (-2336466699/10000000000)) ∧ ((-9723215691/10000000000) ≤ Real.sin (573/128) ∧ Real.sin (573/128) ≤ (-972321569/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((897811627/1250000000) ≤ Real.cos (2823/512) ∧ Real.cos (2823/512) ≤ (7182493017/10000000000)) ∧ ((-6957858441/10000000000) ≤ Real.sin (2823/512) ∧ Real.sin (2823/512) ≤ (-173946461/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((613057619/625000000) ≤ Real.cos (401/2048) ∧ Real.cos (401/2048) ≤ (1961784381/2000000000)) ∧ ((1945520773/10000000000) ≤ Real.sin (401/2048) ∧ Real.sin (401/2048) ≤ (972760387/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((2274070723/5000000000) ≤ Real.cos (1125/1024) ∧ Real.cos (1125/1024) ≤ (4548141447/10000000000)) ∧ ((8905863763/10000000000) ≤ Real.sin (1125/1024) ∧ Real.sin (1125/1024) ≤ (2226465941/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-735278653/2000000000) ≤ Real.cos (997/512) ∧ Real.cos (997/512) ≤ (-229774579/625000000)) ∧ ((9299684541/10000000000) ≤ Real.sin (997/512) ∧ Real.sin (997/512) ≤ (4649842271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-4615901331/5000000000) ≤ Real.cos (2813/1024) ∧ Real.cos (2813/1024) ≤ (-9231802661/10000000000)) ∧ ((3843672673/10000000000) ≤ Real.sin (2813/1024) ∧ Real.sin (2813/1024) ≤ (1921836337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (549599/4194304) ≤ (((18:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (45/64) 45 64 (549599/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((18:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2299961/16777216) :=
  rpow_hi 18 (by norm_num) (11/16) 44 64 (2299961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (1197771/8388608) ≤ (((15:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (23/32) 46 64 (1197771/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((15:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (1249543/8388608) :=
  rpow_hi 15 (by norm_num) (45/64) 45 64 (1249543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-4842125711/5000000000) ≤ Real.cos (3475/1024) ∧ Real.cos (3475/1024) ≤ (-9684251421/10000000000)) ∧ ((-2493045209/10000000000) ≤ Real.sin (3475/1024) ∧ Real.sin (3475/1024) ≤ (-311630651/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (47/64) 47 64 (10084419/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 46 64 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((-4659672509/5000000000) ≤ Real.cos (2837/1024) ∧ Real.cos (2837/1024) ≤ (-9319345017/10000000000)) ∧ ((3626266459/10000000000) ≤ Real.sin (2837/1024) ∧ Real.sin (2837/1024) ≤ (181313323/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (47/64) 47 64 (935931/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 46 64 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((547314447/625000000) ≤ Real.cos (129/256) ∧ Real.cos (129/256) ≤ (8757031153/10000000000)) ∧ ((482849929/1000000000) ≤ Real.sin (129/256) ∧ Real.sin (129/256) ≤ (4828499291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (47/64) 47 64 (6061525/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 46 64 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((-8881245509/10000000000) ≤ Real.cos (1853/512) ∧ Real.cos (1853/512) ≤ (-2220311377/2500000000)) ∧ ((-4596028527/10000000000) ≤ Real.sin (1853/512) ∧ Real.sin (1853/512) ≤ (-2298014263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (47/64) 47 64 (2572667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 46 64 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((1985826529/2000000000) ≤ Real.cos (789/128) ∧ Real.cos (789/128) ≤ (4964566323/5000000000)) ∧ ((-37137899/312500000) ≤ Real.sin (789/128) ∧ Real.sin (789/128) ≤ (-1188412767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (47/64) 47 64 (2250271/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 46 64 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-4461034367/10000000000) ≤ Real.cos (1041/512) ∧ Real.cos (1041/512) ≤ (-2230517183/5000000000)) ∧ ((8949814097/10000000000) ≤ Real.sin (1041/512) ∧ Real.sin (1041/512) ≤ (4474907049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (47/64) 47 64 (502355/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 46 64 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((-7280110791/10000000000) ≤ Real.cos (7981/2048) ∧ Real.cos (7981/2048) ≤ (-728011079/1000000000)) ∧ ((-6855653643/10000000000) ≤ Real.sin (7981/2048) ∧ Real.sin (7981/2048) ≤ (-3427826821/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (47/64) 47 64 (3643451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 46 64 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt179 : ((737333767/1000000000) ≤ Real.cos (11349/2048) ∧ Real.cos (11349/2048) ≤ (7373337671/10000000000)) ∧ ((-6755286197/10000000000) ≤ Real.sin (11349/2048) ∧ Real.sin (11349/2048) ≤ (-1688821549/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp180 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (47/64) 47 64 (835387/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 46 64 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt182 : ((1864595743/2500000000) ≤ Real.cos (1493/2048) ∧ Real.cos (1493/2048) ≤ (7458382973/10000000000)) ∧ ((6661270407/10000000000) ≤ Real.sin (1493/2048) ∧ Real.sin (1493/2048) ≤ (832658801/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp183 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (47/64) 47 64 (773187/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((10:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1603025/8388608) :=
  rpow_hi 10 (by norm_num) (23/32) 46 64 (1603025/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt185 : ((-4695437821/10000000000) ≤ Real.cos (2109/1024) ∧ Real.cos (2109/1024) ≤ (-234771891/500000000)) ∧ ((4414545947/5000000000) ≤ Real.sin (2109/1024) ∧ Real.sin (2109/1024) ≤ (1765818379/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp186 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (47/64) 47 64 (1441839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((11:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (187111/1048576) :=
  rpow_hi 11 (by norm_num) (23/32) 46 64 (187111/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt188 : ((-9911921967/10000000000) ≤ Real.cos (3353/1024) ∧ Real.cos (3353/1024) ≤ (-4955960983/5000000000)) ∧ ((-662156123/5000000000) ≤ Real.sin (3353/1024) ∧ Real.sin (3353/1024) ≤ (-264862449/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp189 : (1352589/8388608) ≤ (((12:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (47/64) 47 64 (1352589/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((12:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2812281/16777216) :=
  rpow_hi 12 (by norm_num) (23/32) 46 64 (2812281/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((-3148504977/10000000000) ≤ Real.cos (8995/2048) ∧ Real.cos (8995/2048) ≤ (-196781561/625000000)) ∧ ((-9491412773/10000000000) ≤ Real.sin (8995/2048) ∧ Real.sin (8995/2048) ≤ (-2372853193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (2550747/16777216) ≤ (((13:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (47/64) 47 64 (2550747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((13:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2655055/16777216) :=
  rpow_hi 13 (by norm_num) (23/32) 46 64 (2655055/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((261908687/400000000) ≤ Real.cos (11113/2048) ∧ Real.cos (11113/2048) ≤ (818464647/1250000000)) ∧ ((-7558266983/10000000000) ≤ Real.sin (11113/2048) ∧ Real.sin (11113/2048) ≤ (-3779133491/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (2415637/16777216) ≤ (((14:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (47/64) 47 64 (2415637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((14:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1258667/8388608) :=
  rpow_hi 14 (by norm_num) (23/32) 46 64 (1258667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((9943400449/10000000000) ≤ Real.cos (109/1024) ∧ Real.cos (109/1024) ≤ (198868009/200000000)) ∧ ((1062444113/10000000000) ≤ Real.sin (109/1024) ∧ Real.sin (109/1024) ≤ (531222057/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (1148147/8388608) ≤ (((15:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (47/64) 47 64 (1148147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((15:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2395547/16777216) :=
  rpow_hi 15 (by norm_num) (23/32) 46 64 (2395547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (47/64) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-17/64) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1260553/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (988081305886874457/102400000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3529167/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (27/8) (9777/1048576) (by norm_num) hx2
  have hc2r : (-4875202733/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2426712637/2500000000) := cos_encl2 _ (27/8) (isub (-4875202733/5000000000) (-2426712637/2500000000) (imul_py (-486441973/500000000) (-4864208277/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-10783003/5000000000) (10783003/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403650543/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-555531291/2500000000) := sin_encl2 _ (27/8) (iadd (-2403650543/10000000000) (-555531291/2500000000) (imul_py (-3700701/16000000) (-1156418791/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-45356209/5000000000) (45356209/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4875202733/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2426712637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403650543/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-555531291/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5860759193/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2885863263/5000000000) := imul_px (-5860759193/10000000000) (-2885863263/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-45149459/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-66064161/500000000) := imul_px (-45149459/312500000) (-66064161/500000000) hp2 hs2 (by norm_num)
  have hS2 : (4139240807/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2114136737/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-45149459/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-66064161/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7487453/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (1566071817495062239/102400000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1429801/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5615/2048) (7639/524288) (by norm_num) hx3
  have hc3r : (-579234359/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-572082643/625000000) := cos_encl2 _ (5615/2048) (isub (-579234359/625000000) (-572082643/625000000) (imul_py (-9211024873/10000000000) (-9210047159/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-56724871/10000000000) (56724871/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758581813/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (100685217/250000000) := sin_encl2 _ (5615/2048) (iadd (3758581813/10000000000) (100685217/250000000) (imul_nn (1946394311/5000000000) (3893201871/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-134206809/10000000000) (134206809/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-579234359/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-572082643/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758581813/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (100685217/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4136076011/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4015481927/10000000000) := imul_px (-4136076011/10000000000) (-4015481927/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1648856761/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1797380043/10000000000) := imul_nn (1648856761/10000000000) (1797380043/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (791199/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (212791547/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (204074073/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (476096823/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3030765/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (1976162611775074629/102400000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (509257/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (957/2048) (19273/1048576) (by norm_num) hx4
  have hc4r : (2210910261/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9010741221/10000000000) := cos_encl2 _ (957/2048) (isub (2210910261/2500000000) (9010741221/10000000000) (imul_nn (8926437099/10000000000) (4463972583/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16559211/2000000000) (16559211/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4339783497/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (933747723/2000000000) := sin_encl2 _ (957/2048) (iadd (4339783497/10000000000) (933747723/2000000000) (imul_nn (1125970151/2500000000) (1126160377/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-164097107/10000000000) (164097107/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2210910261/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9010741221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4339783497/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (933747723/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (195418619/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (813884709/2500000000) := imul_nn (195418619/625000000) (813884709/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (95896531/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1686793517/10000000000) := imul_nn (95896531/625000000) (1686793517/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (31298627/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3468330383/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1738418569/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (108144517/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5145339/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (4588507488346959117/204800000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (931991/262144) (943209/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7325/2048) (5609/262144) (by norm_num) hx5
  have hc5r : (-2289649173/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8976159353/10000000000) := cos_encl2 _ (7325/2048) (isub (-2289649173/2500000000) (-8976159353/10000000000) (imul_py (-453420797/500000000) (-1813268021/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-5636297/625000000) (5636297/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-440874977/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2009858889/5000000000) := sin_encl2 _ (7325/2048) (iadd (-440874977/1000000000) (-2009858889/5000000000) (imul_py (-2107358083/5000000000) (-2106875691/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48508401/2500000000) (48508401/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2289649173/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8976159353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-440874977/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2009858889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-702203583/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1342248119/5000000000) := imul_px (-702203583/2500000000) (-1342248119/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-84506393/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1202175321/10000000000) := imul_px (-84506393/625000000) (-1202175321/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (20065523/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (156766829/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (386316281/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (960715019/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4500547/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (5108306246766521971/204800000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389333/1048576) (6439339/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (783/128) (25003/1048576) (by norm_num) hx6
  have hc6r : (2455083941/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9901939903/10000000000) := cos_encl2 _ (783/128) (isub (2455083941/2500000000) (9901939903/10000000000) (imul_nn (1971947189/2000000000) (4931269861/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-39400181/10000000000) (39400181/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-471883633/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416725811/10000000000) := sin_encl2 _ (783/128) (iadd (-471883633/2500000000) (-1416725811/10000000000) (imul_py (-413091261/2500000000) (-1651895299/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14698093/625000000) (14698093/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2455083941/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9901939903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-471883633/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1416725811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2561607779/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (332028761/1250000000) := imul_nn (2561607779/10000000000) (332028761/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-101267551/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-18477453/500000000) := imul_px (-101267551/2000000000) (-18477453/500000000) hp6 hs6 (by norm_num)
  have hS6 : (2882656147/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3440064233/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-60010737/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (591165959/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4018845/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (5547789834954034529/204800000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2051091/1048576) (2105325/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4059/2048) (27117/1048576) (by norm_num) hx7
  have hc7r : (-4233578083/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1879063571/5000000000) := cos_encl2 _ (4059/2048) (isub (-4233578083/10000000000) (-1879063571/5000000000) (imul_py (-999130203/2500000000) (-3995184413/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-237057271/10000000000) (237057271/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906025063/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9270022219/10000000000) := sin_encl2 _ (4059/2048) (iadd (906025063/1000000000) (9270022219/10000000000) (imul_nn (4581801901/5000000000) (9166669047/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-25838293/2500000000) (25838293/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4233578083/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1879063571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906025063/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9270022219/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-253529759/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-174653647/2000000000) := imul_px (-253529759/2500000000) (-174653647/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2105311709/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1110279037/5000000000) := imul_nn (2105311709/10000000000) (1110279037/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1868537111/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1283397999/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (397058047/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2811724033/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (5928487835326546751/204800000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4000089/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7869/2048) (28839/1048576) (by norm_num) hx8
  have hc8r : (-3910641861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7463742901/10000000000) := cos_encl2 _ (7869/2048) (isub (-3910641861/5000000000) (-7463742901/10000000000) (imul_py (-1528791763/2000000000) (-238783369/312500000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-177324907/10000000000) (177324907/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-832212973/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-623480149/1000000000) := sin_encl2 _ (7869/2048) (iadd (-832212973/1250000000) (-623480149/1000000000) (imul_py (-161186797/250000000) (-3222516697/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-6569747/312500000) (6569747/312500000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3910641861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7463742901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-832212973/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-623480149/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-339704789/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-392264421/2500000000) := imul_px (-339704789/2000000000) (-392264421/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1445832897/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-655352369/5000000000) := imul_px (-1445832897/10000000000) (-655352369/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (85006583/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (498869157/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (269728669/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (300203859/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3341553/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (1566071817495723671/51200000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1429801/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5615/1024) (7639/262144) (by norm_num) hx9
  have hc9r : (6756639407/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3588796759/5000000000) := cos_encl2 _ (5615/1024) (isub (6756639407/10000000000) (3588796759/5000000000) (imul_nn (3482818543/5000000000) (6968595839/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-208997679/10000000000) (208997679/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1843786007/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6965962531/10000000000) := sin_encl2 _ (5615/1024) (iadd (-1843786007/2500000000) (-6965962531/10000000000) (imul_py (-7172075853/10000000000) (-3584515353/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-8122727/400000000) (8122727/400000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6756639407/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3588796759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1843786007/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6965962531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (650157381/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (357394057/2500000000) := imul_nn (650157381/5000000000) (357394057/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-734461387/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-670299491/5000000000) := imul_px (-734461387/5000000000) (-670299491/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (183790991/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1213657271/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-232366359/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (160420313/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3092753/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (656467010012335661/20480000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (334531/524288) (366397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1369/2048) (15933/524288) (by norm_num) hx10
  have hc10r : (306232661/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4018068747/5000000000) := cos_encl2 _ (1369/2048) (isub (306232661/400000000) (4018068747/5000000000) (imul_nn (3922082537/5000000000) (1569557789/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-188348549/10000000000) (188348549/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5956403797/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1287250197/2000000000) := sin_encl2 _ (1369/2048) (iadd (5956403797/10000000000) (1287250197/2000000000) (imul_nn (3097448211/5000000000) (154943959/250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-1907941/80000000) (1907941/80000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (306232661/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4018068747/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5956403797/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1287250197/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (680708411/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (740700613/5000000000) := imul_nn (680708411/5000000000) (740700613/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1059214037/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1186474237/10000000000) := imul_nn (1059214037/10000000000) (1186474237/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (11326979/40000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (488589471/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (129748601/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (26937891/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2883683/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (3418199711372742167/102400000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1030187/524288) (1063381/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4089/2048) (16597/524288) (by norm_num) hx11
  have hc11r : (-4418662811/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3839996861/10000000000) := cos_encl2 _ (4089/2048) (isub (-4418662811/10000000000) (-3839996861/10000000000) (imul_py (-516295577/1250000000) (-258018441/625000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-57659639/2000000000) (57659639/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4485914877/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4618948407/5000000000) := sin_encl2 _ (4089/2048) (iadd (4485914877/5000000000) (4618948407/5000000000) (imul_nn (1137822709/1250000000) (142299139/156250000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-65375959/5000000000) (65375959/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4418662811/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3839996861/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4485914877/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4618948407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-151896749/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-635749449/10000000000) := imul_px (-151896749/2000000000) (-635749449/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (185671891/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1587818027/10000000000) := imul_nn (185671891/1250000000) (1587818027/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (414452201/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3272966319/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1615123729/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2934712577/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2705183/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (7084468858542916613/204800000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1699619/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1643/512) (17187/524288) (by norm_num) hx12
  have hc12r : (-499968787/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1989972807/2000000000) := cos_encl2 _ (1643/512) (isub (-499968787/500000000) (-1989972807/2000000000) (imul_py (-9977300373/10000000000) (-4985969701/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-22075367/10000000000) (22075367/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-200095819/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-345973501/10000000000) := sin_encl2 _ (1643/512) (iadd (-200095819/2000000000) (-345973501/10000000000) (imul_py (-134681443/2000000000) (-673045381/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-8176797/250000000) (8176797/250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-499968787/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1989972807/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-200095819/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-345973501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-806157031/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-308646063/2000000000) := imul_px (-806157031/5000000000) (-308646063/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-80659361/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-6707589/1250000000) := imul_px (-80659361/5000000000) (-6707589/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (459946943/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (432434001/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1453805007/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (576210373/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-459461127/10000000000) (-22997347/2000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (404765437/200000000) (40182795641/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-2418471093/1250000000) (-925938189/500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (431041979/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (10774522563/5000000000) := iadd (431041979/10000000000) (10774522563/5000000000) (iadd (19778810723/10000000000) (20033904453/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (160071867/250000000) (24125087509/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-382639701/5000000000) (-363451251/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (-241978083/1250000000) (-20122767/312500000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (296410179/400000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (1073047663/400000000) := isub (296410179/400000000) (1073047663/400000000) (isub (6766325931/10000000000) (24890366911/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (47/64) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (15/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (192903789/5000000000) (428270923/10000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-2249955067/10000000000) (-747005321/10000000000) hT hi12 (by norm_num)
  have hY := iadd (-1864147489/10000000000) (-159367199/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11243686247/5000000000) (-134269703/62500000) hT hr12 (by norm_num)
  have v2 := imul_nx (6707589/5000000000) (21425143/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-1126511139/500000000) (-10748283829/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-51/256) (-47/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-486813592911/2500000000) (-1939750070571/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2610168457/400000000) (7141/1024) hT h2s (by norm_num)
  have g1 := imul_nx (149674055621/5000000000) (31395856057/1000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-562488767/5000000000) (-43769843/1250000000) hwi hi12 (by norm_num)
  have hZ := iadd (74555783427/2500000000) (156804200913/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-11243686247/10000000000) (-402809109/400000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (2602209247/2500000000) (6282571733/2000000000) hw hi12 (by norm_num)
  have hZI := isub (-2666034057/625000000) (-20479064713/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1330701581/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (4931790999/2000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17862312297/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (18974543619/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1330701581/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (17862312297/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (47/64) (3/4) (7141/512) (2705183/16777216) (1330701581/5000000000) (17862312297/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (2474882008185959487/256000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3548257/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1735/512) (5023/1048576) (by norm_num) hx2
  have hc2r : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9684481957/10000000000) := cos_encl2 _ (1735/512) (isub (-9708024793/10000000000) (-9684481957/10000000000) (imul_py (-9696309001/10000000000) (-9696197749/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_nx (-732237/625000000) (732237/625000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199626471/5000000000) := sin_encl2 _ (1735/512) (iadd (-2492177583/10000000000) (-1199626471/5000000000) (imul_py (-1222864647/5000000000) (-2445701231/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_nx (-46448289/10000000000) (46448289/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9684481957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1199626471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6027994733/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5948597261/10000000000) := imul_px (-6027994733/10000000000) (-5948597261/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-154746549/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-147371739/1000000000) := imul_px (-154746549/1000000000) (-147371739/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (3972005267/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4051402739/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-154746549/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-147371739/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (3922595176686159049/256000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2890153/1048576) (2905687/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1415/512) (7767/1048576) (by norm_num) hx3
  have hc3r : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4633375933/5000000000) := cos_encl2 _ (1415/512) (isub (-9321670229/10000000000) (-4633375933/5000000000) (imul_py (-1858867707/2000000000) (-232352089/250000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-13665847/5000000000) (13665847/5000000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879366307/5000000000) := sin_encl2 _ (1415/512) (iadd (3620941553/10000000000) (1879366307/5000000000) (imul_nn (368978647/1000000000) (3689887697/10000000000) pt36.2 hd3.1 (by norm_num)) (imul_nx (-68844917/10000000000) (68844917/10000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4633375933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1879366307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1094997259/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-856015249/2000000000) := imul_px (-1094997259/2500000000) (-856015249/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (334484103/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1766122083/10000000000) := imul_nn (334484103/2000000000) (1766122083/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-407983769/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-114336753/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4998201/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (292404693/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (4949764016375239539/256000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (528273/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1013/2048) (9617/1048576) (by norm_num) hx4
  have hc4r : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1768997363/2000000000) := cos_encl2 _ (1013/2048) (isub (8757541623/10000000000) (1768997363/2000000000) (imul_nn (2200269783/2500000000) (4400724653/5000000000) pt39.1 hd4.1 (by norm_num)) (imul_px (-43537509/10000000000) (43537509/10000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2413886523/5000000000) := sin_encl2 _ (1013/2048) (iadd (933225731/2000000000) (2413886523/5000000000) (imul_nn (296678189/625000000) (4747050677/10000000000) pt39.2 hd4.1 (by norm_num)) (imul_px (-80722369/10000000000) (80722369/10000000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1768997363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2413886523/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1652070661/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (426276271/1250000000) := imul_nn (1652070661/5000000000) (426276271/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (880244089/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (930680909/5000000000) := imul_nn (880244089/5000000000) (930680909/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2896157553/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1590768331/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1885443203/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2153766511/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (11492996132685245547/512000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3794899/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3695/1024) (11219/1048576) (by norm_num) hx5
  have hc5r : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776288363/2000000000) := cos_encl2 _ (3695/1024) (isub (-8978254131/10000000000) (-1776288363/2000000000) (imul_py (-8930103541/10000000000) (-1785918481/2000000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-4815059/1000000000) (4815059/1000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2202278991/5000000000) := sin_encl2 _ (3695/1024) (iadd (-459590679/1000000000) (-2202278991/5000000000) (imul_py (-4500361181/10000000000) (-4500103591/10000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-95545609/10000000000) (95545609/10000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776288363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2202278991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-92789807/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2864309897/10000000000) := imul_px (-92789807/312500000) (-2864309897/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-379987733/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-710246111/5000000000) := imul_px (-379987733/2500000000) (-710246111/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-73116271/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (63445353/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (365492271/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (733274289/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp46 rp47 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (12794954369750871061/512000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201211/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (1575/256) (389/32768) (by norm_num) hx6
  have hc6r : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2482503211/2500000000) := cos_encl2 _ (1575/256) (isub (1237292187/1250000000) (2482503211/2500000000) (imul_nn (9913825859/10000000000) (9914524481/10000000000) pt45.1 hd6.1 (by norm_num)) (imul_nx (-15488363/10000000000) (15488363/10000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186894921/10000000000) := sin_encl2 _ (1575/256) (iadd (-711192099/5000000000) (-1186894921/10000000000) (imul_py (-1304685527/10000000000) (-163074199/1250000000) pt45.2 hd6.1 (by norm_num)) (imul_px (-117698671/10000000000) (117698671/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2482503211/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186894921/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2808176531/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1448575317/5000000000) := imul_nn (2808176531/10000000000) (1448575317/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-414990529/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-336724269/10000000000) := imul_px (-414990529/10000000000) (-336724269/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (136753013/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3214377399/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-24749129/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (19827501/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (13895744374397320439/512000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104487/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4137/2048) (13657/1048576) (by norm_num) hx7
  have hc7r : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224969891/10000000000) := cos_encl2 _ (4137/2048) (isub (-1114995143/2500000000) (-4224969891/10000000000) (imul_py (-4342659397/10000000000) (-2171145533/5000000000) pt48.1 hd7.1 (by norm_num)) (imul_px (-4692847/400000000) (4692847/400000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (906440733/1000000000) := sin_encl2 _ (4137/2048) (iadd (4475261427/5000000000) (906440733/1000000000) (imul_nn (2251770771/2500000000) (90078471/100000000) pt48.2 hd7.1 (by norm_num)) (imul_nx (-5656023/1000000000) (5656023/1000000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4224969891/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (906440733/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1170383843/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1075508309/10000000000) := imul_px (-1170383843/10000000000) (-1075508309/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2278445041/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (475734623/2000000000) := imul_nn (2278445041/10000000000) (475734623/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1564676417/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (213886909/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2228946783/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (555044627/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (14849292049129032041/512000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057359/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7953/2048) (14577/1048576) (by norm_num) hx8
  have hc8r : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-454908243/625000000) := cos_encl2 _ (7953/2048) (isub (-1493413979/2000000000) (-454908243/625000000) (imul_py (-3686578561/5000000000) (-7372444661/10000000000) pt51.1 hd8.1 (by norm_num)) (imul_nx (-93912773/10000000000) (93912773/10000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1663082747/2500000000) := sin_encl2 _ (7953/2048) (iadd (-1714495689/2500000000) (-1663082747/2500000000) (imul_py (-337774163/500000000) (-1688707621/2500000000) pt51.2 hd8.1 (by norm_num)) (imul_nx (-12812437/1250000000) (12812437/1250000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-454908243/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1663082747/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-27931623/156250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1686779891/10000000000) := imul_px (-27931623/156250000) (-1686779891/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1641807813/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1541659543/10000000000) := imul_px (-1641807813/10000000000) (-1541659543/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-44589491/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (452089199/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (58713897/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (154195449/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp55 rp56 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (3922595176687815761/128000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5779965/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11319/2048) (15363/1048576) (by norm_num) hx9
  have hc9r : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7374141259/10000000000) := cos_encl2 _ (11319/2048) (isub (1793067397/2500000000) (7374141259/10000000000) (imul_nn (1818203771/2500000000) (7273595763/10000000000) pt54.1 hd9.1 (by norm_num)) (imul_nx (-12568187/1250000000) (12568187/1250000000) pt54.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377630637/5000000000) := sin_encl2 _ (11319/2048) (iadd (-6969133083/10000000000) (-3377630637/5000000000) (imul_py (-343128273/500000000) (-6861828897/10000000000) pt54.2 hd9.1 (by norm_num)) (imul_px (-106567623/10000000000) (106567623/10000000000) pt54.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7374141259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377630637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (765023191/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1628058623/10000000000) := imul_nn (765023191/5000000000) (1628058623/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1538641153/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-288217361/2000000000) := imul_px (-1538641153/10000000000) (-288217361/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1307098927/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1040073911/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-951502183/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-207523213/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (1644276014906379851/51200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (45779/65536) (47789/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (731/1024) (1005/65536) (by norm_num) hx10
  have hc10r : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (47867267/62500000) := cos_encl2 _ (731/1024) (isub (7457057513/10000000000) (47867267/62500000) (imul_nn (7557465751/10000000000) (3779177241/5000000000) pt57.1 hd10.1 (by norm_num)) (imul_px (-50204119/5000000000) (50204119/5000000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3331762083/5000000000) := sin_encl2 _ (731/1024) (iadd (1607734573/2500000000) (3331762083/5000000000) (imul_nn (3273423143/5000000000) (1636904043/2500000000) pt57.2 hd10.1 (by norm_num)) (imul_px (-57953997/5000000000) (57953997/5000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (47867267/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3331762083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (73860477/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (24574177/156250000) := imul_nn (73860477/500000000) (24574177/156250000) hp10 hc10 (by norm_num)
  have hi10 : (1273939939/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (34209311/250000000) := imul_nn (1273939939/10000000000) (34209311/250000000) hp10 hs10 (by norm_num)
  have hS10 : (2784308467/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (73057903/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (80609439/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1160849227/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp61 rp62 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (8561685071523238097/256000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126633/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2093/1024) (16599/1048576) (by norm_num) hx11
  have hc11r : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415435591/10000000000) := cos_encl2 _ (2093/1024) (isub (-587228109/1250000000) (-4415435591/10000000000) (imul_py (-4450113/9765625) (-4556344751/10000000000) pt60.1 hd11.1 (by norm_num)) (imul_px (-3522729/250000000) (3522729/250000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1794702707/2000000000) := sin_encl2 _ (2093/1024) (iadd (8828125919/10000000000) (1794702707/2000000000) (imul_nn (8900262077/10000000000) (8901377377/10000000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-36068079/5000000000) (36068079/5000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415435591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1794702707/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-903523991/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-817982533/10000000000) := imul_px (-903523991/10000000000) (-817982533/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (408864123/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1725859303/10000000000) := imul_nn (408864123/2500000000) (1725859303/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (470196119/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2834912617/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (244736781/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (288670853/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp64 rp65 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (17744718386129416883/512000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3433959/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6673/2048) (17383/1048576) (by norm_num) hx12
  have hc12r : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911304919/10000000000) := cos_encl2 _ (6673/2048) (isub (-9951276989/10000000000) (-9911304919/10000000000) (imul_py (-9931973333/10000000000) (-397224343/400000000) pt63.1 hd12.1 (by norm_num)) (imul_nx (-2412957/1250000000) (2412957/1250000000) pt63.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499812083/5000000000) := sin_encl2 _ (6673/2048) (iadd (-1329083133/10000000000) (-499812083/5000000000) (imul_py (-1164433653/10000000000) (-582136823/5000000000) pt63.2 hd12.1 (by norm_num)) (imul_nx (-4116237/250000000) (4116237/250000000) pt63.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9911304919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-499812083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-72111089/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-863577119/5000000000) := imul_px (-72111089/400000000) (-863577119/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-12038861/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-8709777/500000000) := imul_px (-12038861/500000000) (-8709777/500000000) hp12 hs12 (by norm_num)
  have hS12 : (78007251/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1107758379/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (429279257/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (271251299/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (18316303361626137459/512000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1142443/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (35/8) (4437/262144) (by norm_num) hx13
  have hc13r : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-315005419/1000000000) := cos_encl2 _ (35/8) (isub (-346995979/1000000000) (-315005419/1000000000) (imul_py (-3310244073/10000000000) (-3309769907/10000000000) pt66.1 hd13.1 (by norm_num)) (imul_nx (-159715717/10000000000) (159715717/10000000000) pt66.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4689420847/5000000000) := sin_encl2 _ (35/8) (iadd (-9492250493/10000000000) (-4689420847/5000000000) (imul_py (-2359055481/2500000000) (-9434870263/10000000000) pt66.2 hd13.1 (by norm_num)) (imul_nx (-56028569/10000000000) (56028569/10000000000) pt66.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-315005419/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4689420847/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-929627/15625000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-129722751/2500000000) := imul_px (-929627/15625000) (-129722751/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-162754667/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1544924719/10000000000) := imul_px (-162754667/1000000000) (-1544924719/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-516954029/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (4710939/80000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (44785179/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1167588271/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp70 rp71 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (235568854884698239/6400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2826805/524288) (2845131/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5539/1024) (9163/524288) (by norm_num) hx14
  have hc14r : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65516301/100000000) := cos_encl2 _ (5539/1024) (isub (6282585207/10000000000) (65516301/100000000) (imul_nn (3208308797/5000000000) (6417597713/10000000000) pt69.1 hd14.1 (by norm_num)) (imul_nx (-134032387/10000000000) (134032387/10000000000) pt69.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7555725453/10000000000) := sin_encl2 _ (5539/1024) (iadd (-7781217867/10000000000) (-7555725453/10000000000) (imul_py (-7669057283/10000000000) (-7667886037/10000000000) pt69.2 hd14.1 (by norm_num)) (imul_px (-14020073/1250000000) (14020073/1250000000) pt69.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (65516301/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7555725453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (982350829/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (213509241/2000000000) := imul_nn (982350829/10000000000) (213509241/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-253579933/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-236284043/2000000000) := imul_px (-253579933/2000000000) (-236284043/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (290873/6250000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (82820679/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1178329307/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1728993/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2499081/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2607099/16777216) := rpow_mid 15 (by norm_num) rp73 rp74 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (19338186486064176211/512000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74217/1048576) (112151/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (91/1024) (18967/1048576) (by norm_num) hx15
  have hc15r : (4971428079/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988296273/5000000000) := cos_encl2 _ (91/1024) (isub (4971428079/5000000000) (4988296273/5000000000) (imul_nn (9958909609/10000000000) (1992107819/2000000000) pt72.1 hd15.1 (by norm_num)) (imul_px (-16053451/10000000000) (16053451/10000000000) pt72.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (707187823/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1067672267/10000000000) := sin_encl2 _ (91/1024) (iadd (707187823/10000000000) (1067672267/10000000000) (imul_nn (887357449/10000000000) (887502641/10000000000) pt72.2 hd15.1 (by norm_num)) (imul_px (-90084813/5000000000) (90084813/5000000000) pt72.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4971428079/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4988296273/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (707187823/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1067672267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (740528193/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (387578673/2500000000) := imul_nn (740528193/5000000000) (387578673/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (5267023/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (41477789/2500000000) := imul_nn (5267023/500000000) (41477789/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (973226593/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (200420517/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1072988847/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (38019803/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-200420517/2000000000) (-577853289/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-14979406311/10000000000) (2123094117/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (2221584579/1000000000) (1162736019/500000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (3117168447/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (3099995151/1250000000) := iadd (3117168447/5000000000) (3099995151/1250000000) (iadd (-499422153/312500000) (386310207/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (27147699611/10000000000) (55959209/12500000) hT hS15 (by norm_num)
  have f2 := imul_nx (-23762377/5000000000) (67061803/2000000000) hM hI15 (by norm_num)
  have f3 := icmul (15801069/100000000) (124433367/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3040465407/1250000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (21617392527/5000000000) := isub (3040465407/1250000000) (21617392527/5000000000) (isub (6703097649/2500000000) (22407445977/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-242236671/5000000000) (-219844307/5000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (91825711/625000000) (2316194269/10000000000) hT hi15 (by norm_num)
  have hY := iadd (492369017/5000000000) (375301131/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (20656686821/10000000000) (21643089531/10000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-51847237/10000000000) (-31272949/10000000000) hM hi15 (by norm_num)
  have hYI := isub (2068795977/1000000000) (338983387/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-975569344759/5000000000) (-243412899971/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (52302246093/10000000000) (7089290619/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-302487897649/10000000000) (-288406583949/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (275477133/5000000000) (470476961/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-301936943383/10000000000) (-287465630027/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7746257557/10000000000) (4396252561/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-647431351/200000000) (-10256490741/5000000000) hw hi15 (by norm_num)
  have hZI := isub (28259239039/10000000000) (1286377271/312500000) g3 g4 (by norm_num)
  have hPR2 : (1809328301/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (11355280457/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3408312661/2500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (16559747231/5000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1809328301/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3408312661/2500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (11/16) (45/64) (28591/2048) (2607099/16777216) (1809328301/5000000000) (3408312661/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558131/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6959/2048) (4877/1048576) (by norm_num) hx2
  have hc2r : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4830652199/5000000000) := cos_encl2 _ (6959/2048) (isub (-1936999067/2000000000) (-4830652199/5000000000) (imul_py (-9673202181/10000000000) (-604568597/625000000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-5896577/5000000000) (5896577/5000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490560581/10000000000) := sin_encl2 _ (6959/2048) (iadd (-1290284741/5000000000) (-2490560581/10000000000) (imul_py (-507115749/2000000000) (-1267775659/5000000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-44990737/10000000000) (44990737/10000000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4830652199/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490560581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6013695073/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-237374427/400000000) := imul_px (-6013695073/10000000000) (-237374427/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-1602350589/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-305960441/2000000000) := imul_px (-1602350589/10000000000) (-305960441/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3986304927/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (162625573/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1602350589/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-305960441/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2905003/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5689/2048) (7765/1048576) (by norm_num) hx3
  have hc3r : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931905079/1000000000) := cos_encl2 _ (5689/2048) (isub (-9372001731/10000000000) (-931905079/1000000000) (imul_py (-4672827193/5000000000) (-1869079627/2000000000) pt76.1 hd3.1 (by norm_num)) (imul_px (-5269469/2000000000) (5269469/2000000000) pt76.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (906780021/2500000000) := sin_encl2 _ (5689/2048) (iadd (872152033/2500000000) (906780021/2500000000) (imul_nn (355781533/1000000000) (1778956443/5000000000) pt76.2 hd3.1 (by norm_num)) (imul_nx (-34603599/5000000000) (34603599/5000000000) pt76.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-931905079/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (906780021/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-275227399/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-538028973/1250000000) := imul_px (-275227399/625000000) (-538028973/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (402824771/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (42607027/250000000) := imul_nn (402824771/2500000000) (42607027/250000000) hp3 hs3 (by norm_num)
  have hS3 : (-417333457/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-238592459/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1789699/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1395831/80000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (19817771039376064089/1024000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (263913/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (525/1024) (4887/524288) (by norm_num) hx4
  have hc4r : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2189994657/2500000000) := cos_encl2 _ (525/1024) (isub (8668153779/10000000000) (2189994657/2500000000) (imul_nn (4356938459/5000000000) (8714255489/10000000000) pt77.1 hd4.1 (by norm_num)) (imul_px (-45723139/10000000000) (45723139/10000000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (498650533/1000000000) := sin_encl2 _ (525/1024) (iadd (4823837371/10000000000) (498650533/1000000000) (imul_nn (4905064801/10000000000) (49052779/100000000) pt77.2 hd4.1 (by norm_num)) (imul_px (-8122743/1000000000) (8122743/1000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2189994657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (498650533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (102200503/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3377435017/10000000000) := imul_nn (102200503/312500000) (3377435017/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (454997563/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1922561507/10000000000) := imul_nn (454997563/2500000000) (1922561507/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2853082639/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1569421279/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1828938747/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1048520191/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (46015439354376677697/2048000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897213/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7433/2048) (5635/524288) (by norm_num) hx5
  have hc5r : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8782768103/10000000000) := cos_encl2 _ (7433/2048) (isub (-1776805213/2000000000) (-8782768103/10000000000) (imul_py (-1766730439/2000000000) (-8833141973/10000000000) pt78.1 hd5.1 (by norm_num)) (imul_nx (-5037387/1000000000) (5037387/1000000000) pt78.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591638769/10000000000) := sin_encl2 _ (7433/2048) (iadd (-4781796067/10000000000) (-4591638769/10000000000) (imul_py (-1171713193/2500000000) (-292911379/625000000) pt78.2 hd5.1 (by norm_num)) (imul_nx (-18988659/2000000000) (18988659/2000000000) pt78.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8782768103/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4591638769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2938110869/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1416243563/5000000000) := imul_px (-2938110869/10000000000) (-1416243563/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-49419623/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-740413361/5000000000) := imul_px (-49419623/312500000) (-740413361/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-8502823/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (38294429/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (247510811/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (30810683/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp46 rp47 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (51228194984672616511/2048000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3231567/524288) (3244209/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1581/256) (6321/524288) (by norm_num) hx6
  have hc6r : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955301397/10000000000) := cos_encl2 _ (1581/256) (isub (9928730547/10000000000) (9955301397/10000000000) (imul_nn (2485413669/2500000000) (2485594317/2500000000) pt79.1 hd6.1 (by norm_num)) (imul_nx (-12924129/10000000000) (12924129/10000000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-952030109/10000000000) := sin_encl2 _ (1581/256) (iadd (-238369119/2000000000) (-952030109/10000000000) (imul_py (-1071976807/10000000000) (-1071898897/10000000000) pt79.2 hd6.1 (by norm_num)) (imul_px (-29967197/2500000000) (29967197/2500000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955301397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-952030109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (563359819/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1452264373/5000000000) := imul_nn (563359819/2000000000) (1452264373/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-347729281/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-27009269/1000000000) := imul_px (-347729281/10000000000) (-27009269/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (546354173/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1605442089/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-10021847/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (34612097/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134923/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2095/1024) (843/65536) (by norm_num) hx7
  have hc7r : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229764473/5000000000) := cos_encl2 _ (2095/1024) (isub (-4688677643/10000000000) (-2229764473/5000000000) (imul_py (-142946641/312500000) (-4573914077/10000000000) pt80.1 hd7.1 (by norm_num)) (imul_px (-114385131/10000000000) (114385131/10000000000) pt80.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (139864063/156250000) := sin_encl2 _ (2095/1024) (iadd (8832884647/10000000000) (139864063/156250000) (imul_nn (17783449/20000000) (8892460179/10000000000) pt80.2 hd7.1 (by norm_num)) (imul_nx (-58839853/10000000000) (58839853/10000000000) pt80.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2229764473/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (139864063/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-123039831/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-56760883/500000000) := imul_px (-123039831/1000000000) (-56760883/500000000) hp7 hc7 (by norm_num)
  have hi7 : (112424953/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1174495803/5000000000) := imul_nn (112424953/500000000) (1174495803/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (300274511/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1037833259/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (214828059/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (21055567/78125000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (510813/131072) (514467/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (4005/1024) (1827/131072) (by norm_num) hx8
  have hc8r : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7084621719/10000000000) := cos_encl2 _ (4005/1024) (isub (-7279294649/10000000000) (-7084621719/10000000000) (imul_py (-7182307053/10000000000) (-1436321863/2000000000) pt81.1 hd8.1 (by norm_num)) (imul_nx (-24246899/2500000000) (24246899/2500000000) pt81.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857260963/10000000000) := sin_encl2 _ (4005/1024) (iadd (-7058163891/10000000000) (-6857260963/10000000000) (imul_py (-6958050403/10000000000) (-6957374451/10000000000) pt81.2 hd8.1 (by norm_num)) (imul_nx (-6257093/625000000) (6257093/625000000) pt81.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7084621719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6857260963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-871335147/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1641841739/10000000000) := imul_px (-871335147/5000000000) (-1641841739/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1689731373/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-317830301/2000000000) := imul_px (-1689731373/10000000000) (-317830301/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-241297739/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (433824779/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (458549217/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1105961071/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp55 rp56 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (15705211972648276211/512000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5841415/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11379/2048) (15367/1048576) (by norm_num) hx9
  have hc9r : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7568903513/10000000000) := cos_encl2 _ (11379/2048) (isub (460830567/625000000) (7568903513/10000000000) (imul_nn (1867673781/2500000000) (7471497461/10000000000) pt82.1 hd9.1 (by norm_num)) (imul_nx (-24351513/2500000000) (24351513/2500000000) pt82.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6536348041/10000000000) := sin_encl2 _ (11379/2048) (iadd (-270242123/400000000) (-6536348041/10000000000) (imul_py (-6646557433/10000000000) (-6645843683/10000000000) pt82.2 hd9.1 (by norm_num)) (imul_px (-54747821/5000000000) (54747821/5000000000) pt82.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7568903513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6536348041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1572929479/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (41776453/250000000) := imul_nn (1572929479/10000000000) (41776453/250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1491597473/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1394386469/10000000000) := imul_px (-1491597473/10000000000) (-1394386469/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (66581587/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2104882899/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-16141379/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-144212699/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (6583321039376600801/204800000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764121/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (381/512) (16167/1048576) (by norm_num) hx10
  have hc10r : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7461135243/10000000000) := cos_encl2 _ (381/512) (isub (7251395609/10000000000) (7461135243/10000000000) (imul_nn (7355828223/10000000000) (7356702629/10000000000) pt83.1 hd10.1 (by norm_num)) (imul_px (-52216307/5000000000) (52216307/5000000000) pt83.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (688682447/1000000000) := sin_encl2 _ (381/512) (iadd (6659167337/10000000000) (688682447/1000000000) (imul_nn (3386296683/5000000000) (6773398441/10000000000) pt83.2 hd10.1 (by norm_num)) (imul_px (-113426029/10000000000) (113426029/10000000000) pt83.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7461135243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (688682447/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (718234421/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1532163999/10000000000) := imul_nn (718234421/5000000000) (1532163999/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (659575543/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (176778469/1250000000) := imul_nn (659575543/5000000000) (176778469/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1384050291/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1818523449/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28610283/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (562901177/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp61 rp62 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (548301/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4251/2048) (4173/262144) (by norm_num) hx11
  have hc11r : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4697149529/10000000000) := cos_encl2 _ (4251/2048) (isub (-15551291/31250000) (-4697149529/10000000000) (imul_py (-2418543881/5000000000) (-4836474887/10000000000) pt84.1 hd11.1 (by norm_num)) (imul_px (-69662679/5000000000) (69662679/5000000000) pt84.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8829290403/10000000000) := sin_encl2 _ (4251/2048) (iadd (4337090427/5000000000) (8829290403/10000000000) (imul_nn (8751181157/10000000000) (87522901/100000000) pt84.2 hd11.1 (by norm_num)) (imul_nx (-77000303/10000000000) (77000303/10000000000) pt84.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4697149529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8829290403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-191420871/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-870171513/10000000000) := imul_px (-191420871/2000000000) (-870171513/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (401734341/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (849060567/5000000000) := imul_nn (401734341/2500000000) (849060567/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1810996227/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (553375077/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (946520097/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (88247609/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp64 rp65 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (433527/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (1685/512) (2167/131072) (by norm_num) hx12
  have hc12r : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616412991/625000000) := cos_encl2 _ (1685/512) (isub (-2478295889/2500000000) (-616412991/625000000) (imul_py (-4944285717/5000000000) (-4943609989/5000000000) pt85.1 hd12.1 (by norm_num)) (imul_nx (-12306061/5000000000) (12306061/5000000000) pt85.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-662492693/5000000000) := sin_encl2 _ (1685/512) (iadd (-206520291/1250000000) (-662492693/5000000000) (imul_py (-297735117/2000000000) (-1488472129/10000000000) pt85.2 hd12.1 (by norm_num)) (imul_nx (-163486743/10000000000) (163486743/10000000000) pt85.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-616412991/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-662492693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1795876203/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-859334119/5000000000) := imul_px (-1795876203/10000000000) (-859334119/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-299306373/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-115446661/5000000000) := imul_px (-299306373/10000000000) (-115446661/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1890003/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1048207147/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1593733821/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1296515083/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (73334467079155986009/2048000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2302485/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9029/2048) (8939/524288) (by norm_num) hx13
  have hc13r : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-176710997/625000000) := cos_encl2 _ (9029/2048) (isub (-3153201503/10000000000) (-176710997/625000000) (imul_py (-149525303/500000000) (-598014279/2000000000) pt86.1 hd13.1 (by norm_num)) (imul_nx (-162695443/10000000000) (162695443/10000000000) pt86.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489998069/10000000000) := sin_encl2 _ (9029/2048) (iadd (-959336003/1000000000) (-9489998069/10000000000) (imul_py (-9542372531/10000000000) (-298155799/312500000) pt86.2 hd13.1 (by norm_num)) (imul_nx (-50987499/10000000000) (50987499/10000000000) pt86.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-176710997/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489998069/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-135162431/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-232869001/5000000000) := imul_px (-135162431/2500000000) (-232869001/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1644882969/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-781617447/5000000000) := imul_px (-1644882969/10000000000) (-781617447/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5255297/100000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (116493829/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-12787287/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (128724409/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp70 rp71 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (943166101387537789/25600000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689989/1048576) (5726587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11149/2048) (18299/1048576) (by norm_num) hx14
  have hc14r : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1361886311/2000000000) := cos_encl2 _ (11149/2048) (isub (25580739/39062500) (1361886311/2000000000) (imul_nn (417408863/625000000) (6679558931/10000000000) pt87.1 hd14.1 (by norm_num)) (imul_nx (-8117039/625000000) (8117039/625000000) pt87.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7324308513/10000000000) := sin_encl2 _ (11149/2048) (iadd (-7558575529/10000000000) (-7324308513/10000000000) (imul_py (-7442008633/10000000000) (-7440875409/10000000000) pt87.2 hd14.1 (by norm_num)) (imul_px (-7285431/625000000) (7285431/625000000) pt87.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1361886311/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7324308513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (511977983/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1109553303/10000000000) := imul_nn (511977983/5000000000) (1109553303/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-15395269/125000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-17894307/156250000) := imul_px (-15395269/125000000) (-17894307/156250000) hp14 hs14 (by norm_num)
  have hS14 : (249213133/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (105751403/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-320692667/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-14430047/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2499081/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2607099/16777216) := rpow_mid 15 (by norm_num) rp73 rp74 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111653/1048576) (149467/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (255/2048) (18907/1048576) (by norm_num) hx15
  have hc15r : (9898578337/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4972488573/5000000000) := cos_encl2 _ (255/2048) (isub (9898578337/10000000000) (4972488573/5000000000) (imul_nn (992097123/1000000000) (9922584253/10000000000) pt88.1 hd15.1 (by norm_num)) (imul_px (-22392893/10000000000) (22392893/10000000000) pt88.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (531392637/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (710408891/5000000000) := sin_encl2 _ (255/2048) (iadd (531392637/5000000000) (710408891/5000000000) (imul_nn (248340117/2000000000) (1241902471/10000000000) pt88.2 hd15.1 (by norm_num)) (imul_px (-178915311/10000000000) (178915311/10000000000) pt88.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9898578337/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4972488573/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (531392637/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (710408891/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (737230451/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (154540181/1000000000) := imul_nn (737230451/5000000000) (154540181/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (15830913/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (110394139/5000000000) := imul_nn (15830913/1000000000) (110394139/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (15413181/78125000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1618712129/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-562230769/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (52673951/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1194105/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2493951/16777216) := rpow_mid 16 (by norm_num) rp90 rp91 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (547509/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2101/2048) (9653/524288) (by norm_num) hx16
  have hc16r : (5025145349/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340925537/10000000000) := cos_encl2 _ (2101/2048) (isub (5025145349/10000000000) (5340925537/10000000000) (imul_nn (2591298079/5000000000) (647934341/1250000000) pt89.1 hd16.1 (by norm_num)) (imul_px (-157450809/10000000000) (157450809/10000000000) pt89.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454815269/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4323568619/5000000000) := sin_encl2 _ (2101/2048) (iadd (8454815269/10000000000) (4323568619/5000000000) (imul_nn (8550251521/10000000000) (4275850493/5000000000) pt89.2 hd16.1 (by norm_num)) (imul_px (-23859063/2500000000) (23859063/2500000000) pt89.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025145349/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340925537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454815269/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4323568619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (715321443/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (793934261/10000000000) := imul_nn (715321443/10000000000) (793934261/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1203529499/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1285406147/10000000000) := imul_nn (1203529499/10000000000) (1285406147/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2688208611/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4031358519/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (79067961/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1390754049/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (572137/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2392141/16777216) := rpow_mid 17 (by norm_num) rp93 rp94 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (20251100679971099029/512000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1983175/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3835/2048) (19655/1048576) (by norm_num) hx17
  have hc17r : (-1575503951/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-111701443/400000000) := cos_encl2 _ (3835/2048) (isub (-1575503951/5000000000) (-111701443/400000000) (imul_py (-2972033049/10000000000) (-185719433/625000000) pt92.1 hd17.1 (by norm_num)) (imul_px (-178974853/10000000000) (178974853/10000000000) pt92.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2372688907/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801925693/5000000000) := sin_encl2 _ (3835/2048) (iadd (2372688907/2500000000) (4801925693/5000000000) (imul_nn (9546464809/10000000000) (1909628441/2000000000) pt92.2 hd17.1 (by norm_num)) (imul_nx (-55709181/10000000000) (55709181/10000000000) pt92.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1575503951/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-111701443/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2372688907/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4801925693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-449279261/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-380924513/10000000000) := imul_px (-449279261/10000000000) (-380924513/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1294615853/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1369343201/10000000000) := imul_nn (1294615853/10000000000) (1369343201/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (44778587/200000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1825217003/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (686841907/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (11040389/40000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1140760627/10000000000) (-13293643/200000000) hM hS17 (by norm_num)
  have e2 := imul_nn (19177243127/10000000000) (38568585499/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-7637747437/10000000000) (-6475716721/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (10398735063/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (7857046657/2500000000) := iadd (10398735063/10000000000) (7857046657/2500000000) (iadd (7214593/4000000) (37903903349/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6251291899/2000000000) (51009824407/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-862530391/10000000000) (-203906191/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (22008469501/10000000000) (23278834417/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (419271873/500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (29863885297/10000000000) := isub (419271873/500000000) (29863885297/10000000000) (isub (31664271877/10000000000) (25936177399/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (28271741/2500000000) (14039977/1000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (18073418873/10000000000) (9567349543/5000000000) hT hi17 (by norm_num)
  have hY := iadd (18186505837/10000000000) (2409387357/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-98094741/156250000) (-5317877319/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-427919751/10000000000) (-384339081/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-5893724343/10000000000) (-76405587/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1954821405411/10000000000) (-1950982439517/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5235168457/1000000000) (56767883301/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (18579425891/2500000000) (43913035821/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (6777532077/10000000000) (485841969/625000000) hwi hi17 (by norm_num)
  have hZ := iadd (81095235641/10000000000) (47799771573/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1275231633/5000000000) (-997101997/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-267682140067/10000000000) (-31572159939/1250000000) hw hi17 (by norm_num)
  have hZI := isub (125013408123/5000000000) (265687936073/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1158711299/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (11401779461/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3014009473/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (34113139313/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1158711299/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3014009473/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (11/16) (45/64) (14309/1024) (2392141/16777216) (1158711299/10000000000) (3014009473/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp95 rp96 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (2474882008185959487/256000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3548257/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1735/512) (5023/1048576) (by norm_num) hx2
  have hc2r : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9684481957/10000000000) := cos_encl2 _ (1735/512) (isub (-9708024793/10000000000) (-9684481957/10000000000) (imul_py (-9696309001/10000000000) (-9696197749/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_nx (-732237/625000000) (732237/625000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199626471/5000000000) := sin_encl2 _ (1735/512) (iadd (-2492177583/10000000000) (-1199626471/5000000000) (imul_py (-1222864647/5000000000) (-2445701231/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_nx (-46448289/10000000000) (46448289/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9684481957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1199626471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-596306111/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-367782437/625000000) := imul_px (-596306111/1000000000) (-367782437/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-95674761/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-91115157/625000000) := imul_px (-95674761/625000000) (-91115157/625000000) hp2 hs2 (by norm_num)
  have hS2 : (403693889/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (257217563/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-95674761/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-91115157/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (3922595176686159049/256000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2890153/1048576) (2905687/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1415/512) (7767/1048576) (by norm_num) hx3
  have hc3r : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4633375933/5000000000) := cos_encl2 _ (1415/512) (isub (-9321670229/10000000000) (-4633375933/5000000000) (imul_py (-1858867707/2000000000) (-232352089/250000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-13665847/5000000000) (13665847/5000000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879366307/5000000000) := sin_encl2 _ (1415/512) (iadd (3620941553/10000000000) (1879366307/5000000000) (imul_nn (368978647/1000000000) (3689887697/10000000000) pt36.2 hd3.1 (by norm_num)) (imul_nx (-68844917/10000000000) (68844917/10000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4633375933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1879366307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-861088883/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-84144647/200000000) := imul_px (-861088883/2000000000) (-84144647/200000000) hp3 hc3 (by norm_num)
  have hi3 : (164395709/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1736063811/10000000000) := imul_nn (164395709/1000000000) (1736063811/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-10740221/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-45875671/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (56580457/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (278221299/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp99 rp100 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (4949764016375239539/256000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (528273/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1013/2048) (9617/1048576) (by norm_num) hx4
  have hc4r : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1768997363/2000000000) := cos_encl2 _ (1013/2048) (isub (8757541623/10000000000) (1768997363/2000000000) (imul_nn (2200269783/2500000000) (4400724653/5000000000) pt39.1 hd4.1 (by norm_num)) (imul_px (-43537509/10000000000) (43537509/10000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2413886523/5000000000) := sin_encl2 _ (1013/2048) (iadd (933225731/2000000000) (2413886523/5000000000) (imul_nn (296678189/625000000) (4747050677/10000000000) pt39.2 hd4.1 (by norm_num)) (imul_px (-80722369/10000000000) (80722369/10000000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1768997363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2413886523/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3233340143/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (41714203/125000000) := imul_nn (3233340143/10000000000) (41714203/125000000) hp4 hc4 (by norm_num)
  have hi4 : (1722764417/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (910738293/5000000000) := imul_nn (1722764417/10000000000) (910738293/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1482417309/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1622692449/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1835925331/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (419939577/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp101 rp102 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (11492996132685245547/512000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3794899/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3695/1024) (11219/1048576) (by norm_num) hx5
  have hc5r : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776288363/2000000000) := cos_encl2 _ (3695/1024) (isub (-8978254131/10000000000) (-1776288363/2000000000) (imul_py (-8930103541/10000000000) (-1785918481/2000000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-4815059/1000000000) (4815059/1000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2202278991/5000000000) := sin_encl2 _ (3695/1024) (iadd (-459590679/1000000000) (-2202278991/5000000000) (imul_py (-4500361181/10000000000) (-4500103591/10000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-95545609/10000000000) (95545609/10000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776288363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2202278991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-579107007/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2793177753/10000000000) := imul_px (-579107007/2000000000) (-2793177753/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1482204551/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-692607891/5000000000) := imul_px (-1482204551/10000000000) (-692607891/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (69299583/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (90441429/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17686039/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (714482103/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp103 rp104 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (12794954369750871061/512000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201211/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (1575/256) (389/32768) (by norm_num) hx6
  have hc6r : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2482503211/2500000000) := cos_encl2 _ (1575/256) (isub (1237292187/1250000000) (2482503211/2500000000) (imul_nn (9913825859/10000000000) (9914524481/10000000000) pt45.1 hd6.1 (by norm_num)) (imul_nx (-15488363/10000000000) (15488363/10000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186894921/10000000000) := sin_encl2 _ (1575/256) (iadd (-711192099/5000000000) (-1186894921/10000000000) (imul_py (-1304685527/10000000000) (-163074199/1250000000) pt45.2 hd6.1 (by norm_num)) (imul_px (-117698671/10000000000) (117698671/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2482503211/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186894921/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1365324357/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1408582923/5000000000) := imul_nn (1365324357/5000000000) (1408582923/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-201766717/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-40928503/1250000000) := imul_px (-201766717/5000000000) (-40928503/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2799948297/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3269372991/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-24906327/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (387054079/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp105 rp106 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (13895744374397320439/512000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104487/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4137/2048) (13657/1048576) (by norm_num) hx7
  have hc7r : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224969891/10000000000) := cos_encl2 _ (4137/2048) (isub (-1114995143/2500000000) (-4224969891/10000000000) (imul_py (-4342659397/10000000000) (-2171145533/5000000000) pt48.1 hd7.1 (by norm_num)) (imul_px (-4692847/400000000) (4692847/400000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (906440733/1000000000) := sin_encl2 _ (4137/2048) (iadd (4475261427/5000000000) (906440733/1000000000) (imul_nn (2251770771/2500000000) (90078471/100000000) pt48.2 hd7.1 (by norm_num)) (imul_nx (-5656023/1000000000) (5656023/1000000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4224969891/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (906440733/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-283833489/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1043299781/10000000000) := imul_px (-283833489/2500000000) (-1043299781/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1105105927/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (92297527/400000000) := imul_nn (1105105927/5000000000) (92297527/400000000) hp7 hs7 (by norm_num)
  have hS7 : (1664614341/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (222607321/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2700499/12500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1347246127/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (14849292049129032041/512000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057359/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7953/2048) (14577/1048576) (by norm_num) hx8
  have hc8r : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-454908243/625000000) := cos_encl2 _ (7953/2048) (isub (-1493413979/2000000000) (-454908243/625000000) (imul_py (-3686578561/5000000000) (-7372444661/10000000000) pt51.1 hd8.1 (by norm_num)) (imul_nx (-93912773/10000000000) (93912773/10000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1663082747/2500000000) := sin_encl2 _ (7953/2048) (iadd (-1714495689/2500000000) (-1663082747/2500000000) (imul_py (-337774163/500000000) (-1688707621/2500000000) pt51.2 hd8.1 (by norm_num)) (imul_nx (-12812437/1250000000) (12812437/1250000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-454908243/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1663082747/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-865237643/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1632854721/10000000000) := imul_px (-865237643/5000000000) (-1632854721/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1589320823/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-186546721/1250000000) := imul_px (-1589320823/10000000000) (-186546721/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-13172189/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (593218489/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (571078377/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (601059243/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (3922595176687815761/128000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5779965/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11319/2048) (15363/1048576) (by norm_num) hx9
  have hc9r : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7374141259/10000000000) := cos_encl2 _ (11319/2048) (isub (1793067397/2500000000) (7374141259/10000000000) (imul_nn (1818203771/2500000000) (7273595763/10000000000) pt54.1 hd9.1 (by norm_num)) (imul_nx (-12568187/1250000000) (12568187/1250000000) pt54.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377630637/5000000000) := sin_encl2 _ (11319/2048) (iadd (-6969133083/10000000000) (-3377630637/5000000000) (imul_py (-343128273/500000000) (-6861828897/10000000000) pt54.2 hd9.1 (by norm_num)) (imul_px (-106567623/10000000000) (106567623/10000000000) pt54.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7374141259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377630637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (739204293/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1573113473/10000000000) := imul_nn (739204293/5000000000) (1573113473/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-743356871/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-696225661/5000000000) := imul_px (-743356871/5000000000) (-696225661/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1412547641/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1083165981/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-183127073/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-47583209/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp111 rp112 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (1644276014906379851/51200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (45779/65536) (47789/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (731/1024) (1005/65536) (by norm_num) hx10
  have hc10r : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (47867267/62500000) := cos_encl2 _ (731/1024) (isub (7457057513/10000000000) (47867267/62500000) (imul_nn (7557465751/10000000000) (3779177241/5000000000) pt57.1 hd10.1 (by norm_num)) (imul_px (-50204119/5000000000) (50204119/5000000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3331762083/5000000000) := sin_encl2 _ (731/1024) (iadd (1607734573/2500000000) (3331762083/5000000000) (imul_nn (3273423143/5000000000) (1636904043/2500000000) pt57.2 hd10.1 (by norm_num)) (imul_px (-57953997/5000000000) (57953997/5000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (47867267/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3331762083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (712503849/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1517168717/10000000000) := imul_nn (712503849/5000000000) (1517168717/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1228921267/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1320016141/10000000000) := imul_nn (1228921267/10000000000) (1320016141/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2837555339/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3683500679/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (156642951/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (225936661/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp113 rp114 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (8561685071523238097/256000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126633/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2093/1024) (16599/1048576) (by norm_num) hx11
  have hc11r : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415435591/10000000000) := cos_encl2 _ (2093/1024) (isub (-587228109/1250000000) (-4415435591/10000000000) (imul_py (-4450113/9765625) (-4556344751/10000000000) pt60.1 hd11.1 (by norm_num)) (imul_px (-3522729/250000000) (3522729/250000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1794702707/2000000000) := sin_encl2 _ (2093/1024) (iadd (8828125919/10000000000) (1794702707/2000000000) (imul_nn (8900262077/10000000000) (8901377377/10000000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-36068079/5000000000) (36068079/5000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415435591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1794702707/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-34811921/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-393951029/5000000000) := imul_px (-34811921/400000000) (-393951029/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (315062849/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (207799123/1250000000) := imul_nn (315062849/2000000000) (207799123/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (983628657/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2895598621/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1888600147/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2792076289/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (730905/4194304) := rpow_mid 12 (by norm_num) rp115 rp116 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (17744718386129416883/512000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3433959/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6673/2048) (17383/1048576) (by norm_num) hx12
  have hc12r : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911304919/10000000000) := cos_encl2 _ (6673/2048) (isub (-9951276989/10000000000) (-9911304919/10000000000) (imul_py (-9931973333/10000000000) (-397224343/400000000) pt63.1 hd12.1 (by norm_num)) (imul_nx (-2412957/1250000000) (2412957/1250000000) pt63.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499812083/5000000000) := sin_encl2 _ (6673/2048) (iadd (-1329083133/10000000000) (-499812083/5000000000) (imul_py (-1164433653/10000000000) (-582136823/5000000000) pt63.2 hd12.1 (by norm_num)) (imul_nx (-4116237/250000000) (4116237/250000000) pt63.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9911304919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-499812083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1734122779/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-103836227/625000000) := imul_px (-1734122779/10000000000) (-103836227/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-231607797/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-10472607/625000000) := imul_px (-231607797/10000000000) (-10472607/625000000) hp12 hs12 (by norm_num)
  have hS12 : (46626907/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1234218989/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33139847/200000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2624514577/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2763623/16777216) := rpow_mid 13 (by norm_num) rp117 rp118 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (18316303361626137459/512000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1142443/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (35/8) (4437/262144) (by norm_num) hx13
  have hc13r : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-315005419/1000000000) := cos_encl2 _ (35/8) (isub (-346995979/1000000000) (-315005419/1000000000) (imul_py (-3310244073/10000000000) (-3309769907/10000000000) pt66.1 hd13.1 (by norm_num)) (imul_nx (-159715717/10000000000) (159715717/10000000000) pt66.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4689420847/5000000000) := sin_encl2 _ (35/8) (iadd (-9492250493/10000000000) (-4689420847/5000000000) (imul_py (-2359055481/2500000000) (-9434870263/10000000000) pt66.2 hd13.1 (by norm_num)) (imul_nx (-56028569/10000000000) (56028569/10000000000) pt66.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-315005419/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4689420847/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-571588319/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-124626627/2500000000) := imul_px (-571588319/10000000000) (-124626627/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1563608753/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1484232761/10000000000) := imul_px (-1563608753/10000000000) (-1484232761/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-42306723/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (735712481/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (93383597/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (142535227/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1311653/8388608) := rpow_mid 14 (by norm_num) rp119 rp120 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (235568854884698239/6400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2826805/524288) (2845131/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5539/1024) (9163/524288) (by norm_num) hx14
  have hc14r : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65516301/100000000) := cos_encl2 _ (5539/1024) (isub (6282585207/10000000000) (65516301/100000000) (imul_nn (3208308797/5000000000) (6417597713/10000000000) pt69.1 hd14.1 (by norm_num)) (imul_nx (-134032387/10000000000) (134032387/10000000000) pt69.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7555725453/10000000000) := sin_encl2 _ (5539/1024) (iadd (-7781217867/10000000000) (-7555725453/10000000000) (imul_py (-7669057283/10000000000) (-7667886037/10000000000) pt69.2 hd14.1 (by norm_num)) (imul_px (-14020073/1250000000) (14020073/1250000000) pt69.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (65516301/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7555725453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (942667361/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1024420891/10000000000) := imul_nn (942667361/10000000000) (1024420891/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1216680737/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1133695053/10000000000) := imul_px (-1216680737/10000000000) (-1133695053/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (604213577/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (440033343/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-56164857/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6586763/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-104507919/2000000000) (-42483767/2500000000) hM hS14 (by norm_num)
  have e2 := imul_px (-15681732681/10000000000) (91954171/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (6598671527/5000000000) (7170946237/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-1503464611/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (14263911577/10000000000) := iadd (-1503464611/5000000000) (14263911577/10000000000) (iadd (-4051068069/2500000000) (-77980897/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2106781813/2500000000) (24572252559/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-977723/5000000000) (333478839/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-8516765159/5000000000) (-7935865371/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (4793075831/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (41607738323/10000000000) := isub (4793075831/2000000000) (41607738323/10000000000) (isub (8093648413/10000000000) (4914841601/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-304124953/10000000000) (-53025039/2000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-3397081929/2000000000) (-15811946041/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-8644767299/5000000000) (-4019267809/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (13147632079/10000000000) (3575343957/2500000000) hT hr14 (by norm_num)
  have v2 := imul_nx (318851733/10000000000) (180601047/5000000000) hM hi14 (by norm_num)
  have hYI := isub (2557285997/2000000000) (2796504819/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-487768803239/2500000000) (-389447944641/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (56660766601/10000000000) (61076965333/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-199872220807/10000000000) (-18355993311/1000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-92888959/125000000) (-6423603079/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-207303337527/10000000000) (-189983536189/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1335306383/2500000000) (250274077/400000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (5518940103/250000000) (47476712561/2000000000) hw hi14 (by norm_num)
  have hZI := isub (-232042337273/10000000000) (-42900150439/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1898828979/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (10888912247/5000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7796456359/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (1696886657/500000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1898828979/5000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7796456359/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (45/64) (23/32) (28591/2048) (1311653/8388608) (1898828979/5000000000) (7796456359/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp95 rp96 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558131/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6959/2048) (4877/1048576) (by norm_num) hx2
  have hc2r : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4830652199/5000000000) := cos_encl2 _ (6959/2048) (isub (-1936999067/2000000000) (-4830652199/5000000000) (imul_py (-9673202181/10000000000) (-604568597/625000000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-5896577/5000000000) (5896577/5000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490560581/10000000000) := sin_encl2 _ (6959/2048) (iadd (-1290284741/5000000000) (-2490560581/10000000000) (imul_py (-507115749/2000000000) (-1267775659/5000000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-44990737/10000000000) (44990737/10000000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1936999067/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4830652199/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1290284741/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490560581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2974457743/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2935217881/5000000000) := imul_px (-2974457743/5000000000) (-2935217881/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-396272513/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-75666159/500000000) := imul_px (-396272513/2500000000) (-75666159/500000000) hp2 hs2 (by norm_num)
  have hS2 : (2025542257/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2064782119/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-396272513/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-75666159/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2905003/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5689/2048) (7765/1048576) (by norm_num) hx3
  have hc3r : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931905079/1000000000) := cos_encl2 _ (5689/2048) (isub (-9372001731/10000000000) (-931905079/1000000000) (imul_py (-4672827193/5000000000) (-1869079627/2000000000) pt76.1 hd3.1 (by norm_num)) (imul_px (-5269469/2000000000) (5269469/2000000000) pt76.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (906780021/2500000000) := sin_encl2 _ (5689/2048) (iadd (872152033/2500000000) (906780021/2500000000) (imul_nn (355781533/1000000000) (1778956443/5000000000) pt76.2 hd3.1 (by norm_num)) (imul_nx (-34603599/5000000000) (34603599/5000000000) pt76.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9372001731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-931905079/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (872152033/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (906780021/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4328691267/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2115488389/5000000000) := imul_px (-4328691267/10000000000) (-2115488389/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (24748061/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (837637651/5000000000) := imul_nn (24748061/156250000) (837637651/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-277606753/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-5070627/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-303537/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (80976061/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp99 rp100 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (19817771039376064089/1024000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (263913/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (525/1024) (4887/524288) (by norm_num) hx4
  have hc4r : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2189994657/2500000000) := cos_encl2 _ (525/1024) (isub (8668153779/10000000000) (2189994657/2500000000) (imul_nn (4356938459/5000000000) (8714255489/10000000000) pt77.1 hd4.1 (by norm_num)) (imul_px (-45723139/10000000000) (45723139/10000000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (498650533/1000000000) := sin_encl2 _ (525/1024) (iadd (4823837371/10000000000) (498650533/1000000000) (imul_nn (4905064801/10000000000) (49052779/100000000) pt77.2 hd4.1 (by norm_num)) (imul_px (-8122743/1000000000) (8122743/1000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668153779/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2189994657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4823837371/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (498650533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1600168791/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3305063393/10000000000) := imul_nn (1600168791/5000000000) (3305063393/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (44524787/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (188136489/1000000000) := imul_nn (44524787/250000000) (188136489/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2922730829/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3203650853/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (444944333/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (510829253/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp101 rp102 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (46015439354376677697/2048000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897213/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7433/2048) (5635/524288) (by norm_num) hx5
  have hc5r : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8782768103/10000000000) := cos_encl2 _ (7433/2048) (isub (-1776805213/2000000000) (-8782768103/10000000000) (imul_py (-1766730439/2000000000) (-8833141973/10000000000) pt78.1 hd5.1 (by norm_num)) (imul_nx (-5037387/1000000000) (5037387/1000000000) pt78.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591638769/10000000000) := sin_encl2 _ (7433/2048) (iadd (-4781796067/10000000000) (-4591638769/10000000000) (imul_py (-1171713193/2500000000) (-292911379/625000000) pt78.2 hd5.1 (by norm_num)) (imul_nx (-18988659/2000000000) (18988659/2000000000) pt78.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1776805213/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8782768103/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781796067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4591638769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2865145979/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-690536317/2500000000) := imul_px (-2865145979/10000000000) (-690536317/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-771077419/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1444051937/10000000000) := imul_px (-771077419/5000000000) (-1444051937/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1151697/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (88301117/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (118811247/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (23970603/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp103 rp104 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (51228194984672616511/2048000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3231567/524288) (3244209/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1581/256) (6321/524288) (by norm_num) hx6
  have hc6r : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955301397/10000000000) := cos_encl2 _ (1581/256) (isub (9928730547/10000000000) (9955301397/10000000000) (imul_nn (2485413669/2500000000) (2485594317/2500000000) pt79.1 hd6.1 (by norm_num)) (imul_nx (-12924129/10000000000) (12924129/10000000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-952030109/10000000000) := sin_encl2 _ (1581/256) (iadd (-238369119/2000000000) (-952030109/10000000000) (imul_py (-1071976807/10000000000) (-1071898897/10000000000) pt79.2 hd6.1 (by norm_num)) (imul_px (-29967197/2500000000) (29967197/2500000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928730547/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955301397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238369119/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-952030109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2739033227/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1412170131/5000000000) := imul_nn (2739033227/10000000000) (1412170131/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-16906457/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-131318001/5000000000) := imul_px (-16906457/500000000) (-131318001/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2796618077/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3265845847/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-50253323/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (336629073/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp105 rp106 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134923/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2095/1024) (843/65536) (by norm_num) hx7
  have hc7r : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229764473/5000000000) := cos_encl2 _ (2095/1024) (isub (-4688677643/10000000000) (-2229764473/5000000000) (imul_py (-142946641/312500000) (-4573914077/10000000000) pt80.1 hd7.1 (by norm_num)) (imul_px (-114385131/10000000000) (114385131/10000000000) pt80.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (139864063/156250000) := sin_encl2 _ (2095/1024) (iadd (8832884647/10000000000) (139864063/156250000) (imul_nn (17783449/20000000) (8892460179/10000000000) pt80.2 hd7.1 (by norm_num)) (imul_nx (-58839853/10000000000) (58839853/10000000000) pt80.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4688677643/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2229764473/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8832884647/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (139864063/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1193551149/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1101221001/10000000000) := imul_px (-1193551149/10000000000) (-1101221001/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2181162673/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (569661387/2500000000) := imul_nn (2181162673/10000000000) (569661387/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (100191683/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1082312423/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2080656027/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2615274621/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (510813/131072) (514467/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (4005/1024) (1827/131072) (by norm_num) hx8
  have hc8r : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7084621719/10000000000) := cos_encl2 _ (4005/1024) (isub (-7279294649/10000000000) (-7084621719/10000000000) (imul_py (-7182307053/10000000000) (-1436321863/2000000000) pt81.1 hd8.1 (by norm_num)) (imul_nx (-24246899/2500000000) (24246899/2500000000) pt81.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857260963/10000000000) := sin_encl2 _ (4005/1024) (iadd (-7058163891/10000000000) (-6857260963/10000000000) (imul_py (-6958050403/10000000000) (-6957374451/10000000000) pt81.2 hd8.1 (by norm_num)) (imul_nx (-6257093/625000000) (6257093/625000000) pt81.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7279294649/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7084621719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7058163891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6857260963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-168695883/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-158935321/1000000000) := imul_px (-168695883/1000000000) (-158935321/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-817856157/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-307669489/2000000000) := imul_px (-817856157/5000000000) (-307669489/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-41945951/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (143817909/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (444943713/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (134615897/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (15705211972648276211/512000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5841415/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11379/2048) (15367/1048576) (by norm_num) hx9
  have hc9r : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7568903513/10000000000) := cos_encl2 _ (11379/2048) (isub (460830567/625000000) (7568903513/10000000000) (imul_nn (1867673781/2500000000) (7471497461/10000000000) pt82.1 hd9.1 (by norm_num)) (imul_nx (-24351513/2500000000) (24351513/2500000000) pt82.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6536348041/10000000000) := sin_encl2 _ (11379/2048) (iadd (-270242123/400000000) (-6536348041/10000000000) (imul_py (-6646557433/10000000000) (-6645843683/10000000000) pt82.2 hd9.1 (by norm_num)) (imul_px (-54747821/5000000000) (54747821/5000000000) pt82.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (460830567/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7568903513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-270242123/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6536348041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (303968883/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (322932357/2000000000) := imul_nn (303968883/2000000000) (322932357/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1441257733/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-336831771/2500000000) := imul_px (-1441257733/10000000000) (-336831771/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1435952513/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2189933421/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-49815701/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-67599977/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp111 rp112 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (6583321039376600801/204800000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764121/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (381/512) (16167/1048576) (by norm_num) hx10
  have hc10r : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7461135243/10000000000) := cos_encl2 _ (381/512) (isub (7251395609/10000000000) (7461135243/10000000000) (imul_nn (7355828223/10000000000) (7356702629/10000000000) pt83.1 hd10.1 (by norm_num)) (imul_px (-52216307/5000000000) (52216307/5000000000) pt83.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (688682447/1000000000) := sin_encl2 _ (381/512) (iadd (6659167337/10000000000) (688682447/1000000000) (imul_nn (3386296683/5000000000) (6773398441/10000000000) pt83.2 hd10.1 (by norm_num)) (imul_px (-113426029/10000000000) (113426029/10000000000) pt83.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7251395609/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7461135243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6659167337/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (688682447/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (13857067/100000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (184752443/1250000000) := imul_nn (13857067/100000000) (184752443/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (79533421/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1364250993/10000000000) := imul_nn (79533421/625000000) (1364250993/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2821659213/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (733590593/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (69055179/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (218770217/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp113 rp114 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (548301/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4251/2048) (4173/262144) (by norm_num) hx11
  have hc11r : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4697149529/10000000000) := cos_encl2 _ (4251/2048) (isub (-15551291/31250000) (-4697149529/10000000000) (imul_py (-2418543881/5000000000) (-4836474887/10000000000) pt84.1 hd11.1 (by norm_num)) (imul_px (-69662679/5000000000) (69662679/5000000000) pt84.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8829290403/10000000000) := sin_encl2 _ (4251/2048) (iadd (4337090427/5000000000) (8829290403/10000000000) (imul_nn (8751181157/10000000000) (87522901/100000000) pt84.2 hd11.1 (by norm_num)) (imul_nx (-77000303/10000000000) (77000303/10000000000) pt84.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-15551291/31250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4697149529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4337090427/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8829290403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-460954019/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-419085921/5000000000) := imul_px (-460954019/5000000000) (-419085921/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (773921939/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (408918713/2500000000) := imul_nn (773921939/5000000000) (408918713/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (75990047/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2829781123/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (912032297/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2729525937/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (730905/4194304) := rpow_mid 12 (by norm_num) rp115 rp116 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (433527/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (1685/512) (2167/131072) (by norm_num) hx12
  have hc12r : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616412991/625000000) := cos_encl2 _ (1685/512) (isub (-2478295889/2500000000) (-616412991/625000000) (imul_py (-4944285717/5000000000) (-4943609989/5000000000) pt85.1 hd12.1 (by norm_num)) (imul_nx (-12306061/5000000000) (12306061/5000000000) pt85.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-662492693/5000000000) := sin_encl2 _ (1685/512) (iadd (-206520291/1250000000) (-662492693/5000000000) (imul_py (-297735117/2000000000) (-1488472129/10000000000) pt85.2 hd12.1 (by norm_num)) (imul_nx (-163486743/10000000000) (163486743/10000000000) pt85.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2478295889/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-616412991/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206520291/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-662492693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1727484567/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1653216801/10000000000) := imul_px (-1727484567/10000000000) (-1653216801/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-35988501/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-222100293/10000000000) := imul_px (-35988501/1250000000) (-222100293/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (10766663/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (588282161/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (768078293/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (626856411/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2763623/16777216) := rpow_mid 13 (by norm_num) rp117 rp118 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (73334467079155986009/2048000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2302485/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9029/2048) (8939/524288) (by norm_num) hx13
  have hc13r : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-176710997/625000000) := cos_encl2 _ (9029/2048) (isub (-3153201503/10000000000) (-176710997/625000000) (imul_py (-149525303/500000000) (-598014279/2000000000) pt86.1 hd13.1 (by norm_num)) (imul_nx (-162695443/10000000000) (162695443/10000000000) pt86.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489998069/10000000000) := sin_encl2 _ (9029/2048) (iadd (-959336003/1000000000) (-9489998069/10000000000) (imul_py (-9542372531/10000000000) (-298155799/312500000) pt86.2 hd13.1 (by norm_num)) (imul_nx (-50987499/10000000000) (50987499/10000000000) pt86.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3153201503/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-176710997/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-959336003/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489998069/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-32463149/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-55930201/1250000000) := imul_px (-32463149/625000000) (-55930201/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-790131999/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-750911813/5000000000) := imul_px (-790131999/5000000000) (-750911813/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-10848243/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (364561357/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-11026853/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (502801009/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1311653/8388608) := rpow_mid 14 (by norm_num) rp119 rp120 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (943166101387537789/25600000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689989/1048576) (5726587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11149/2048) (18299/1048576) (by norm_num) hx14
  have hc14r : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1361886311/2000000000) := cos_encl2 _ (11149/2048) (isub (25580739/39062500) (1361886311/2000000000) (imul_nn (417408863/625000000) (6679558931/10000000000) pt87.1 hd14.1 (by norm_num)) (imul_nx (-8117039/625000000) (8117039/625000000) pt87.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7324308513/10000000000) := sin_encl2 _ (11149/2048) (iadd (-7558575529/10000000000) (-7324308513/10000000000) (imul_py (-7442008633/10000000000) (-7440875409/10000000000) pt87.2 hd14.1 (by norm_num)) (imul_px (-7285431/625000000) (7285431/625000000) pt87.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (25580739/39062500) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1361886311/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558575529/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7324308513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (491295899/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1064731041/10000000000) := imul_nn (491295899/5000000000) (1064731041/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1181868109/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-549486107/5000000000) := imul_px (-1181868109/10000000000) (-549486107/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (317724011/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (358770751/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1225975521/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-23342549/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-266275167/5000000000) (-44679939/2500000000) hM hS14 (by norm_num)
  have e2 := imul_px (-2141416471/1250000000) (-1303489879/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (3439071293/2500000000) (7453117287/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-390759693/1000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (13424024939/10000000000) := iadd (-390759693/1000000000) (13424024939/10000000000) (iadd (-8831941051/5000000000) (-296441927/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4435569921/5000000000) (6266663423/2500000000) hT hS14 (by norm_num)
  have f2 := imul_nx (26260367/10000000000) (363961483/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-8273076763/5000000000) (-3846402749/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (4778557871/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (41586546851/10000000000) := isub (4778557871/2000000000) (41586546851/10000000000) (isub (8507178359/10000000000) (1001615733/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-79023007/2500000000) (-276353943/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-4128747747/2500000000) (-7671072893/5000000000) hT hi14 (by norm_num)
  have hY := iadd (-2103885377/1250000000) (-15618499729/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6858711449/5000000000) (3719540153/2500000000) hT hr14 (by norm_num)
  have v2 := imul_nx (61817187/2000000000) (70173419/2000000000) hM hi14 (by norm_num)
  have hYI := isub (13366555803/10000000000) (14569074677/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1954757928849/10000000000) (-975459481477/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (56714324951/10000000000) (12226928711/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-208129144449/10000000000) (-47923924289/2500000000) hw hr14 (by norm_num)
  have g2 := imul_px (-3612654279/5000000000) (-249309869/400000000) hwi hi14 (by norm_num)
  have hZ := iadd (-215354453007/10000000000) (-197928443881/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1393175763/2500000000) (1627298817/2500000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (42880114641/2000000000) (231026605693/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-225453902641/10000000000) (-207891377937/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2619781189/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (5165355237/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (30532529/20000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (2104113767/625000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2619781189/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (30532529/20000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (45/64) (23/32) (14309/1024) (1311653/8388608) (2619781189/10000000000) (30532529/20000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (4959121503309465663/512000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1788795/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3489/1024) (2427/524288) (by norm_num) hx2
  have hc2r : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409251741/2500000000) := cos_encl2 _ (3489/1024) (isub (-1207676907/1250000000) (-2409251741/2500000000) (imul_py (-2412315701/2500000000) (-1206144927/1250000000) pt121.1 hd2.1 (by norm_num)) (imul_nx (-3038113/2500000000) (3038113/2500000000) pt121.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645128523/2500000000) := sin_encl2 _ (3489/1024) (iadd (-533975541/2000000000) (-645128523/2500000000) (imul_py (-2625209963/10000000000) (-1312590917/5000000000) pt121.2 hd2.1 (by norm_num)) (imul_nx (-22333871/5000000000) (22333871/5000000000) pt121.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2409251741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-645128523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5999053517/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-739929527/1250000000) := imul_px (-5999053517/10000000000) (-739929527/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-82890233/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1585055259/10000000000) := imul_px (-82890233/500000000) (-1585055259/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4000946483/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (510070473/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-82890233/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1585055259/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (7860021619269325001/512000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183483/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5719/2048) (475/65536) (by norm_num) hx3
  have hc3r : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728387/10000000000) := cos_encl2 _ (5719/2048) (isub (-2355390061/2500000000) (-9371728387/10000000000) (imul_py (-375870709/400000000) (-4698260453/5000000000) pt122.1 hd3.1 (by norm_num)) (imul_px (-24792519/10000000000) (24792519/10000000000) pt122.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488743897/10000000000) := sin_encl2 _ (5719/2048) (iadd (838109979/2500000000) (3488743897/10000000000) (imul_nn (1710273491/5000000000) (3420636831/10000000000) pt122.2 hd3.1 (by norm_num)) (imul_nx (-34053533/5000000000) (34053533/5000000000) pt122.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488743897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4426924527/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2164281111/5000000000) := imul_px (-4426924527/10000000000) (-2164281111/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1548406459/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (819631013/5000000000) := imul_nn (1548406459/10000000000) (819631013/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-106494511/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-123999219/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-109398201/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (54206767/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (9918243006625585011/512000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (566745/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (17/32) (9689/1048576) (by norm_num) hx4
  have hc4r : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8668556461/10000000000) := cos_encl2 _ (17/32) (isub (4287282537/5000000000) (8668556461/10000000000) (imul_nn (1724275347/2000000000) (10777181/12500000) pt123.1 hd4.1 (by norm_num)) (imul_px (-46811661/10000000000) (46811661/10000000000) pt123.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145780769/10000000000) := sin_encl2 _ (17/32) (iadd (2493116027/5000000000) (5145780769/10000000000) (imul_nn (2532949137/5000000000) (5066114549/10000000000) pt123.2 hd4.1 (by norm_num)) (imul_px (-3983311/500000000) (3983311/500000000) pt123.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8668556461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145780769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3235105923/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3342186937/10000000000) := imul_nn (3235105923/10000000000) (3342186937/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1881260299/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (495992653/2500000000) := imul_nn (1881260299/10000000000) (495992653/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2809127879/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3094188499/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (885931049/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2038177379/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (23029447089006186603/1024000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3839489/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7477/2048) (11265/1048576) (by norm_num) hx5
  have hc5r : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8678044727/10000000000) := cos_encl2 _ (7477/2048) (isub (-8783305843/10000000000) (-8678044727/10000000000) (imul_py (-4365463603/5000000000) (-2182605841/2500000000) pt124.1 hd5.1 (by norm_num)) (imul_nx (-52378637/10000000000) (52378637/10000000000) pt124.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956292619/2000000000) := sin_encl2 _ (7477/2048) (iadd (-248466981/500000000) (-956292619/2000000000) (imul_py (-1218885509/2500000000) (-4875260679/10000000000) pt124.2 hd5.1 (by norm_num)) (imul_nx (-5862349/625000000) (5862349/625000000) pt124.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8678044727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-956292619/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2904800839/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-699678327/2500000000) := imul_px (-2904800839/10000000000) (-699678327/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1643452039/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1542046027/10000000000) := imul_px (-1643452039/10000000000) (-1542046027/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-149489/15625000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (295475191/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (128410059/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (62016419/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp46 rp47 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (25638286245170874389/1024000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3256659/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12697/2048) (6227/524288) (by norm_num) hx6
  have hc6r : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975080371/10000000000) := cos_encl2 _ (12697/2048) (isub (1990914199/2000000000) (9975080371/10000000000) (imul_nn (9964474249/10000000000) (9965177117/10000000000) pt125.1 hd6.1 (by norm_num)) (imul_nx (-4951627/5000000000) (4951627/5000000000) pt125.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178849433/2500000000) := sin_encl2 _ (12697/2048) (iadd (-238042639/2500000000) (-178849433/2500000000) (imul_py (-16676271/200000000) (-416877369/5000000000) pt125.2 hd6.1 (by norm_num)) (imul_px (-59178503/5000000000) (59178503/5000000000) pt125.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9975080371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178849433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1412065039/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (14551497/50000000) := imul_nn (1412065039/5000000000) (14551497/50000000) hp6 hc6 (by norm_num)
  have hi6 : (-138901207/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-4059193/200000000) := imul_px (-138901207/5000000000) (-4059193/200000000) hp6 hs6 (by norm_num)
  have hS6 : (1364228559/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3205774591/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-29878471/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (146585851/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (27844028322819109111/1024000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1079103/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2121/1024) (6849/524288) (by norm_num) hx7
  have hc7r : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2341779001/5000000000) := cos_encl2 _ (2121/1024) (isub (-1228297621/2500000000) (-2341779001/5000000000) (imul_py (-4798578967/10000000000) (-4798169519/10000000000) pt126.1 hd7.1 (by norm_num)) (imul_px (-114611517/10000000000) (114611517/10000000000) pt126.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4418074079/5000000000) := sin_encl2 _ (2121/1024) (iadd (8710027737/10000000000) (4418074079/5000000000) (imul_nn (4386356821/5000000000) (8773462253/10000000000) pt126.2 hd7.1 (by norm_num)) (imul_nx (-12537181/2000000000) (12537181/2000000000) pt126.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2341779001/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4418074079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-257862951/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-238449299/2000000000) := imul_px (-257862951/2000000000) (-238449299/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1108612303/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2318773561/10000000000) := imul_nn (1108612303/5000000000) (2318773561/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1439142363/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (62922753/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2067832251/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2611945263/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (29754729019883394409/1024000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2072167/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4033/1024) (7271/524288) (by norm_num) hx8
  have hc8r : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722382701/2500000000) := cos_encl2 _ (4033/1024) (isub (-3544285231/5000000000) (-1722382701/2500000000) (imul_py (-3494693351/5000000000) (-1747178641/2500000000) pt127.1 hd8.1 (by norm_num)) (imul_nx (-1239797/125000000) (1239797/125000000) pt127.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-881774651/1250000000) := sin_encl2 _ (4033/1024) (iadd (-1812186809/2500000000) (-881774651/1250000000) (imul_py (-7151816101/10000000000) (-7151128343/10000000000) pt127.2 hd8.1 (by norm_num)) (imul_nx (-19386227/2000000000) (19386227/2000000000) pt127.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722382701/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-881774651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-106063171/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-24947343/156250000) := imul_px (-106063171/625000000) (-24947343/156250000) hp8 hc8 (by norm_num)
  have hi8 : (-1735357213/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-817395471/5000000000) := imul_px (-1735357213/10000000000) (-817395471/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-257868373/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (13028067/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (166237519/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (977154321/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp55 rp56 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (7860021619272644689/256000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (183483/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (5719/1024) (475/32768) (by norm_num) hx9
  have hc9r : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7753036551/10000000000) := cos_encl2 _ (5719/1024) (isub (7565856137/10000000000) (7753036551/10000000000) (imul_nn (7659043953/10000000000) (1531969747/2000000000) pt128.1 hd9.1 (by norm_num)) (imul_nx (-11648477/1250000000) (11648477/1250000000) pt128.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316874519/10000000000) := sin_encl2 _ (5719/1024) (iadd (-6539621971/10000000000) (-6316874519/10000000000) (imul_py (-1285717191/2000000000) (-1285582107/2000000000) pt128.2 hd9.1 (by norm_num)) (imul_px (-6939751/625000000) (6939751/625000000) pt128.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7753036551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316874519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (807004719/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (342342181/2000000000) := imul_nn (807004719/5000000000) (342342181/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1443813939/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-84222913/625000000) := imul_px (-1443813939/10000000000) (-84222913/625000000) hp9 hs9 (by norm_num)
  have hS9 : (271228213/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2128609049/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1111338901/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-370412287/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (3294769009563841099/102400000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (199111/262144) (207161/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1587/2048) (4025/262144) (by norm_num) hx10
  have hc10r : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1813079603/2500000000) := cos_encl2 _ (1587/2048) (isub (1759156657/2500000000) (1813079603/2500000000) (imul_nn (7144051417/10000000000) (7144893623/10000000000) pt129.1 hd10.1 (by norm_num)) (imul_px (-107424789/10000000000) (107424789/10000000000) pt129.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7106166859/10000000000) := sin_encl2 _ (1587/2048) (iadd (6885934519/10000000000) (7106166859/10000000000) (imul_nn (3497819167/5000000000) (1749115761/2500000000) pt129.2 hd10.1 (by norm_num)) (imul_px (-21940763/2000000000) (21940763/2000000000) pt129.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1813079603/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7106166859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1393924073/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1489282907/10000000000) := imul_nn (1393924073/10000000000) (1489282907/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (341018161/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (182408787/1250000000) := imul_nn (341018161/2500000000) (182408787/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1375032569/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (904472989/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (252733743/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1088858009/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp61 rp62 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (17155741729229241553/512000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (274121/131072) (278327/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1079/512) (2103/131072) (by norm_num) hx11
  have hc11r : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973836043/10000000000) := cos_encl2 _ (1079/512) (isub (-5250281383/10000000000) (-4973836043/10000000000) (imul_py (-2556193867/5000000000) (-1277932423/2500000000) pt130.1 hd11.1 (by norm_num)) (imul_px (-137893649/10000000000) (137893649/10000000000) pt130.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676413521/10000000000) := sin_encl2 _ (1079/512) (iadd (851125469/1000000000) (8676413521/10000000000) (imul_nn (268540031/312500000) (8594387219/10000000000) pt130.2 hd11.1 (by norm_num)) (imul_nx (-41013151/5000000000) (41013151/5000000000) pt130.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4973836043/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676413521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-252444233/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-921429137/10000000000) := imul_px (-252444233/2500000000) (-921429137/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (39418861/250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (333743721/2000000000) := imul_nn (39418861/250000000) (333743721/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (870144103/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2696462819/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1829488183/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1378788307/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp64 rp65 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (35556529251803084467/1024000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3502473/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6807/2048) (17289/1048576) (by norm_num) hx12
  have hc12r : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392135403/400000000) := cos_encl2 _ (6807/2048) (isub (-9864452381/10000000000) (-392135403/400000000) (imul_py (-1229323391/1250000000) (-1229156291/1250000000) pt131.1 hd12.1 (by norm_num)) (imul_nx (-29865253/10000000000) (29865253/10000000000) pt131.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824462381/5000000000) := sin_encl2 _ (6807/2048) (iadd (-9867389/50000000) (-824462381/5000000000) (imul_py (-1811324387/10000000000) (-72443127/400000000) pt131.2 hd12.1 (by norm_num)) (imul_nx (-162153413/10000000000) (162153413/10000000000) pt131.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-392135403/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824462381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-357409609/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-341669603/2000000000) := imul_px (-357409609/2000000000) (-341669603/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-357516009/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-287343333/10000000000) := imul_px (-357516009/10000000000) (-287343333/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-46759839/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (247028701/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (735986087/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2470233281/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (36701860355903711091/1024000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2338331/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9099/2048) (8987/524288) (by norm_num) hx13
  have hc13r : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2497051117/10000000000) := cos_encl2 _ (9099/2048) (isub (-35348661/125000000) (-2497051117/10000000000) (imul_py (-2662667589/10000000000) (-332784551/1250000000) pt132.1 hd13.1 (by norm_num)) (imul_nx (-165225291/10000000000) (165225291/10000000000) pt132.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4795968001/5000000000) := sin_encl2 _ (9099/2048) (iadd (-9684635489/10000000000) (-4795968001/5000000000) (imul_py (-75304639/78125000) (-9637577699/10000000000) pt132.2 hd13.1 (by norm_num)) (imul_nx (-45641697/10000000000) (45641697/10000000000) pt132.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2497051117/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4795968001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-484872123/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-411325419/10000000000) := imul_px (-484872123/10000000000) (-411325419/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1660533111/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-790013283/5000000000) := imul_px (-1660533111/10000000000) (-790013283/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-265815981/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (115357877/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-188560937/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (178041343/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp70 rp71 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (472028391618141311/12800000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726211/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2805/512) (18429/1048576) (by norm_num) hx14
  have hc14r : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7060140649/10000000000) := cos_encl2 _ (2805/512) (isub (6805774517/10000000000) (7060140649/10000000000) (imul_nn (6932422161/10000000000) (1386698601/2000000000) pt133.1 hd14.1 (by norm_num)) (imul_nx (-31661911/2500000000) (31661911/2500000000) pt133.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083045663/10000000000) := sin_encl2 _ (2805/512) (iadd (-7327874537/10000000000) (-7083045663/10000000000) (imul_py (-7206016567/10000000000) (-7204903633/10000000000) pt133.2 hd14.1 (by norm_num)) (imul_px (-12185797/1000000000) (12185797/1000000000) pt133.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7060140649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083045663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1064157193/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (575202373/5000000000) := imul_nn (1064157193/10000000000) (575202373/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-119403027/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-553755783/5000000000) := imul_px (-119403027/1000000000) (-553755783/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (532525231/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1727194131/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1382591207/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-217304851/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2499081/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2607099/16777216) := rpow_mid 15 (by norm_num) rp73 rp74 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (38749490327558086739/1024000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (149089/1048576) (186783/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (41/256) (18847/1048576) (by norm_num) hx15
  have hc15r : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (12375859/12500000) := cos_encl2 _ (41/256) (isub (9841765723/10000000000) (12375859/12500000) (imul_nn (1233803643/1250000000) (9872023779/10000000000) pt134.1 hd15.1 (by norm_num)) (imul_px (-28663421/10000000000) (28663421/10000000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1772163357/10000000000) := sin_encl2 _ (41/256) (iadd (56681129/400000000) (1772163357/10000000000) (imul_nn (99654187/625000000) (159472459/1000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-177438767/10000000000) (177438767/10000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (12375859/12500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1772163357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (58639931/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (307703873/2000000000) := imul_nn (58639931/400000000) (307703873/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (211076039/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (275385697/10000000000) := imul_nn (211076039/10000000000) (275385697/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (999261753/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (408214187/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-36609849/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (29040423/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1194105/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2493951/16777216) := rpow_mid 16 (by norm_num) rp90 rp91 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (19836486013257795089/512000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1133489/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (17/16) (19377/1048576) (by norm_num) hx16
  have hc16r : (4704634741/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (628540953/1250000000) := cos_encl2 _ (17/16) (isub (4704634741/10000000000) (628540953/1250000000) (imul_nn (4866065687/10000000000) (2433448339/5000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-80715473/5000000000) (80715473/5000000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644320707/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4412843213/5000000000) := sin_encl2 _ (17/16) (iadd (8644320707/10000000000) (4412843213/5000000000) (imul_nn (8734257781/10000000000) (1091968669/1250000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-44968537/5000000000) (44968537/5000000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4704634741/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (628540953/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644320707/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4412843213/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (167424317/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (747466249/10000000000) := imul_nn (167424317/2500000000) (747466249/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (76906581/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1311947673/10000000000) := imul_nn (76906581/625000000) (1311947673/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1334110387/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (802635949/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3686883/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1370028519/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (572137/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2392141/16777216) := rpow_mid 17 (by norm_num) rp93 rp94 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (10135112435021736071/256000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (495663/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3911/2048) (4945/262144) (by norm_num) hx17
  have hc17r : (-3502140227/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3145730633/10000000000) := cos_encl2 _ (3911/2048) (isub (-3502140227/10000000000) (-3145730633/10000000000) (imul_py (-3324231153/10000000000) (-3323639707/10000000000) pt136.1 hd17.1 (by norm_num)) (imul_px (-88954537/5000000000) (88954537/5000000000) pt136.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1873383669/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186751351/1250000000) := sin_encl2 _ (3911/2048) (iadd (1873383669/2000000000) (1186751351/1250000000) (imul_nn (9429625571/10000000000) (4715651791/5000000000) pt136.2 hd17.1 (by norm_num)) (imul_nx (-31353613/5000000000) (31353613/5000000000) pt136.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3502140227/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3145730633/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1873383669/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1186751351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-499344661/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-429103109/10000000000) := imul_px (-499344661/10000000000) (-429103109/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (638861723/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (676840917/5000000000) := imul_nn (638861723/5000000000) (676840917/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2168876113/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (896019159/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (668356787/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2723710353/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1120023949/10000000000) (-80485637/1250000000) hM hS17 (by norm_num)
  have e2 := imul_nn (9339372329/5000000000) (9524009163/2500000000) hT hI17 (by norm_num)
  have e3 := icmul (-8488859237/10000000000) (-7294752853/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (283433171/312500000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (30157398703/10000000000) := iadd (283433171/312500000) (30157398703/10000000000) (iadd (17558720709/10000000000) (9363037889/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15153539209/5000000000) (25064910947/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-425579743/5000000000) (-198418421/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (10860649291/5000000000) (11506295589/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3845662041/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (14629841399/5000000000) := isub (3845662041/5000000000) (14629841399/5000000000) (isub (1535195763/500000000) (2549049069/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (25477997/2000000000) (156045207/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (1785443827/1000000000) (3786739857/2000000000) hT hi17 (by norm_num)
  have hY := iadd (3596365651/2000000000) (4772436123/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6984242097/10000000000) (-5996129283/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-211512787/5000000000) (-94831037/2500000000) hM hi17 (by norm_num)
  have hYI := isub (-6604917949/10000000000) (-5573103709/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1958507597447/10000000000) (-195466515541/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (26200561523/5000000000) (56821441651/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (20968822381/2500000000) (1528078613/156250000) hw hr17 (by norm_num)
  have g2 := imul_nn (6695414351/10000000000) (1538363067/2000000000) hwi hi17 (by norm_num)
  have hZ := iadd (724565631/80000000) (105488846567/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2770848/9765625) (-2248548481/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-132559807821/5000000000) (-124876074907/5000000000) hw hi17 (by norm_num)
  have hZI := isub (123457400731/5000000000) (262871067161/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-484949/156250000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (10841793383/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11688242609/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (8462681359/2500000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_zero
  have hdI : (11688242609/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (11/16) (45/64) (28645/2048) (2392141/16777216) (0) (11688242609/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (1985520098711295603/204800000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (448433/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6997/2048) (625/131072) (by norm_num) hx2
  have hc2r : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-600714951/625000000) := cos_encl2 _ (6997/2048) (isub (-385497489/400000000) (-600714951/625000000) (imul_py (-962449293/1000000000) (-9624383511/10000000000) pt137.1 hd2.1 (by norm_num)) (imul_nx (-2588859/2000000000) (2588859/2000000000) pt137.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2668691211/10000000000) := sin_encl2 _ (6997/2048) (iadd (-345063549/1250000000) (-2668691211/10000000000) (imul_py (-2714615233/10000000000) (-271458437/1000000000) pt137.2 hd2.1 (by norm_num)) (imul_nx (-45893159/10000000000) (45893159/10000000000) pt137.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-600714951/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2668691211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-299208243/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-147593287/250000000) := imul_px (-299208243/500000000) (-147593287/250000000) hp2 hc2 (by norm_num)
  have hi2 : (-107129993/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-819608591/5000000000) := imul_px (-107129993/625000000) (-819608591/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (200791757/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (102406713/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-107129993/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-819608591/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (3146974900887131381/204800000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2951261/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5749/2048) (7773/1048576) (by norm_num) hx3
  have hc3r : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271421/10000000000) := cos_encl2 _ (5749/2048) (isub (-9470198591/10000000000) (-9421271421/10000000000) (imul_py (-2361466193/2500000000) (-236140131/250000000) pt138.1 hd3.1 (by norm_num)) (imul_px (-24333819/10000000000) (24333819/10000000000) pt138.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3352648151/10000000000) := sin_encl2 _ (5749/2048) (iadd (3212515257/10000000000) (3352648151/10000000000) (imul_nn (3282536607/10000000000) (3282626801/10000000000) pt138.2 hd3.1 (by norm_num)) (imul_nx (-1400427/200000000) (1400427/200000000) pt138.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3352648151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-444977831/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-870288977/2000000000) := imul_px (-444977831/1000000000) (-870288977/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1483778829/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (787657243/5000000000) := imul_nn (1483778829/10000000000) (787657243/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-43394317/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-51035273/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-230301059/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-7987837/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (3971040197425255191/204800000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566297/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1125/2048) (9703/1048576) (by norm_num) hx4
  have hc4r : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (428856461/500000000) := cos_encl2 _ (1125/2048) (isub (8480138201/10000000000) (428856461/500000000) (imul_nn (1705690227/2000000000) (4264408143/5000000000) pt139.1 hd4.1 (by norm_num)) (imul_px (-24156467/5000000000) (24156467/5000000000) pt139.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299964683/10000000000) := sin_encl2 _ (1125/2048) (iadd (2570949157/5000000000) (5299964683/10000000000) (imul_nn (1305204933/2500000000) (1044208653/2000000000) pt139.2 hd4.1 (by norm_num)) (imul_px (-39460709/5000000000) (39460709/5000000000) pt139.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (428856461/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299964683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3199479517/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (33069369/100000000) := imul_nn (3199479517/10000000000) (33069369/100000000) hp4 hc4 (by norm_num)
  have hi4 : (484997943/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (408683333/2000000000) := imul_nn (484997943/2500000000) (408683333/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2765536347/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (610352107/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1709690713/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1979513969/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (9220469800329613743/409600000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479877/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (235/64) (1403/131072) (by norm_num) hx5
  have hc5r : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1071501279/1250000000) := cos_encl2 _ (235/64) (isub (-347231263/400000000) (-1071501279/1250000000) (imul_py (-8626643007/10000000000) (-5391343/6250000) pt140.1 hd5.1 (by norm_num)) (imul_nx (-6767321/1250000000) (6767321/1250000000) pt140.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4965139627/10000000000) := sin_encl2 _ (235/64) (iadd (-5150109253/10000000000) (-4965139627/10000000000) (imul_py (-1264442329/2500000000) (-1264369891/2500000000) pt140.2 hd5.1 (by norm_num)) (imul_nx (-92339937/10000000000) (92339937/10000000000) pt140.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1071501279/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4965139627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2870894177/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2764516647/10000000000) := imul_px (-2870894177/10000000000) (-2764516647/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1703235883/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1601282637/10000000000) := imul_px (-1703235883/10000000000) (-1601282637/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-10535783/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17952743/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (645483/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (94557833/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp46 rp47 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (10264989999202176209/409600000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628231/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12745/2048) (3129/262144) (by norm_num) hx6
  have hc6r : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (624321451/625000000) := cos_encl2 _ (12745/2048) (isub (1994821517/2000000000) (624321451/625000000) (imul_nn (499063493/500000000) (9981980941/10000000000) pt141.1 hd6.1 (by norm_num)) (imul_nx (-286491/400000000) (286491/400000000) pt141.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60107193/1250000000) := sin_encl2 _ (12745/2048) (iadd (-719193889/10000000000) (-60107193/1250000000) (imul_py (-60004709/1000000000) (-600004343/10000000000) pt141.2 hd6.1 (by norm_num)) (imul_px (-119146799/10000000000) (119146799/10000000000) pt141.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (624321451/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-60107193/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (707418161/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1457201167/5000000000) := imul_nn (707418161/2500000000) (1457201167/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-209829843/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-17052521/1250000000) := imul_px (-209829843/10000000000) (-17052521/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1362157407/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1600823111/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-203375013/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (60452791/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (11148119243932537291/409600000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1092789/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4295/2048) (6731/524288) (by norm_num) hx7
  have hc7r : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-614071921/1250000000) := cos_encl2 _ (4295/2048) (isub (-641874943/1250000000) (-614071921/1250000000) (imul_py (-200959779/400000000) (-5023580437/10000000000) pt142.1 hd7.1 (by norm_num)) (imul_px (-111005069/10000000000) (111005069/10000000000) pt142.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (87108563/100000000) := sin_encl2 _ (4295/2048) (iadd (8581143999/10000000000) (87108563/100000000) (imul_nn (2161410967/2500000000) (8646356431/10000000000) pt142.2 hd7.1 (by norm_num)) (imul_nx (-64499869/10000000000) (64499869/10000000000) pt142.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-614071921/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (87108563/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1347521677/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-625272577/5000000000) := imul_px (-1347521677/10000000000) (-625272577/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1092207981/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (35717103/156250000) := imul_nn (1092207981/5000000000) (35717103/156250000) hp7 hs7 (by norm_num)
  have hS7 : (1376793137/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (487775267/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1981040949/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (631926439/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (11913120592278423829/409600000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1043233/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4061/1024) (3617/262144) (by norm_num) hx8
  have hc8r : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3344657797/5000000000) := cos_encl2 _ (4061/1024) (isub (-3446259823/5000000000) (-3344657797/5000000000) (imul_py (-6791240847/10000000000) (-6790594393/10000000000) pt143.1 hd8.1 (by norm_num)) (imul_nx (-101278799/10000000000) (101278799/10000000000) pt143.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3622916117/5000000000) := sin_encl2 _ (4061/1024) (iadd (-743393877/1000000000) (-3622916117/5000000000) (imul_py (-3670117429/5000000000) (-3669768073/5000000000) pt143.2 hd8.1 (by norm_num)) (imul_nx (-11712989/1250000000) (11712989/1250000000) pt143.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3344657797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3622916117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-825037989/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-48444707/312500000) := imul_px (-825037989/5000000000) (-48444707/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-1779692249/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-419800459/2500000000) := imul_px (-1779692249/10000000000) (-419800459/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-273282841/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (100217611/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2013487/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (10606299/125000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp55 rp56 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (3146974900888460509/102400000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2935557/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11497/2048) (7675/524288) (by norm_num) hx9
  have hc9r : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932681743/10000000000) := cos_encl2 _ (11497/2048) (isub (3875082277/5000000000) (7932681743/10000000000) (imul_nn (3920501513/5000000000) (7841843271/10000000000) pt144.1 hd9.1 (by norm_num)) (imul_nx (-11354809/1250000000) (11354809/1250000000) pt144.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044909341/5000000000) := sin_encl2 _ (11497/2048) (iadd (-6320075503/10000000000) (-3044909341/5000000000) (imul_py (-6205279537/10000000000) (-775576831/1250000000) pt144.2 hd9.1 (by norm_num)) (imul_px (-57397983/5000000000) (57397983/5000000000) pt144.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7932681743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044909341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (413331899/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (875686433/5000000000) := imul_nn (413331899/2500000000) (875686433/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-697671299/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-649564613/5000000000) := imul_px (-697671299/5000000000) (-649564613/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (276008951/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (215224331/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-596996949/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-225312653/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (1319150999775752719/40960000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (860301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1649/2048) (16013/1048576) (by norm_num) hx10
  have hc10r : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3519971579/5000000000) := cos_encl2 _ (1649/2048) (isub (6818939107/10000000000) (3519971579/5000000000) (imul_nn (3464518553/5000000000) (6929845159/10000000000) pt145.1 hd10.1 (by norm_num)) (imul_px (-110097999/10000000000) (110097999/10000000000) pt145.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (182883791/250000000) := sin_encl2 _ (1649/2048) (iadd (7102857053/10000000000) (182883791/250000000) (imul_nn (3604342007/5000000000) (7209524679/10000000000) pt145.2 hd10.1 (by norm_num)) (imul_px (-105826961/10000000000) (105826961/10000000000) pt145.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3519971579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (182883791/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (270160231/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (722835541/5000000000) := imul_nn (270160231/2000000000) (722835541/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (703522011/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (375556737/2500000000) := imul_nn (703522011/5000000000) (375556737/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (273084591/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (449739299/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (53262531/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (525800821/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp61 rp62 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (6868771008928249693/204800000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2225843/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1095/512) (16717/1048576) (by norm_num) hx11
  have hc11r : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5243335887/10000000000) := cos_encl2 _ (1095/512) (isub (-1378206423/2500000000) (-5243335887/10000000000) (imul_py (-5378422543/10000000000) (-1344434759/2500000000) pt146.1 hd11.1 (by norm_num)) (imul_px (-134403149/10000000000) (134403149/10000000000) pt146.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1703240173/2000000000) := sin_encl2 _ (1095/512) (iadd (8343637703/10000000000) (1703240173/2000000000) (imul_nn (21073459/25000000) (1053806871/1250000000) pt146.2 hd11.1 (by norm_num)) (imul_nx (-85745897/10000000000) (85745897/10000000000) pt146.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5243335887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1703240173/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-212054319/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-3794357/39062500) := imul_px (-212054319/2000000000) (-3794357/39062500) hp11 hc11 (by norm_num)
  have hi11 : (1545702517/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1637905201/10000000000) := imul_nn (1545702517/10000000000) (1637905201/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (334114863/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2626559/10000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1758752641/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2689506843/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp64 rp65 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (14236030196630083927/409600000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3536729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3437/1024) (17241/1048576) (by norm_num) hx12
  have hc12r : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2433425491/2500000000) := cos_encl2 _ (3437/1024) (isub (-4902566869/5000000000) (-2433425491/2500000000) (imul_py (-1954015637/2000000000) (-9768757517/10000000000) pt147.1 hd12.1 (by norm_num)) (imul_nx (-35055553/10000000000) (35055553/10000000000) pt147.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971104029/10000000000) := sin_encl2 _ (3437/1024) (iadd (-2292677319/10000000000) (-1971104029/10000000000) (imul_py (-2132034773/10000000000) (-85269863/400000000) pt147.2 hd12.1 (by norm_num)) (imul_nx (-80321273/5000000000) (80321273/5000000000) pt147.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2433425491/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971104029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-55509433/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-424051241/2500000000) := imul_px (-55509433/312500000) (-424051241/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-415342319/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2747893/80000000) := imul_px (-415342319/10000000000) (-2747893/80000000) hp12 hs12 (by norm_num)
  have hS12 : (-105727541/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (232588509/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (671705161/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1173010109/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (14694594868891771671/409600000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1177965/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (573/128) (4461/262144) (by norm_num) hx13
  have hc13r : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2170664883/10000000000) := cos_encl2 _ (573/128) (isub (-1250965103/5000000000) (-2170664883/10000000000) (imul_py (-23364667/100000000) (-2336128389/10000000000) pt148.1 hd13.1 (by norm_num)) (imul_nx (-82731753/5000000000) (82731753/5000000000) pt148.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9682047307/10000000000) := sin_encl2 _ (573/128) (iadd (-9762976197/10000000000) (-9682047307/10000000000) (imul_py (-9723215691/10000000000) (-9721807813/10000000000) pt148.2 hd13.1 (by norm_num)) (imul_nx (-19880253/5000000000) (19880253/5000000000) pt148.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2170664883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9682047307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-428982377/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-17878081/500000000) := imul_px (-428982377/10000000000) (-17878081/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1673965453/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1594870103/10000000000) := imul_px (-1673965453/10000000000) (-1594870103/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-267354959/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (17899763/312500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-330555131/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (150230023/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp70 rp71 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (188989493017005491/5120000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5799951/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2823/512) (18447/1048576) (by norm_num) hx14
  have hc14r : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228278083/312500000) := cos_encl2 _ (2823/512) (isub (7058975909/10000000000) (228278083/312500000) (imul_nn (1795345387/2500000000) (7182493017/10000000000) pt149.1 hd14.1 (by norm_num)) (imul_nx (-122405639/10000000000) (122405639/10000000000) pt149.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3415212113/5000000000) := sin_encl2 _ (2823/512) (iadd (-1771053987/2500000000) (-3415212113/5000000000) (imul_py (-6957858441/10000000000) (-6956781733/10000000000) pt149.2 hd14.1 (by norm_num)) (imul_px (-126357507/10000000000) (126357507/10000000000) pt149.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (228278083/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3415212113/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1103747997/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1190286497/10000000000) := imul_nn (1103747997/10000000000) (1190286497/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-577163831/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-267002861/2500000000) := imul_px (-577163831/5000000000) (-267002861/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (569038079/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1763078913/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1484882793/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-316861329/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2499081/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2607099/16777216) := rpow_mid 15 (by norm_num) rp73 rp74 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (15514419602109181559/409600000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (224099/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (401/2048) (18787/1048576) (by norm_num) hx15
  have hc15r : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843779177/10000000000) := cos_encl2 _ (401/2048) (isub (9772490263/10000000000) (9843779177/10000000000) (imul_nn (1961469507/2000000000) (1961784381/2000000000) pt150.1 hd15.1 (by norm_num)) (imul_px (-4357159/1250000000) (4357159/1250000000) pt150.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2121264083/10000000000) := sin_encl2 _ (401/2048) (iadd (4423663/25000000) (2121264083/10000000000) (imul_nn (1945208509/10000000000) (972760387/5000000000) pt150.2 hd15.1 (by norm_num)) (imul_px (-175743309/10000000000) (175743309/10000000000) pt150.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843779177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2121264083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (727839611/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1529676131/10000000000) := imul_nn (727839611/5000000000) (1529676131/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (16473371/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (164817139/5000000000) := imul_nn (16473371/625000000) (164817139/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2024717301/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (823188761/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1221308857/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (12772949/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1194105/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2493951/16777216) := rpow_mid 16 (by norm_num) rp90 rp91 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (7942080394853162909/204800000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132595/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1125/1024) (19405/1048576) (by norm_num) hx16
  have hc16r : (2191275137/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4712953809/10000000000) := cos_encl2 _ (1125/1024) (isub (2191275137/5000000000) (4712953809/10000000000) (imul_nn (1136840659/2500000000) (4548141447/10000000000) pt151.1 hd16.1 (by norm_num)) (imul_px (-82406181/5000000000) (82406181/5000000000) pt151.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1102521327/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4495015949/5000000000) := sin_encl2 _ (1125/1024) (iadd (1102521327/1250000000) (4495015949/5000000000) (imul_nn (7123471/8000000) (2226465941/2500000000) pt151.2 hd16.1 (by norm_num)) (imul_px (-42084067/5000000000) (42084067/5000000000) pt151.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2191275137/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4712953809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1102521327/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4495015949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (623849057/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (175146399/2500000000) := imul_nn (623849057/10000000000) (175146399/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1255537251/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1336377803/10000000000) := imul_nn (1255537251/10000000000) (1336377803/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1324283179/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (24958379/62500000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (17114197/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (42160961/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (572137/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2392141/16777216) := rpow_mid 17 (by norm_num) rp93 rp94 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (4057869812023169051/102400000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1030757/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (997/512) (9829/524288) (by norm_num) hx17
  have hc17r : (-1925368759/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750701477/5000000000) := cos_encl2 _ (997/512) (isub (-1925368759/5000000000) (-1750701477/5000000000) (imul_py (-735278653/2000000000) (-3675747207/10000000000) pt152.1 hd17.1 (by norm_num)) (imul_px (-174344253/10000000000) (174344253/10000000000) pt152.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229127739/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368607099/10000000000) := sin_encl2 _ (997/512) (iadd (9229127739/10000000000) (9368607099/10000000000) (imul_nn (1162256287/1250000000) (4649842271/5000000000) pt152.2 hd17.1 (by norm_num)) (imul_nx (-68922557/10000000000) (68922557/10000000000) pt152.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1925368759/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1750701477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229127739/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9368607099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-549048609/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-477619691/10000000000) := imul_px (-549048609/10000000000) (-477619691/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (314731923/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (166975179/1250000000) := imul_nn (314731923/2500000000) (166975179/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2099517749/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3515720949/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (646578043/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (335619023/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (549599/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2299961/16777216) := rpow_mid 18 (by norm_num) rp154 rp155 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (2069867475122717287/51200000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2900527/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2813/1024) (20015/1048576) (by norm_num) hx18
  have hc18r : (-1861033977/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156753663/10000000000) := cos_encl2 _ (2813/1024) (isub (-1861033977/2000000000) (-9156753663/10000000000) (imul_py (-4615901331/5000000000) (-4615060443/5000000000) pt153.1 hd18.1 (by norm_num)) (imul_px (-73367223/10000000000) (73367223/10000000000) pt153.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3666757739/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2009943699/5000000000) := sin_encl2 _ (2813/1024) (iadd (3666757739/10000000000) (2009943699/5000000000) (imul_nn (3842972463/10000000000) (1921836337/5000000000) pt153.2 hd18.1 (by norm_num)) (imul_nx (-44053681/2500000000) (44053681/2500000000) pt153.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1861033977/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156753663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3666757739/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2009943699/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-255126093/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1199851669/10000000000) := imul_px (-255126093/2000000000) (-1199851669/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (24023609/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (110215953/2000000000) := imul_nn (24023609/500000000) (110215953/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (205971821/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (14474183/62500000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (886814133/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3236031949/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-14474183/200000000) (-244591537/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (24807412929/10000000000) (22652223643/5000000000) hT hI18 (by norm_num)
  have e3 := icmul (-2296134837/1000000000) (-10798665021/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (1122355409/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (23462525707/10000000000) := iadd (1122355409/10000000000) (23462525707/10000000000) (iadd (24083703779/10000000000) (45059855749/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (576178009/500000000) (101319281/31250000) hT hS18 (by norm_num)
  have f2 := imul_py (-202251997/2000000000) (-526545891/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (216212481/250000000) (991943577/1000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (2130670301/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (4956986133/2000000000) := isub (2130670301/10000000000) (4956986133/2000000000) (isub (12050106071/10000000000) (6686685981/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (89051491/2500000000) (398634521/10000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (6720276169/10000000000) (771511671/1000000000) hT hi18 (by norm_num)
  have hY := iadd (7076482133/10000000000) (8113751231/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1785882651/1000000000) (-16782105009/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-172212427/10000000000) (-71320089/5000000000) hM hi18 (by norm_num)
  have hYI := isub (-4429046583/2500000000) (-8304946291/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-200929/1024) (-979175673723/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (52450561523/10000000000) (91/16) hT h2s (by norm_num)
  have g1 := imul_nx (29371639159/1250000000) (125151930519/5000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (2520103563/10000000000) (783566541/2500000000) hwi hi18 (by norm_num)
  have hZ := iadd (47498643367/2000000000) (126719063601/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-725514827/1000000000) (-3146644689/5000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-108132720803/10000000000) (-94093334111/10000000000) hw hi18 (by norm_num)
  have hZI := isub (86838185841/10000000000) (4073577257/400000000) g3 g4 (by norm_num)
  have hPR2 : (-917507287/5000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (2637201163/1250000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1083764523/1000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (34114502681/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_zero
  have hdI : (1083764523/1000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (11/16) (45/64) (14) (2299961/16777216) (0) (1083764523/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp95 rp96 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (4959121503309465663/512000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1788795/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3489/1024) (2427/524288) (by norm_num) hx2
  have hc2r : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409251741/2500000000) := cos_encl2 _ (3489/1024) (isub (-1207676907/1250000000) (-2409251741/2500000000) (imul_py (-2412315701/2500000000) (-1206144927/1250000000) pt121.1 hd2.1 (by norm_num)) (imul_nx (-3038113/2500000000) (3038113/2500000000) pt121.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645128523/2500000000) := sin_encl2 _ (3489/1024) (iadd (-533975541/2000000000) (-645128523/2500000000) (imul_py (-2625209963/10000000000) (-1312590917/5000000000) pt121.2 hd2.1 (by norm_num)) (imul_nx (-22333871/5000000000) (22333871/5000000000) pt121.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1207676907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2409251741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-533975541/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-645128523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5934431649/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5855672069/10000000000) := imul_px (-5934431649/10000000000) (-5855672069/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1639946771/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1567981049/10000000000) := imul_px (-1639946771/10000000000) (-1567981049/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4065568351/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4144327931/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1639946771/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1567981049/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (7860021619269325001/512000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183483/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5719/2048) (475/65536) (by norm_num) hx3
  have hc3r : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728387/10000000000) := cos_encl2 _ (5719/2048) (isub (-2355390061/2500000000) (-9371728387/10000000000) (imul_py (-375870709/400000000) (-4698260453/5000000000) pt122.1 hd3.1 (by norm_num)) (imul_px (-24792519/10000000000) (24792519/10000000000) pt122.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488743897/10000000000) := sin_encl2 _ (5719/2048) (iadd (838109979/2500000000) (3488743897/10000000000) (imul_nn (1710273491/5000000000) (3420636831/10000000000) pt122.2 hd3.1 (by norm_num)) (imul_nx (-34053533/5000000000) (34053533/5000000000) pt122.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355390061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (838109979/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488743897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2175790547/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4254893129/10000000000) := imul_px (-2175790547/5000000000) (-4254893129/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1522053667/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1611362831/10000000000) := imul_nn (1522053667/10000000000) (1611362831/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-286012743/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-55282599/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7368319/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (21690891/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp99 rp100 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (9918243006625585011/512000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (566745/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (17/32) (9689/1048576) (by norm_num) hx4
  have hc4r : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8668556461/10000000000) := cos_encl2 _ (17/32) (isub (4287282537/5000000000) (8668556461/10000000000) (imul_nn (1724275347/2000000000) (10777181/12500000) pt123.1 hd4.1 (by norm_num)) (imul_px (-46811661/10000000000) (46811661/10000000000) pt123.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145780769/10000000000) := sin_encl2 _ (17/32) (iadd (2493116027/5000000000) (5145780769/10000000000) (imul_nn (2532949137/5000000000) (5066114549/10000000000) pt123.2 hd4.1 (by norm_num)) (imul_px (-3983311/500000000) (3983311/500000000) pt123.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287282537/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8668556461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2493116027/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145780769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (791446009/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3270570609/10000000000) := imul_nn (791446009/2500000000) (3270570609/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1840948631/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (970729061/5000000000) := imul_nn (1840948631/10000000000) (970729061/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2879771293/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3160005411/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1723055527/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (62026247/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp101 rp102 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (23029447089006186603/1024000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3839489/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7477/2048) (11265/1048576) (by norm_num) hx5
  have hc5r : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8678044727/10000000000) := cos_encl2 _ (7477/2048) (isub (-8783305843/10000000000) (-8678044727/10000000000) (imul_py (-4365463603/5000000000) (-2182605841/2500000000) pt124.1 hd5.1 (by norm_num)) (imul_nx (-52378637/10000000000) (52378637/10000000000) pt124.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956292619/2000000000) := sin_encl2 _ (7477/2048) (iadd (-248466981/500000000) (-956292619/2000000000) (imul_py (-1218885509/2500000000) (-4875260679/10000000000) pt124.2 hd5.1 (by norm_num)) (imul_nx (-5862349/625000000) (5862349/625000000) pt124.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8783305843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8678044727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-248466981/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-956292619/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-22130181/78125000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2729210187/10000000000) := imul_px (-22130181/78125000) (-2729210187/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-801319319/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-60150037/400000000) := imul_px (-801319319/5000000000) (-60150037/400000000) hp5 hs5 (by norm_num)
  have hS5 : (75373/16000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (53849403/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (120416889/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (481088979/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp103 rp104 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (25638286245170874389/1024000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3256659/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12697/2048) (6227/524288) (by norm_num) hx6
  have hc6r : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975080371/10000000000) := cos_encl2 _ (12697/2048) (isub (1990914199/2000000000) (9975080371/10000000000) (imul_nn (9964474249/10000000000) (9965177117/10000000000) pt125.1 hd6.1 (by norm_num)) (imul_nx (-4951627/5000000000) (4951627/5000000000) pt125.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178849433/2500000000) := sin_encl2 _ (12697/2048) (iadd (-238042639/2500000000) (-178849433/2500000000) (imul_py (-16676271/200000000) (-416877369/5000000000) pt125.2 hd6.1 (by norm_num)) (imul_px (-59178503/5000000000) (59178503/5000000000) pt125.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1990914199/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9975080371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-238042639/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178849433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2746161817/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2829951599/10000000000) := imul_nn (2746161817/10000000000) (2829951599/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-13506641/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-197356363/10000000000) := imul_px (-13506641/500000000) (-197356363/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1396634971/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3260746823/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-149715931/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (35466577/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp105 rp106 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (27844028322819109111/1024000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1079103/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2121/1024) (6849/524288) (by norm_num) hx7
  have hc7r : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2341779001/5000000000) := cos_encl2 _ (2121/1024) (isub (-1228297621/2500000000) (-2341779001/5000000000) (imul_py (-4798578967/10000000000) (-4798169519/10000000000) pt126.1 hd7.1 (by norm_num)) (imul_px (-114611517/10000000000) (114611517/10000000000) pt126.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4418074079/5000000000) := sin_encl2 _ (2121/1024) (iadd (8710027737/10000000000) (4418074079/5000000000) (imul_nn (4386356821/5000000000) (8773462253/10000000000) pt126.2 hd7.1 (by norm_num)) (imul_nx (-12537181/2000000000) (12537181/2000000000) pt126.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1228297621/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2341779001/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710027737/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4418074079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-312675801/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1156541979/10000000000) := imul_px (-312675801/2500000000) (-1156541979/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2150824803/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1124666227/5000000000) := imul_nn (2150824803/10000000000) (1124666227/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (771283369/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (526051211/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (250138609/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (253306507/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (29754729019883394409/1024000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2072167/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4033/1024) (7271/524288) (by norm_num) hx8
  have hc8r : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722382701/2500000000) := cos_encl2 _ (4033/1024) (isub (-3544285231/5000000000) (-1722382701/2500000000) (imul_py (-3494693351/5000000000) (-1747178641/2500000000) pt127.1 hd8.1 (by norm_num)) (imul_nx (-1239797/125000000) (1239797/125000000) pt127.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-881774651/1250000000) := sin_encl2 _ (4033/1024) (iadd (-1812186809/2500000000) (-881774651/1250000000) (imul_py (-7151816101/10000000000) (-7151128343/10000000000) pt127.2 hd8.1 (by norm_num)) (imul_nx (-19386227/2000000000) (19386227/2000000000) pt127.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3544285231/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722382701/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1812186809/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-881774651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1642758963/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-386396703/2500000000) := imul_px (-1642758963/10000000000) (-386396703/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1679879541/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-791263911/5000000000) := imul_px (-1679879541/10000000000) (-791263911/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-4007689/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (34913627/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (321229331/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29704289/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (7860021619272644689/256000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (183483/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (5719/1024) (475/32768) (by norm_num) hx9
  have hc9r : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7753036551/10000000000) := cos_encl2 _ (5719/1024) (isub (7565856137/10000000000) (7753036551/10000000000) (imul_nn (7659043953/10000000000) (1531969747/2000000000) pt128.1 hd9.1 (by norm_num)) (imul_nx (-11648477/1250000000) (11648477/1250000000) pt128.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316874519/10000000000) := sin_encl2 _ (5719/1024) (iadd (-6539621971/10000000000) (-6316874519/10000000000) (imul_py (-1285717191/2000000000) (-1285582107/2000000000) pt128.2 hd9.1 (by norm_num)) (imul_px (-6939751/625000000) (6939751/625000000) pt128.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7565856137/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7753036551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6539621971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316874519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1559537959/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (330788517/2000000000) := imul_nn (1559537959/10000000000) (330788517/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-34877171/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-651043677/5000000000) := imul_px (-34877171/250000000) (-651043677/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (729672867/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2212560617/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1073857509/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-175775053/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp111 rp112 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (3294769009563841099/102400000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (199111/262144) (207161/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1587/2048) (4025/262144) (by norm_num) hx10
  have hc10r : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1813079603/2500000000) := cos_encl2 _ (1587/2048) (isub (1759156657/2500000000) (1813079603/2500000000) (imul_nn (7144051417/10000000000) (7144893623/10000000000) pt129.1 hd10.1 (by norm_num)) (imul_px (-107424789/10000000000) (107424789/10000000000) pt129.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7106166859/10000000000) := sin_encl2 _ (1587/2048) (iadd (6885934519/10000000000) (7106166859/10000000000) (imul_nn (3497819167/5000000000) (1749115761/2500000000) pt129.2 hd10.1 (by norm_num)) (imul_px (-21940763/2000000000) (21940763/2000000000) pt129.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1759156657/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1813079603/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6885934519/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7106166859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (268933077/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1436653807/10000000000) := imul_nn (268933077/2000000000) (1436653807/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (26317377/200000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1407701799/10000000000) := imul_nn (26317377/200000000) (1407701799/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2804011119/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (456151803/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (242011341/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1056151693/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp113 rp114 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (17155741729229241553/512000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (274121/131072) (278327/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1079/512) (2103/131072) (by norm_num) hx11
  have hc11r : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973836043/10000000000) := cos_encl2 _ (1079/512) (isub (-5250281383/10000000000) (-4973836043/10000000000) (imul_py (-2556193867/5000000000) (-1277932423/2500000000) pt130.1 hd11.1 (by norm_num)) (imul_px (-137893649/10000000000) (137893649/10000000000) pt130.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676413521/10000000000) := sin_encl2 _ (1079/512) (iadd (851125469/1000000000) (8676413521/10000000000) (imul_nn (268540031/312500000) (8594387219/10000000000) pt130.2 hd11.1 (by norm_num)) (imul_nx (-41013151/5000000000) (41013151/5000000000) pt130.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5250281383/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4973836043/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (851125469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676413521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-15197557/156250000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-443772259/5000000000) := imul_px (-15197557/156250000) (-443772259/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1518770901/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (401838391/2500000000) := imul_nn (1518770901/10000000000) (401838391/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1831367471/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1380834953/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (880391121/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2663505257/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (730905/4194304) := rpow_mid 12 (by norm_num) rp115 rp116 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (35556529251803084467/1024000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3502473/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6807/2048) (17289/1048576) (by norm_num) hx12
  have hc12r : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392135403/400000000) := cos_encl2 _ (6807/2048) (isub (-9864452381/10000000000) (-392135403/400000000) (imul_py (-1229323391/1250000000) (-1229156291/1250000000) pt131.1 hd12.1 (by norm_num)) (imul_nx (-29865253/10000000000) (29865253/10000000000) pt131.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824462381/5000000000) := sin_encl2 _ (6807/2048) (iadd (-9867389/50000000) (-824462381/5000000000) (imul_py (-1811324387/10000000000) (-72443127/400000000) pt131.2 hd12.1 (by norm_num)) (imul_nx (-162153413/10000000000) (162153413/10000000000) pt131.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9864452381/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-392135403/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9867389/50000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824462381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-53718519/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1643289599/10000000000) := imul_px (-53718519/312500000) (-1643289599/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-34390087/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-138200269/5000000000) := imul_px (-34390087/1000000000) (-138200269/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (112374863/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1118380307/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (354220343/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2387104719/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2763623/16777216) := rpow_mid 13 (by norm_num) rp117 rp118 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (36701860355903711091/1024000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2338331/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9099/2048) (8987/524288) (by norm_num) hx13
  have hc13r : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2497051117/10000000000) := cos_encl2 _ (9099/2048) (isub (-35348661/125000000) (-2497051117/10000000000) (imul_py (-2662667589/10000000000) (-332784551/1250000000) pt132.1 hd13.1 (by norm_num)) (imul_nx (-165225291/10000000000) (165225291/10000000000) pt132.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4795968001/5000000000) := sin_encl2 _ (9099/2048) (iadd (-9684635489/10000000000) (-4795968001/5000000000) (imul_py (-75304639/78125000) (-9637577699/10000000000) pt132.2 hd13.1 (by norm_num)) (imul_nx (-45641697/10000000000) (45641697/10000000000) pt132.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-35348661/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2497051117/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9684635489/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4795968001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-465823997/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-395166609/10000000000) := imul_px (-465823997/10000000000) (-395166609/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1595299327/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1517955641/10000000000) := imul_px (-1595299327/10000000000) (-1517955641/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-176724567/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (361606849/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-35683591/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (434574539/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1311653/8388608) := rpow_mid 14 (by norm_num) rp119 rp120 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (472028391618141311/12800000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726211/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2805/512) (18429/1048576) (by norm_num) hx14
  have hc14r : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7060140649/10000000000) := cos_encl2 _ (2805/512) (isub (6805774517/10000000000) (7060140649/10000000000) (imul_nn (6932422161/10000000000) (1386698601/2000000000) pt133.1 hd14.1 (by norm_num)) (imul_nx (-31661911/2500000000) (31661911/2500000000) pt133.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083045663/10000000000) := sin_encl2 _ (2805/512) (iadd (-7327874537/10000000000) (-7083045663/10000000000) (imul_py (-7206016567/10000000000) (-7204903633/10000000000) pt133.2 hd14.1 (by norm_num)) (imul_px (-12185797/1000000000) (12185797/1000000000) pt133.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6805774517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7060140649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7327874537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083045663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (12764613/125000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (551966111/5000000000) := imul_nn (12764613/125000000) (551966111/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-57289771/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-21255441/200000000) := imul_px (-57289771/500000000) (-21255441/200000000) hp14 hs14 (by norm_num)
  have hS14 : (333859953/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (5709831/31250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-10593707/80000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-48405743/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1197771/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1249543/8388608) := rpow_mid 15 (by norm_num) rp156 rp157 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (38749490327558086739/1024000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (149089/1048576) (186783/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (41/256) (18847/1048576) (by norm_num) hx15
  have hc15r : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (12375859/12500000) := cos_encl2 _ (41/256) (isub (9841765723/10000000000) (12375859/12500000) (imul_nn (1233803643/1250000000) (9872023779/10000000000) pt134.1 hd15.1 (by norm_num)) (imul_px (-28663421/10000000000) (28663421/10000000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1772163357/10000000000) := sin_encl2 _ (41/256) (iadd (56681129/400000000) (1772163357/10000000000) (imul_nn (99654187/625000000) (159472459/1000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-177438767/10000000000) (177438767/10000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9841765723/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (12375859/12500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (56681129/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1772163357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (5621043/40000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1474777983/10000000000) := imul_nn (5621043/40000000) (1474777983/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (25291373/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (131988187/5000000000) := imul_nn (25291373/1250000000) (131988187/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (129561291/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3301923903/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1121882391/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (35176701/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-980258659/10000000000) (-583025809/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-15691563033/10000000000) (492010059/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (16863129/8000000) (4424333949/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (2203544779/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (11261332027/5000000000) := iadd (2203544779/5000000000) (11261332027/5000000000) (iadd (-4167955423/2500000000) (400994309/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14483535257/5000000000) (46183403419/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-20886167/10000000000) (66611767/2000000000) hM hI15 (by norm_num)
  have f3 := icmul (75874119/250000000) (395964561/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (24674366069/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (21584662413/5000000000) := isub (24674366069/10000000000) (21584662413/5000000000) (isub (28634011679/10000000000) (23102144793/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-218912357/5000000000) (-79045917/2000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (2827298877/10000000000) (3692189079/10000000000) hT hi15 (by norm_num)
  have hY := iadd (2389474163/10000000000) (1648479747/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (9818298863/5000000000) (20627448889/10000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-78367987/10000000000) (-56905589/10000000000) hM hi15 (by norm_num)
  have hYI := isub (3938700663/2000000000) (5176454219/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-391688824177/2000000000) (-1954601678847/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (567678833/100000000) (30596160889/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-144413513521/5000000000) (-68668125529/2500000000) hw hr15 (by norm_num)
  have g2 := imul_nn (143573771/1250000000) (807666361/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-143839218437/5000000000) (-136528584697/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3988683913/5000000000) (9024508889/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-12924574443/2500000000) (-395476481/100000000) hw hi15 (by norm_num)
  have hZI := isub (23762507963/5000000000) (60722806661/10000000000) g3 g4 (by norm_num)
  have hPR2 : (72524767/625000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (19810942699/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14585485497/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (6731984419/2000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (72524767/625000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14585485497/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (45/64) (23/32) (28645/2048) (1249543/8388608) (72524767/625000000) (14585485497/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp95 rp96 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (1985520098711295603/204800000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (448433/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6997/2048) (625/131072) (by norm_num) hx2
  have hc2r : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-600714951/625000000) := cos_encl2 _ (6997/2048) (isub (-385497489/400000000) (-600714951/625000000) (imul_py (-962449293/1000000000) (-9624383511/10000000000) pt137.1 hd2.1 (by norm_num)) (imul_nx (-2588859/2000000000) (2588859/2000000000) pt137.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2668691211/10000000000) := sin_encl2 _ (6997/2048) (iadd (-345063549/1250000000) (-2668691211/10000000000) (imul_py (-2714615233/10000000000) (-271458437/1000000000) pt137.2 hd2.1 (by norm_num)) (imul_nx (-45893159/10000000000) (45893159/10000000000) pt137.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-385497489/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-600714951/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-345063549/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2668691211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5919703373/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-730017063/1250000000) := imul_px (-5919703373/10000000000) (-730017063/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1695615801/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-81077977/500000000) := imul_px (-1695615801/10000000000) (-81077977/500000000) hp2 hs2 (by norm_num)
  have hS2 : (4080296627/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (519982937/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1695615801/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-81077977/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (3146974900887131381/204800000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2951261/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5749/2048) (7773/1048576) (by norm_num) hx3
  have hc3r : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271421/10000000000) := cos_encl2 _ (5749/2048) (isub (-9470198591/10000000000) (-9421271421/10000000000) (imul_py (-2361466193/2500000000) (-236140131/250000000) pt138.1 hd3.1 (by norm_num)) (imul_px (-24333819/10000000000) (24333819/10000000000) pt138.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3352648151/10000000000) := sin_encl2 _ (5749/2048) (iadd (3212515257/10000000000) (3352648151/10000000000) (imul_nn (3282536607/10000000000) (3282626801/10000000000) pt138.2 hd3.1 (by norm_num)) (imul_nx (-1400427/200000000) (1400427/200000000) pt138.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9470198591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3212515257/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3352648151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-27337787/62500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2138693173/5000000000) := imul_px (-27337787/62500000) (-2138693173/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (291705191/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (774251819/5000000000) := imul_nn (291705191/2000000000) (774251819/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-293749293/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2350457/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-118544923/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-36527951/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp99 rp100 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (3971040197425255191/204800000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566297/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1125/2048) (9703/1048576) (by norm_num) hx4
  have hc4r : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (428856461/500000000) := cos_encl2 _ (1125/2048) (isub (8480138201/10000000000) (428856461/500000000) (imul_nn (1705690227/2000000000) (4264408143/5000000000) pt139.1 hd4.1 (by norm_num)) (imul_px (-24156467/5000000000) (24156467/5000000000) pt139.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299964683/10000000000) := sin_encl2 _ (1125/2048) (iadd (2570949157/5000000000) (5299964683/10000000000) (imul_nn (1305204933/2500000000) (1044208653/2000000000) pt139.2 hd4.1 (by norm_num)) (imul_px (-39460709/5000000000) (39460709/5000000000) pt139.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8480138201/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (428856461/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2570949157/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299964683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3130921033/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (323607591/1000000000) := imul_nn (3130921033/10000000000) (323607591/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (379684321/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (399926073/2000000000) := imul_nn (379684321/2000000000) (399926073/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (141858587/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (155927653/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1661331759/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1926574463/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp101 rp102 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (9220469800329613743/409600000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479877/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (235/64) (1403/131072) (by norm_num) hx5
  have hc5r : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1071501279/1250000000) := cos_encl2 _ (235/64) (isub (-347231263/400000000) (-1071501279/1250000000) (imul_py (-8626643007/10000000000) (-5391343/6250000) pt140.1 hd5.1 (by norm_num)) (imul_nx (-6767321/1250000000) (6767321/1250000000) pt140.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4965139627/10000000000) := sin_encl2 _ (235/64) (iadd (-5150109253/10000000000) (-4965139627/10000000000) (imul_py (-1264442329/2500000000) (-1264369891/2500000000) pt140.2 hd5.1 (by norm_num)) (imul_nx (-92339937/10000000000) (92339937/10000000000) pt140.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-347231263/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1071501279/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5150109253/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4965139627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2799598543/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-673965691/2500000000) := imul_px (-2799598543/10000000000) (-673965691/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1660937813/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-195189557/1250000000) := imul_px (-1660937813/10000000000) (-195189557/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (37573197/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (52836287/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (196973/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (365058007/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp103 rp104 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (10264989999202176209/409600000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628231/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12745/2048) (3129/262144) (by norm_num) hx6
  have hc6r : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (624321451/625000000) := cos_encl2 _ (12745/2048) (isub (1994821517/2000000000) (624321451/625000000) (imul_nn (499063493/500000000) (9981980941/10000000000) pt141.1 hd6.1 (by norm_num)) (imul_nx (-286491/400000000) (286491/400000000) pt141.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60107193/1250000000) := sin_encl2 _ (12745/2048) (iadd (-719193889/10000000000) (-60107193/1250000000) (imul_py (-60004709/1000000000) (-600004343/10000000000) pt141.2 hd6.1 (by norm_num)) (imul_px (-119146799/10000000000) (119146799/10000000000) pt141.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1994821517/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (624321451/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-719193889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-60107193/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (550310273/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2833941259/10000000000) := imul_nn (550310273/2000000000) (2833941259/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-102018421/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-16581737/1250000000) := imul_px (-102018421/5000000000) (-16581737/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1394562281/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (651326311/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-12727681/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (232404111/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp105 rp106 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (11148119243932537291/409600000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1092789/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4295/2048) (6731/524288) (by norm_num) hx7
  have hc7r : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-614071921/1250000000) := cos_encl2 _ (4295/2048) (isub (-641874943/1250000000) (-614071921/1250000000) (imul_py (-200959779/400000000) (-5023580437/10000000000) pt142.1 hd7.1 (by norm_num)) (imul_px (-111005069/10000000000) (111005069/10000000000) pt142.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (87108563/100000000) := sin_encl2 _ (4295/2048) (iadd (8581143999/10000000000) (87108563/100000000) (imul_nn (2161410967/2500000000) (8646356431/10000000000) pt142.2 hd7.1 (by norm_num)) (imul_nx (-64499869/10000000000) (64499869/10000000000) pt142.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-641874943/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-614071921/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581143999/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (87108563/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1307166983/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1213094753/10000000000) := imul_px (-1307166983/10000000000) (-1213094753/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (66218709/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1108719061/5000000000) := imul_nn (66218709/312500000) (1108719061/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1481957579/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1021768401/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (119709737/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2449842233/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (11913120592278423829/409600000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1043233/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4061/1024) (3617/262144) (by norm_num) hx8
  have hc8r : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3344657797/5000000000) := cos_encl2 _ (4061/1024) (isub (-3446259823/5000000000) (-3344657797/5000000000) (imul_py (-6791240847/10000000000) (-6790594393/10000000000) pt143.1 hd8.1 (by norm_num)) (imul_nx (-101278799/10000000000) (101278799/10000000000) pt143.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3622916117/5000000000) := sin_encl2 _ (4061/1024) (iadd (-743393877/1000000000) (-3622916117/5000000000) (imul_py (-3670117429/5000000000) (-3669768073/5000000000) pt143.2 hd8.1 (by norm_num)) (imul_nx (-11712989/1250000000) (11712989/1250000000) pt143.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3446259823/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3344657797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-743393877/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3622916117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1597324663/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-750335419/5000000000) := imul_px (-1597324663/10000000000) (-750335419/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1722797229/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-162551893/1000000000) := imul_px (-1722797229/10000000000) (-162551893/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-28841771/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (135716491/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (192558563/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (824323303/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (3146974900888460509/102400000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2935557/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11497/2048) (7675/524288) (by norm_num) hx9
  have hc9r : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932681743/10000000000) := cos_encl2 _ (11497/2048) (isub (3875082277/5000000000) (7932681743/10000000000) (imul_nn (3920501513/5000000000) (7841843271/10000000000) pt144.1 hd9.1 (by norm_num)) (imul_nx (-11354809/1250000000) (11354809/1250000000) pt144.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044909341/5000000000) := sin_encl2 _ (11497/2048) (iadd (-6320075503/10000000000) (-3044909341/5000000000) (imul_py (-6205279537/10000000000) (-775576831/1250000000) pt144.2 hd9.1 (by norm_num)) (imul_px (-57397983/5000000000) (57397983/5000000000) pt144.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3875082277/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7932681743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320075503/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044909341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (798764581/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1692265999/10000000000) := imul_nn (798764581/5000000000) (1692265999/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-168531419/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1255284693/10000000000) := imul_px (-168531419/1250000000) (-1255284693/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (741081039/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2235131963/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1155692789/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-43096139/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp111 rp112 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (1319150999775752719/40960000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (860301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1649/2048) (16013/1048576) (by norm_num) hx10
  have hc10r : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3519971579/5000000000) := cos_encl2 _ (1649/2048) (isub (6818939107/10000000000) (3519971579/5000000000) (imul_nn (3464518553/5000000000) (6929845159/10000000000) pt145.1 hd10.1 (by norm_num)) (imul_px (-110097999/10000000000) (110097999/10000000000) pt145.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (182883791/250000000) := sin_encl2 _ (1649/2048) (iadd (7102857053/10000000000) (182883791/250000000) (imul_nn (3604342007/5000000000) (7209524679/10000000000) pt145.2 hd10.1 (by norm_num)) (imul_px (-105826961/10000000000) (105826961/10000000000) pt145.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6818939107/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3519971579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7102857053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (182883791/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (26061327/200000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (697291581/5000000000) := imul_nn (26061327/200000000) (697291581/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1357321699/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (57965617/400000000) := imul_nn (1357321699/10000000000) (57965617/400000000) hp10 hs10 (by norm_num)
  have hS10 : (696307107/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (29037721/80000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (20162891/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (203635807/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp113 rp114 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (6868771008928249693/204800000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2225843/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1095/512) (16717/1048576) (by norm_num) hx11
  have hc11r : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5243335887/10000000000) := cos_encl2 _ (1095/512) (isub (-1378206423/2500000000) (-5243335887/10000000000) (imul_py (-5378422543/10000000000) (-1344434759/2500000000) pt146.1 hd11.1 (by norm_num)) (imul_px (-134403149/10000000000) (134403149/10000000000) pt146.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1703240173/2000000000) := sin_encl2 _ (1095/512) (iadd (8343637703/10000000000) (1703240173/2000000000) (imul_nn (21073459/25000000) (1053806871/1250000000) pt146.2 hd11.1 (by norm_num)) (imul_nx (-85745897/10000000000) (85745897/10000000000) pt146.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1378206423/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5243335887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8343637703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1703240173/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-127660179/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-935634787/10000000000) := imul_px (-127660179/1250000000) (-935634787/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (18610761/125000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (394418321/2500000000) := imul_nn (18610761/125000000) (394418321/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (440986749/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1347040169/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (169048979/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2595852319/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (730905/4194304) := rpow_mid 12 (by norm_num) rp115 rp116 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (14236030196630083927/409600000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3536729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3437/1024) (17241/1048576) (by norm_num) hx12
  have hc12r : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2433425491/2500000000) := cos_encl2 _ (3437/1024) (isub (-4902566869/5000000000) (-2433425491/2500000000) (imul_py (-1954015637/2000000000) (-9768757517/10000000000) pt147.1 hd12.1 (by norm_num)) (imul_nx (-35055553/10000000000) (35055553/10000000000) pt147.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971104029/10000000000) := sin_encl2 _ (3437/1024) (iadd (-2292677319/10000000000) (-1971104029/10000000000) (imul_py (-2132034773/10000000000) (-85269863/400000000) pt147.2 hd12.1 (by norm_num)) (imul_nx (-80321273/5000000000) (80321273/5000000000) pt147.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4902566869/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2433425491/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2292677319/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971104029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-854327831/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-407902247/2500000000) := imul_px (-854327831/5000000000) (-407902247/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-399525003/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-66081149/2000000000) := imul_px (-399525003/10000000000) (-66081149/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (27645667/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (21249427/200000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1290964787/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1132723287/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2763623/16777216) := rpow_mid 13 (by norm_num) rp117 rp118 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (14694594868891771671/409600000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1177965/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (573/128) (4461/262144) (by norm_num) hx13
  have hc13r : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2170664883/10000000000) := cos_encl2 _ (573/128) (isub (-1250965103/5000000000) (-2170664883/10000000000) (imul_py (-23364667/100000000) (-2336128389/10000000000) pt148.1 hd13.1 (by norm_num)) (imul_nx (-82731753/5000000000) (82731753/5000000000) pt148.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9682047307/10000000000) := sin_encl2 _ (573/128) (iadd (-9762976197/10000000000) (-9682047307/10000000000) (imul_py (-9723215691/10000000000) (-9721807813/10000000000) pt148.2 hd13.1 (by norm_num)) (imul_nx (-19880253/5000000000) (19880253/5000000000) pt148.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1250965103/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2170664883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9762976197/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9682047307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-412129871/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-343514907/10000000000) := imul_px (-412129871/10000000000) (-343514907/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-804101991/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-766108027/5000000000) := imul_px (-804101991/5000000000) (-766108027/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-356838537/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (718956443/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-63447839/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18330763/250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1311653/8388608) := rpow_mid 14 (by norm_num) rp119 rp120 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (188989493017005491/5120000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5799951/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2823/512) (18447/1048576) (by norm_num) hx14
  have hc14r : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228278083/312500000) := cos_encl2 _ (2823/512) (isub (7058975909/10000000000) (228278083/312500000) (imul_nn (1795345387/2500000000) (7182493017/10000000000) pt149.1 hd14.1 (by norm_num)) (imul_nx (-122405639/10000000000) (122405639/10000000000) pt149.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3415212113/5000000000) := sin_encl2 _ (2823/512) (iadd (-1771053987/2500000000) (-3415212113/5000000000) (imul_py (-6957858441/10000000000) (-6956781733/10000000000) pt149.2 hd14.1 (by norm_num)) (imul_px (-126357507/10000000000) (126357507/10000000000) pt149.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058975909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (228278083/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1771053987/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3415212113/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (264790129/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1142202883/10000000000) := imul_nn (264790129/2500000000) (1142202883/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-221539333/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1024867593/10000000000) := imul_px (-221539333/2000000000) (-1024867593/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (702321979/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (930579663/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-71246793/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-291637073/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1197771/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1249543/8388608) := rpow_mid 15 (by norm_num) rp156 rp157 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (15514419602109181559/409600000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (224099/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (401/2048) (18787/1048576) (by norm_num) hx15
  have hc15r : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843779177/10000000000) := cos_encl2 _ (401/2048) (isub (9772490263/10000000000) (9843779177/10000000000) (imul_nn (1961469507/2000000000) (1961784381/2000000000) pt150.1 hd15.1 (by norm_num)) (imul_px (-4357159/1250000000) (4357159/1250000000) pt150.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2121264083/10000000000) := sin_encl2 _ (401/2048) (iadd (4423663/25000000) (2121264083/10000000000) (imul_nn (1945208509/10000000000) (972760387/5000000000) pt150.2 hd15.1 (by norm_num)) (imul_px (-175743309/10000000000) (175743309/10000000000) pt150.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9772490263/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843779177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4423663/25000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2121264083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1395369223/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1466301127/10000000000) := imul_nn (1395369223/10000000000) (1466301127/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (252653849/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (315977417/10000000000) := imul_nn (252653849/10000000000) (315977417/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1048845601/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3327460453/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1172282011/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (3042543/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-493919911/5000000000) (-11799513/200000000) hM hS15 (by norm_num)
  have e2 := imul_px (-8205974077/5000000000) (21297801/625000000) hT hI15 (by norm_num)
  have e3 := icmul (4186107669/2000000000) (4398903381/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (3530750369/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (21745306071/10000000000) := iadd (3530750369/10000000000) (21745306071/10000000000) (iadd (-2174973497/1250000000) (-124605417/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (29340021719/10000000000) (23292223171/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-180651/250000000) (348021223/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (757961547/2000000000) (947932251/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (24252339241/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (42801864647/10000000000) := isub (24252339241/10000000000) (42801864647/10000000000) (isub (1812000031/625000000) (23295836191/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-108827037/2500000000) (-392447593/10000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (3533823/10000000) (2211841919/5000000000) hT hi15 (by norm_num)
  have hY := iadd (774628713/2500000000) (806247249/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (19516773141/10000000000) (10264107889/5000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-23451449/2500000000) (-14211779/2000000000) hM hi15 (by norm_num)
  have hYI := isub (4896958009/2500000000) (10311010787/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962133789063/10000000000) (-1958287870883/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1136428833/200000000) (49/8) hT h2s (by norm_num)
  have g1 := imul_py (-287707898623/10000000000) (-3415668281/125000000) hw hr15 (by norm_num)
  have g2 := imul_nn (1435615593/10000000000) (24192021/125000000) hwi hi15 (by norm_num)
  have hZ := iadd (-28627228303/1000000000) (-169573813/6250000) g1 g2 (by norm_num)
  have g3 := imul_nn (123885767/156250000) (8981094403/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-7749874581/1250000000) (-24738448401/5000000000) hw hi15 (by norm_num)
  have hZI := isub (5740558589/1000000000) (70980091051/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-75269327/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (18688725863/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (114081987/80000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (33402282469/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_zero
  have hdI : (114081987/80000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (45/64) (23/32) (14) (1249543/8388608) (0) (114081987/80000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (47/64)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-17/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp159 rp160 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (2474882008185959487/256000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1784041/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3475/1024) (4841/524288) (by norm_num) hx2
  have hc2r : (-2426817723/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-77286553/80000000) := cos_encl2 _ (3475/1024) (isub (-2426817723/2500000000) (-77286553/80000000) (imul_py (-4842125711/5000000000) (-1936767719/2000000000) pt158.1 hd2.1 (by norm_num)) (imul_nx (-2301947/1000000000) (2301947/1000000000) pt158.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-5164929/20000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201759821/5000000000) := sin_encl2 _ (3475/1024) (iadd (-5164929/20000000) (-1201759821/5000000000) (imul_py (-2493045209/10000000000) (-2492938933/10000000000) pt158.2 hd2.1 (by norm_num)) (imul_nx (-89419291/10000000000) (89419291/10000000000) pt158.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2426817723/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-77286553/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-5164929/20000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1201759821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2949184489/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-362931743/625000000) := imul_px (-2949184489/5000000000) (-362931743/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-1569166933/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1444703289/10000000000) := imul_px (-1569166933/10000000000) (-1444703289/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2050815511/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (262068257/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1569166933/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1444703289/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp162 rp163 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (3922595176686159049/256000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2889643/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2837/1024) (15445/1048576) (by norm_num) hx3
  have hc3r : (-937275811/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9264920971/10000000000) := cos_encl2 _ (2837/1024) (isub (-937275811/1000000000) (-9264920971/10000000000) (imul_py (-4659672509/5000000000) (-9318334063/10000000000) pt161.1 hd3.1 (by norm_num)) (imul_px (-13353273/2500000000) (13353273/2500000000) pt161.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488603793/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3763535751/10000000000) := sin_encl2 _ (2837/1024) (iadd (3488603793/10000000000) (3763535751/10000000000) (imul_nn (906468271/2500000000) (181313323/500000000) pt161.2 hd3.1 (by norm_num)) (imul_nx (-137269291/10000000000) (137269291/10000000000) pt161.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-937275811/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9264920971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488603793/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3763535751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-531920429/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1033702701/2500000000) := imul_px (-531920429/1250000000) (-1033702701/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (778458699/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1708697933/10000000000) := imul_nn (778458699/5000000000) (1708697933/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-15373241/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (14570327/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2449907/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (65998661/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp165 rp166 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (4949764016375239539/256000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (547729/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (129/256) (19345/1048576) (by norm_num) hx4
  have hc4r : (4333230361/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4423055657/5000000000) := cos_encl2 _ (129/256) (isub (4333230361/5000000000) (4423055657/5000000000) (imul_nn (8755540883/10000000000) (8757031153/10000000000) pt164.1 hd4.1 (by norm_num)) (imul_px (-89080161/10000000000) (89080161/10000000000) pt164.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4666120601/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4990056267/10000000000) := sin_encl2 _ (129/256) (iadd (4666120601/10000000000) (4990056267/10000000000) (imul_nn (4827677577/10000000000) (4828499291/10000000000) pt164.2 hd4.1 (by norm_num)) (imul_px (-10097311/625000000) (10097311/625000000) pt164.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4333230361/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4423055657/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4666120601/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4990056267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3131149311/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1633021637/5000000000) := imul_nn (3131149311/10000000000) (1633021637/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1685846249/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1842362043/10000000000) := imul_nn (1685846249/10000000000) (1842362043/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2977416901/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1662162291/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (836798357/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2106356687/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp168 rp169 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (11492996132685245547/512000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3817427/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1853/512) (22483/1048576) (by norm_num) hx5
  have hc5r : (-897979107/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34299447/39062500) := cos_encl2 _ (1853/512) (isub (-897979107/1000000000) (-34299447/39062500) (imul_py (-8881245509/10000000000) (-8879203993/10000000000) pt167.1 hd5.1 (by norm_num)) (imul_nx (-98545561/10000000000) (98545561/10000000000) pt167.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-957291079/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404545177/10000000000) := sin_encl2 _ (1853/512) (iadd (-957291079/2000000000) (-4404545177/10000000000) (imul_py (-4596028527/10000000000) (-918994409/2000000000) pt167.2 hd5.1 (by norm_num)) (imul_nx (-47606717/2500000000) (47606717/2500000000) pt167.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-897979107/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-34299447/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-957291079/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404545177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-706027719/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1346451651/5000000000) := imul_px (-706027719/2500000000) (-1346451651/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1505322411/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-337702871/2500000000) := imul_px (-1505322411/10000000000) (-337702871/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (6132241/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3946383/62500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (168274303/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (755545203/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp171 rp172 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (12794954369750871061/512000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3219279/524288) (3244209/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (789/128) (12465/524288) (by norm_num) hx6
  have hc6r : (9898071763/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (124467341/125000000) := cos_encl2 _ (789/128) (isub (9898071763/10000000000) (124467341/125000000) (imul_nn (9926326397/10000000000) (4964566323/5000000000) pt170.1 hd6.1 (by norm_num)) (imul_nx (-14127317/5000000000) (14127317/5000000000) pt170.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1424478897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-952010759/10000000000) := sin_encl2 _ (789/128) (iadd (-1424478897/10000000000) (-952010759/10000000000) (imul_py (-37137899/312500000) (-148509611/1250000000) pt170.2 hd6.1 (by norm_num)) (imul_px (-236066129/10000000000) (236066129/10000000000) pt170.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9898071763/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (124467341/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1424478897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-952010759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (531037899/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (171683857/625000000) := imul_nn (531037899/2000000000) (171683857/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-78594121/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-255379939/10000000000) := imul_px (-78594121/2000000000) (-255379939/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (17553097/62500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (211147687/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-112348151/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (31260329/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp174 rp175 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (13895744374397320439/512000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (526223/262144) (539761/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1041/512) (6769/262144) (by norm_num) hx7
  have hc7r : (-938426731/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4228447859/10000000000) := cos_encl2 _ (1041/512) (isub (-938426731/2000000000) (-4228447859/10000000000) (imul_py (-4461034367/10000000000) (-4459547147/10000000000) pt173.1 hd7.1 (by norm_num)) (imul_px (-28887411/1250000000) (28887411/1250000000) pt173.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4415819491/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4532502763/5000000000) := sin_encl2 _ (1041/512) (iadd (4415819491/5000000000) (4532502763/5000000000) (imul_nn (894683041/1000000000) (4474907049/5000000000) pt173.2 hd7.1 (by norm_num)) (imul_nx (-28797857/2500000000) (28797857/2500000000) pt173.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-938426731/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4228447859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4415819491/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4532502763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1158661021/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-126611109/1250000000) := imul_px (-1158661021/10000000000) (-126611109/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2115544319/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (55962113/250000000) := imul_nn (2115544319/10000000000) (55962113/250000000) hp7 hs7 (by norm_num)
  have hS7 : (1649834499/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (59136853/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1890848017/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (342331223/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp177 rp178 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (14849292049129032041/512000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057285/1048576) (4115259/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7981/2048) (28987/1048576) (by norm_num) hx8
  have hc8r : (-186740739/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771952573/2500000000) := cos_encl2 _ (7981/2048) (isub (-186740739/250000000) (-1771952573/2500000000) (imul_py (-7280110791/10000000000) (-7277329061/10000000000) pt176.1 hd8.1 (by norm_num)) (imul_nx (-189518769/10000000000) (189518769/10000000000) pt176.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1764226543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6651781569/10000000000) := sin_encl2 _ (7981/2048) (iadd (-1764226543/2500000000) (-6651781569/10000000000) (imul_py (-6855653643/10000000000) (-3426517049/5000000000) pt176.2 hd8.1 (by norm_num)) (imul_nx (-201252529/10000000000) (201252529/10000000000) pt176.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-186740739/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771952573/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1764226543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6651781569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-418931877/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1539235681/10000000000) := imul_px (-418931877/2500000000) (-1539235681/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1583137651/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-361136201/2500000000) := imul_px (-1583137651/10000000000) (-361136201/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-25893009/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (826238439/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (153855183/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (64705249/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp180 rp181 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (3922595176687815761/128000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5841069/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11349/2048) (30381/1048576) (by norm_num) hx9
  have hc9r : (3587259003/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7569062493/10000000000) := cos_encl2 _ (11349/2048) (isub (3587259003/5000000000) (7569062493/10000000000) (imul_nn (1842560707/2500000000) (7373337671/10000000000) pt179.1 hd9.1 (by norm_num)) (imul_nx (-97862411/5000000000) (97862411/5000000000) pt179.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3484459091/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3269409393/5000000000) := sin_encl2 _ (11349/2048) (iadd (-3484459091/5000000000) (-3269409393/5000000000) (imul_py (-6755286197/10000000000) (-6752450771/10000000000) pt179.2 hd9.1 (by norm_num)) (imul_px (-42726397/2000000000) (42726397/2000000000) pt179.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3587259003/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7569062493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3484459091/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3269409393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (357240383/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1560201137/10000000000) := imul_nn (357240383/2500000000) (1560201137/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1436494161/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-651174093/5000000000) := imul_px (-1436494161/10000000000) (-651174093/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1403068523/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (298304947/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-225756759/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4121603/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp183 rp184 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (1644276014906379851/51200000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (732377/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1493/2048) (32039/1048576) (by norm_num) hx10
  have hc10r : (290054713/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (957739571/1250000000) := cos_encl2 _ (1493/2048) (isub (290054713/400000000) (957739571/1250000000) (imul_nn (372745071/500000000) (7458382973/10000000000) pt182.1 hd10.1 (by norm_num)) (imul_px (-40706719/2000000000) (40706719/2000000000) pt182.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3215135879/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1377831919/2000000000) := sin_encl2 _ (1493/2048) (iadd (3215135879/5000000000) (1377831919/2000000000) (imul_nn (1331632189/2000000000) (832658801/1250000000) pt182.2 hd10.1 (by norm_num)) (imul_px (-227889187/10000000000) (227889187/10000000000) pt182.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (290054713/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (957739571/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3215135879/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1377831919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (267346541/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1464157559/10000000000) := imul_nn (267346541/2000000000) (1464157559/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (592685047/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1316487201/10000000000) := imul_nn (592685047/5000000000) (1316487201/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (684950307/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (770119427/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (56586299/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (261648799/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp186 rp187 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (8561685071523238097/256000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (531563/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (2109/1024) (8341/262144) (by norm_num) hx11
  have hc11r : (-497636531/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412133477/10000000000) := cos_encl2 _ (2109/1024) (isub (-497636531/1000000000) (-4412133477/10000000000) (imul_py (-4695437821/10000000000) (-2346530483/5000000000) pt185.1 hd11.1 (by norm_num)) (imul_px (-280927489/10000000000) (280927489/10000000000) pt185.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8675221291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8978493167/10000000000) := sin_encl2 _ (2109/1024) (iadd (8675221291/10000000000) (8978493167/10000000000) (imul_nn (8824622563/10000000000) (1765818379/2000000000) pt185.2 hd11.1 (by norm_num)) (imul_nx (-18675159/1250000000) (18675159/1250000000) pt185.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-497636531/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4412133477/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8675221291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8978493167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-221999333/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-758360161/10000000000) := imul_px (-221999333/2500000000) (-758360161/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (298220453/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1602148853/10000000000) := imul_nn (298220453/2000000000) (1602148853/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (231475487/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1546118487/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (386922141/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (181899553/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1352589/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2812281/16777216) := rpow_mid 12 (by norm_num) rp189 rp190 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (17744718386129416883/512000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399037/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3353/1024) (34435/1048576) (by norm_num) hx12
  have hc12r : (-2488853021/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616442943/625000000) := cos_encl2 _ (3353/1024) (isub (-2488853021/2500000000) (-616442943/625000000) (imul_py (-9911921967/10000000000) (-1981315441/2000000000) pt188.1 hd12.1 (by norm_num)) (imul_nx (-43490117/10000000000) (43490117/10000000000) pt188.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-329963507/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998092853/10000000000) := sin_encl2 _ (3353/1024) (iadd (-329963507/2000000000) (-998092853/10000000000) (imul_py (-662156123/5000000000) (-661799071/5000000000) pt188.2 hd12.1 (by norm_num)) (imul_nx (-325505289/10000000000) (325505289/10000000000) pt188.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2488853021/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-616442943/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-329963507/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-998092853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1668776051/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-795167869/5000000000) := imul_px (-1668776051/10000000000) (-795167869/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-276550681/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-160933663/10000000000) := imul_px (-276550681/10000000000) (-160933663/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (36605569/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (375475309/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1271137883/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (549891837/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2550747/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2655055/16777216) := rpow_mid 13 (by norm_num) rp192 rp193 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (18316303361626137459/512000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4641081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8995/2048) (35641/1048576) (by norm_num) hx13
  have hc13r : (-433889651/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2824073989/10000000000) := cos_encl2 _ (8995/2048) (isub (-433889651/1250000000) (-2824073989/10000000000) (imul_py (-3148504977/10000000000) (-157334311/500000000) pt191.1 hd13.1 (by norm_num)) (imul_nx (-322612231/10000000000) (322612231/10000000000) pt191.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9598430163/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4689456301/5000000000) := sin_encl2 _ (8995/2048) (iadd (-9598430163/10000000000) (-4689456301/5000000000) (imul_py (-9491412773/10000000000) (-1185741249/1250000000) pt191.2 hd13.1 (by norm_num)) (imul_nx (-10701739/1000000000) (10701739/1000000000) pt191.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433889651/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2824073989/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9598430163/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4689456301/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-54931683/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-214680977/5000000000) := imul_px (-54931683/1000000000) (-214680977/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-60759449/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-285187163/2000000000) := imul_px (-60759449/400000000) (-285187163/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-73257797/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (536269641/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-123924171/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (132352337/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2415637/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1258667/8388608) := rpow_mid 14 (by norm_num) rp195 rp196 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (235568854884698239/6400000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653125/1048576) (5726587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11113/2048) (36731/1048576) (by norm_num) hx14
  have hc14r : (784867289/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6812478819/10000000000) := cos_encl2 _ (11113/2048) (isub (784867289/1250000000) (6812478819/10000000000) (imul_nn (1308739991/2000000000) (818464647/1250000000) pt194.1 hd14.1 (by norm_num)) (imul_nx (-264761643/10000000000) (264761643/10000000000) pt194.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3893814831/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-183106677/250000000) := sin_encl2 _ (11113/2048) (iadd (-3893814831/5000000000) (-183106677/250000000) (imul_py (-7558266983/10000000000) (-7553629759/10000000000) pt194.2 hd14.1 (by norm_num)) (imul_px (-229362679/10000000000) (229362679/10000000000) pt194.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (784867289/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6812478819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3893814831/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-183106677/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (452030769/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (204435403/2000000000) := imul_nn (452030769/5000000000) (204435403/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1168493327/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-131821413/1250000000) := imul_px (-1168493327/10000000000) (-131821413/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (537772553/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2094716297/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1416341669/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (134476033/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1148147/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2395547/16777216) := rpow_mid 15 (by norm_num) rp198 rp199 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (19338186486064176211/512000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74129/1048576) (149103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (109/1024) (37487/1048576) (by norm_num) hx15
  have hc15r : (618691461/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9981383241/10000000000) := cos_encl2 _ (109/1024) (isub (618691461/625000000) (9981383241/10000000000) (imul_nn (9937046167/10000000000) (198868009/200000000) pt197.1 hd15.1 (by norm_num)) (imul_px (-37982791/10000000000) (37982791/10000000000) pt197.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (706284727/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (28358491/200000000) := sin_encl2 _ (109/1024) (iadd (706284727/10000000000) (28358491/200000000) (imul_nn (1061765163/10000000000) (531222057/5000000000) pt197.2 hd15.1 (by norm_num)) (imul_px (-88870109/2500000000) (88870109/2500000000) pt197.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (618691461/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9981383241/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (706284727/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (28358491/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1354882707/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1425199073/10000000000) := imul_nn (1354882707/10000000000) (1425199073/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (1208363/125000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (20245939/1000000000) := imul_nn (1208363/125000000) (20245939/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (94632763/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (351991537/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1319672629/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1841451/39062500) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-494988099/5000000000) (-502736553/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-18440620751/10000000000) (658733059/1000000000) hT hI15 (by norm_num)
  have e3 := icmul (4064648121/2000000000) (4275597219/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (111580457/1250000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (6865645033/2500000000) := iadd (111580457/1250000000) (6865645033/2500000000) (iadd (-19430596949/10000000000) (6084594037/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (26397365647/10000000000) (3074125307/625000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-16573059/1250000000) (371157927/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (3625089/25000000) (60737817/200000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (2298931687/1000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (5983569223/1250000000) := isub (2298931687/1000000000) (5983569223/1250000000) (isub (650655193/250000000) (6164823673/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (47/64) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-10020931/250000000) (-359890719/10000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (674134389/5000000000) (353636647/1250000000) hT hi15 (by norm_num)
  have hY := iadd (473715769/5000000000) (2469202457/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3779381801/2000000000) (19915208531/10000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-7117713/1250000000) (-25677713/10000000000) hM hi15 (by norm_num)
  have hYI := isub (9461293359/5000000000) (3994430047/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-258178711/1250000000) (-1909179687/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-977344784737/5000000000) (-194717136383/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (61019287109/10000000000) (65501403809/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-139291088121/5000000000) (-263818880841/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (58986759/1000000000) (663068713/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-69498077163/2500000000) (-52498548683/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (8267397689/10000000000) (9335253999/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-9893631447/2500000000) (-3764623729/2000000000) hw hi15 (by norm_num)
  have hZI := isub (13545258167/5000000000) (48909779787/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-235794911/1250000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (5106114269/2000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (657687231/500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (2417436339/625000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_zero
  have hdI : (657687231/500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (23/32) (47/64) (14309/1024) (2395547/16777216) (0) (657687231/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_H_c104
end EM

#print axioms EM.RB2_H_c104.tile0
#print axioms EM.RB2_H_c104.tile1
#print axioms EM.RB2_H_c104.tile2
#print axioms EM.RB2_H_c104.tile3
#print axioms EM.RB2_H_c104.tile4
#print axioms EM.RB2_H_c104.tile5
#print axioms EM.RB2_H_c104.tile6
#print axioms EM.RB2_H_c104.tile7
#print axioms EM.RB2_H_c104.tile8
#print axioms EM.RB2_H_c104.tile9
