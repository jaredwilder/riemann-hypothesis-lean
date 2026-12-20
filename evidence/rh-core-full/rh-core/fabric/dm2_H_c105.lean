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
namespace RB2_H_c105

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

theorem pt0 : ((-4842125711/5000000000) ≤ Real.cos (3475/1024) ∧ Real.cos (3475/1024) ≤ (-9684251421/10000000000)) ∧ ((-2493045209/10000000000) ≤ Real.sin (3475/1024) ∧ Real.sin (3475/1024) ≤ (-311630651/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 48 64 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (1260553/2097152) :=
  rpow_hi 2 (by norm_num) (47/64) 47 64 (1260553/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4659672509/5000000000) ≤ Real.cos (2837/1024) ∧ Real.cos (2837/1024) ≤ (-9319345017/10000000000)) ∧ ((3626266459/10000000000) ≤ Real.sin (2837/1024) ∧ Real.sin (2837/1024) ≤ (181313323/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 48 64 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (7487453/16777216) :=
  rpow_hi 3 (by norm_num) (47/64) 47 64 (7487453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((547314447/625000000) ≤ Real.cos (129/256) ∧ Real.cos (129/256) ≤ (8757031153/10000000000)) ∧ ((482849929/1000000000) ≤ Real.sin (129/256) ∧ Real.sin (129/256) ≤ (4828499291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 48 64 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3030765/8388608) :=
  rpow_hi 4 (by norm_num) (47/64) 47 64 (3030765/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8881245509/10000000000) ≤ Real.cos (1853/512) ∧ Real.cos (1853/512) ≤ (-2220311377/2500000000)) ∧ ((-4596028527/10000000000) ≤ Real.sin (1853/512) ∧ Real.sin (1853/512) ≤ (-2298014263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 48 64 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (5145339/16777216) :=
  rpow_hi 5 (by norm_num) (47/64) 47 64 (5145339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1985826529/2000000000) ≤ Real.cos (789/128) ∧ Real.cos (789/128) ≤ (4964566323/5000000000)) ∧ ((-37137899/312500000) ≤ Real.sin (789/128) ∧ Real.sin (789/128) ≤ (-1188412767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 48 64 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (4500547/16777216) :=
  rpow_hi 6 (by norm_num) (47/64) 47 64 (4500547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4461034367/10000000000) ≤ Real.cos (1041/512) ∧ Real.cos (1041/512) ≤ (-2230517183/5000000000)) ∧ ((8949814097/10000000000) ≤ Real.sin (1041/512) ∧ Real.sin (1041/512) ≤ (4474907049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 48 64 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (4018845/16777216) :=
  rpow_hi 7 (by norm_num) (47/64) 47 64 (4018845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7280110791/10000000000) ≤ Real.cos (7981/2048) ∧ Real.cos (7981/2048) ≤ (-728011079/1000000000)) ∧ ((-6855653643/10000000000) ≤ Real.sin (7981/2048) ∧ Real.sin (7981/2048) ≤ (-3427826821/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 48 64 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (56929/262144) :=
  rpow_hi 8 (by norm_num) (47/64) 47 64 (56929/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((737333767/1000000000) ≤ Real.cos (11349/2048) ∧ Real.cos (11349/2048) ≤ (7373337671/10000000000)) ∧ ((-6755286197/10000000000) ≤ Real.sin (11349/2048) ∧ Real.sin (11349/2048) ≤ (-1688821549/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 48 64 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3341553/16777216) :=
  rpow_hi 9 (by norm_num) (47/64) 47 64 (3341553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1864595743/2500000000) ≤ Real.cos (1493/2048) ∧ Real.cos (1493/2048) ≤ (7458382973/10000000000)) ∧ ((6661270407/10000000000) ≤ Real.sin (1493/2048) ∧ Real.sin (1493/2048) ≤ (832658801/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 48 64 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3092753/16777216) :=
  rpow_hi 10 (by norm_num) (47/64) 47 64 (3092753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4695437821/10000000000) ≤ Real.cos (2109/1024) ∧ Real.cos (2109/1024) ≤ (-234771891/500000000)) ∧ ((4414545947/5000000000) ≤ Real.sin (2109/1024) ∧ Real.sin (2109/1024) ≤ (1765818379/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 48 64 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (2883683/16777216) :=
  rpow_hi 11 (by norm_num) (47/64) 47 64 (2883683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9911921967/10000000000) ≤ Real.cos (3353/1024) ∧ Real.cos (3353/1024) ≤ (-4955960983/5000000000)) ∧ ((-662156123/5000000000) ≤ Real.sin (3353/1024) ∧ Real.sin (3353/1024) ≤ (-264862449/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 12 (by norm_num) (3/4) 48 64 (2602157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (2705183/16777216) :=
  rpow_hi 12 (by norm_num) (47/64) 47 64 (2705183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3148504977/10000000000) ≤ Real.cos (8995/2048) ∧ Real.cos (8995/2048) ≤ (-196781561/625000000)) ∧ ((-9491412773/10000000000) ≤ Real.sin (8995/2048) ∧ Real.sin (8995/2048) ≤ (-2372853193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 13 (by norm_num) (3/4) 48 64 (2450541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (79711/524288) :=
  rpow_hi 13 (by norm_num) (47/64) 47 64 (79711/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9637633101/10000000000) ≤ Real.cos (6987/2048) ∧ Real.cos (6987/2048) ≤ (-96376331/100000000)) ∧ ((-166724279/625000000) ≤ Real.sin (6987/2048) ∧ Real.sin (6987/2048) ≤ (-2667588463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (47/64) 47 64 (10084419/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 46 64 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-4710784477/5000000000) ≤ Real.cos (2867/1024) ∧ Real.cos (2867/1024) ≤ (-9421568953/10000000000)) ∧ ((670344343/2000000000) ≤ Real.sin (2867/1024) ∧ Real.sin (2867/1024) ≤ (837930429/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (47/64) 47 64 (935931/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 46 64 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((8574374357/10000000000) ≤ Real.cos (1107/2048) ∧ Real.cos (1107/2048) ≤ (4287187179/5000000000)) ∧ ((2572941137/5000000000) ≤ Real.sin (1107/2048) ∧ Real.sin (1107/2048) ≤ (205835291/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (47/64) 47 64 (6061525/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 46 64 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-8680475739/10000000000) ≤ Real.cos (3749/1024) ∧ Real.cos (3749/1024) ≤ (-4340237869/5000000000)) ∧ ((-992962053/2000000000) ≤ Real.sin (3749/1024) ∧ Real.sin (3749/1024) ≤ (-620601283/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (47/64) 47 64 (2572667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 46 64 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((4987131949/5000000000) ≤ Real.cos (12721/2048) ∧ Real.cos (12721/2048) ≤ (9974263899/10000000000)) ∧ ((-716979551/10000000000) ≤ Real.sin (12721/2048) ∧ Real.sin (12721/2048) ≤ (-14339591/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (47/64) 47 64 (2250271/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 46 64 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4913824371/10000000000) ≤ Real.cos (4269/2048) ∧ Real.cos (4269/2048) ≤ (-491382437/1000000000)) ∧ ((1741887827/2000000000) ≤ Real.sin (4269/2048) ∧ Real.sin (4269/2048) ≤ (272169973/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (47/64) 47 64 (502355/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 46 64 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-3445478897/5000000000) ≤ Real.cos (4047/1024) ∧ Real.cos (4047/1024) ≤ (-6890957793/10000000000)) ∧ ((-7246702747/10000000000) ≤ Real.sin (4047/1024) ∧ Real.sin (4047/1024) ≤ (-3623351373/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (47/64) 47 64 (3643451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 46 64 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1938298077/2500000000) ≤ Real.cos (2867/512) ∧ Real.cos (2867/512) ≤ (7753192309/10000000000)) ∧ ((-1578923863/2500000000) ≤ Real.sin (2867/512) ∧ Real.sin (2867/512) ≤ (-6315695451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (47/64) 47 64 (835387/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 46 64 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((7038175669/10000000000) ≤ Real.cos (809/1024) ∧ Real.cos (809/1024) ≤ (703817567/1000000000)) ∧ ((3551903829/5000000000) ≤ Real.sin (809/1024) ∧ Real.sin (809/1024) ≤ (7103807659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (47/64) 47 64 (773187/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1603025/8388608) :=
  rpow_hi 10 (by norm_num) (23/32) 46 64 (1603025/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-655755689/1250000000) ≤ Real.cos (1087/512) ∧ Real.cos (1087/512) ≤ (-5246045511/10000000000)) ∧ ((1064182539/1250000000) ≤ Real.sin (1087/512) ∧ Real.sin (1087/512) ≤ (8513460313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (47/64) 47 64 (1441839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((11:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (187111/1048576) :=
  rpow_hi 11 (by norm_num) (23/32) 46 64 (187111/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-2451031331/2500000000) ≤ Real.cos (855/256) ∧ Real.cos (855/256) ≤ (-9804125323/10000000000)) ∧ ((-1969549859/10000000000) ≤ Real.sin (855/256) ∧ Real.sin (855/256) ≤ (-984774929/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (1352589/8388608) ≤ (((12:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (47/64) 47 64 (1352589/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((12:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2812281/16777216) :=
  rpow_hi 12 (by norm_num) (23/32) 46 64 (2812281/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-2502285659/10000000000) ≤ Real.cos (9133/2048) ∧ Real.cos (9133/2048) ≤ (-1251142829/5000000000)) ∧ ((-2420466981/2500000000) ≤ Real.sin (9133/2048) ∧ Real.sin (9133/2048) ≤ (-9681867923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2550747/16777216) ≤ (((13:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (47/64) 47 64 (2550747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((13:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2655055/16777216) :=
  rpow_hi 13 (by norm_num) (23/32) 46 64 (2655055/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((882385447/1250000000) ≤ Real.cos (1407/256) ∧ Real.cos (1407/256) ≤ (7059083577/10000000000)) ∧ ((-708303177/1000000000) ≤ Real.sin (1407/256) ∧ Real.sin (1407/256) ≤ (-7083031769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2415637/16777216) ≤ (((14:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (47/64) 47 64 (2415637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((14:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1258667/8388608) :=
  rpow_hi 14 (by norm_num) (23/32) 46 64 (1258667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((2460616953/2500000000) ≤ Real.cos (91/512) ∧ Real.cos (91/512) ≤ (9842467813/10000000000)) ∧ ((1768000949/10000000000) ≤ Real.sin (91/512) ∧ Real.sin (91/512) ≤ (35360019/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1148147/8388608) ≤ (((15:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (47/64) 47 64 (1148147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((15:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2395547/16777216) :=
  rpow_hi 15 (by norm_num) (23/32) 46 64 (2395547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((4708287421/10000000000) ≤ Real.cos (2213/2048) ∧ Real.cos (2213/2048) ≤ (2354143711/5000000000)) ∧ ((8822246287/10000000000) ≤ Real.sin (2213/2048) ∧ Real.sin (2213/2048) ≤ (551390393/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1094999/8388608) ≤ (((16:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (47/64) 47 64 (1094999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((16:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2286963/16777216) :=
  rpow_hi 16 (by norm_num) (23/32) 46 64 (2286963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-9999855279/10000000000) ≤ Real.cos (6445/2048) ∧ Real.cos (6445/2048) ≤ (-4999927639/5000000000)) ∧ ((-6724971/1250000000) ≤ Real.sin (6445/2048) ∧ Real.sin (6445/2048) ≤ (-53799767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 13 16 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 12 16 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-904571257/1250000000) ≤ Real.cos (2437/1024) ∧ Real.cos (2437/1024) ≤ (-1447314011/2000000000)) ∧ ((3450798959/5000000000) ≤ Real.sin (2437/1024) ∧ Real.sin (2437/1024) ≤ (6901597919/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 13 16 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 12 16 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((9999472463/10000000000) ≤ Real.cos (12889/2048) ∧ Real.cos (12889/2048) ≤ (624967029/625000000)) ∧ ((51357717/5000000000) ≤ Real.sin (12889/2048) ∧ Real.sin (12889/2048) ≤ (20543087/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 13 16 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 12 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-622140501/625000000) ≤ Real.cos (3119/1024) ∧ Real.cos (3119/1024) ≤ (-1990849603/2000000000)) ∧ ((191096463/2000000000) ≤ Real.sin (3119/1024) ∧ Real.sin (3119/1024) ≤ (238870579/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 13 16 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 12 16 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((7270244033/10000000000) ≤ Real.cos (5659/1024) ∧ Real.cos (5659/1024) ≤ (3635122017/5000000000)) ∧ ((-3433058101/5000000000) ≤ Real.sin (5659/1024) ∧ Real.sin (5659/1024) ≤ (-6866116201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 13 16 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 12 16 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((2284295679/10000000000) ≤ Real.cos (2745/2048) ∧ Real.cos (2745/2048) ≤ (892303/3906250)) ∧ ((9735604411/10000000000) ≤ Real.sin (2745/2048) ∧ Real.sin (2745/2048) ≤ (2433901103/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 13 16 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 12 16 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-999877793/1000000000) ≤ Real.cos (3233/1024) ∧ Real.cos (3233/1024) ≤ (-9998777929/10000000000)) ∧ ((-156332721/10000000000) ≤ Real.sin (3233/1024) ∧ Real.sin (3233/1024) ≤ (-1954159/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 13 16 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 12 16 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((117177961/2500000000) ≤ Real.cos (9747/2048) ∧ Real.cos (9747/2048) ≤ (93742369/2000000000)) ∧ ((-9989009421/10000000000) ≤ Real.sin (9747/2048) ∧ Real.sin (9747/2048) ≤ (-499450471/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (13/16) 13 16 (2814475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 12 16 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-9991384669/10000000000) ≤ Real.cos (6519/2048) ∧ Real.cos (6519/2048) ≤ (-2497846167/2500000000)) ∧ ((-41500893/1000000000) ≤ Real.sin (6519/2048) ∧ Real.sin (6519/2048) ≤ (-415008929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-3810996147/5000000000) ≤ Real.cos (39/16) ∧ Real.cos (39/16) ≤ (-7621992293/10000000000)) ∧ ((6473425173/10000000000) ≤ Real.sin (39/16) ∧ Real.sin (39/16) ≤ (3236712587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((4982581129/5000000000) ≤ Real.cos (171/2048) ∧ Real.cos (171/2048) ≤ (9965162259/10000000000)) ∧ ((833991107/10000000000) ≤ Real.sin (171/2048) ∧ Real.sin (171/2048) ≤ (208497777/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-999942399/1000000000) ≤ Real.cos (1603/512) ∧ Real.cos (1603/512) ≤ (-9999423989/10000000000)) ∧ ((4293229/400000000) ≤ Real.sin (1603/512) ∧ Real.sin (1603/512) ≤ (53665363/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((1577416271/2000000000) ≤ Real.cos (1439/256) ∧ Real.cos (1439/256) ≤ (1971770339/2500000000)) ∧ ((-6147678237/10000000000) ≤ Real.sin (1439/256) ∧ Real.sin (1439/256) ≤ (-1536919559/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((318941513/2500000000) ≤ Real.cos (2955/2048) ∧ Real.cos (2955/2048) ≤ (1275766053/10000000000)) ∧ ((9918287199/10000000000) ≤ Real.sin (2955/2048) ∧ Real.sin (2955/2048) ≤ (12397859/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-1984393113/2000000000) ≤ Real.cos (3345/1024) ∧ Real.cos (3345/1024) ≤ (-2480491391/2500000000)) ∧ ((-77927233/625000000) ≤ Real.sin (3345/1024) ∧ Real.sin (3345/1024) ≤ (-1246835727/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((1623771509/10000000000) ≤ Real.cos (9985/2048) ∧ Real.cos (9985/2048) ≤ (162377151/1000000000)) ∧ ((-9867287677/10000000000) ≤ Real.sin (9985/2048) ∧ Real.sin (9985/2048) ≤ (-2466821919/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((4997631737/5000000000) ≤ Real.cos (12931/2048) ∧ Real.cos (12931/2048) ≤ (399810539/400000000)) ∧ ((19234173/625000000) ≤ Real.sin (12931/2048) ∧ Real.sin (12931/2048) ≤ (307746769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (13/16) 13 16 (2583565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 12 16 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((-78103527/78125000) ≤ Real.cos (3241/1024) ∧ Real.cos (3241/1024) ≤ (-1999450291/2000000000)) ∧ ((-14652663/625000000) ≤ Real.sin (3241/1024) ∧ Real.sin (3241/1024) ≤ (-234442607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 14 16 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 13 16 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((-232261411/312500000) ≤ Real.cos (4933/2048) ∧ Real.cos (4933/2048) ≤ (-7432365151/10000000000)) ∧ ((3345143803/5000000000) ≤ Real.sin (4933/2048) ∧ Real.sin (4933/2048) ≤ (6690287607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 14 16 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 13 16 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((2497251833/2500000000) ≤ Real.cos (3241/512) ∧ Real.cos (3241/512) ≤ (9989007333/10000000000)) ∧ ((468756339/10000000000) ≤ Real.sin (3241/512) ∧ Real.sin (3241/512) ≤ (23437817/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 14 16 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 13 16 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-9985844827/10000000000) ≤ Real.cos (6325/2048) ∧ Real.cos (6325/2048) ≤ (-4992922413/5000000000)) ∧ ((265943183/5000000000) ≤ Real.sin (6325/2048) ∧ Real.sin (6325/2048) ≤ (531886367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 14 16 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 13 16 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((379358559/500000000) ≤ Real.cos (11415/2048) ∧ Real.cos (11415/2048) ≤ (7587171181/10000000000)) ∧ ((-1302840489/2000000000) ≤ Real.sin (11415/2048) ∧ Real.sin (11415/2048) ≤ (-1628550611/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 14 16 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 13 16 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((1782372893/10000000000) ≤ Real.cos (1425/1024) ∧ Real.cos (1425/1024) ≤ (891186447/5000000000)) ∧ ((2459968837/2500000000) ≤ Real.sin (1425/1024) ∧ Real.sin (1425/1024) ≤ (9839875349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 14 16 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 13 16 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((-1995056937/2000000000) ≤ Real.cos (3289/1024) ∧ Real.cos (3289/1024) ≤ (-2493821171/2500000000)) ∧ ((-140526931/2000000000) ≤ Real.sin (3289/1024) ∧ Real.sin (3289/1024) ≤ (-351317327/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 14 16 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((8:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 8 (by norm_num) (13/16) 13 16 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((1048010349/10000000000) ≤ Real.cos (4933/1024) ∧ Real.cos (4933/1024) ≤ (20960207/200000000)) ∧ ((-2486233023/2500000000) ≤ Real.sin (4933/1024) ∧ Real.sin (4933/1024) ≤ (-9944932091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 14 16 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((9:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (175905/1048576) :=
  rpow_hi 9 (by norm_num) (13/16) 13 16 (175905/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((-2492372747/2500000000) ≤ Real.cos (3297/1024) ∧ Real.cos (3297/1024) ≤ (-9969490987/10000000000)) ∧ ((-195136083/2500000000) ≤ Real.sin (3297/1024) ∧ Real.sin (3297/1024) ≤ (-780544331/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (25/32) 25 32 (9762029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 24 32 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-7985058837/10000000000) ≤ Real.cos (5111/2048) ∧ Real.cos (5111/2048) ≤ (-1996264709/2500000000)) ∧ ((3009935023/5000000000) ≤ Real.sin (5111/2048) ∧ Real.sin (5111/2048) ≤ (6019870047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (25/32) 25 32 (888953/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 24 32 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((4939088919/5000000000) ≤ Real.cos (5/32) ∧ Real.cos (5/32) ≤ (9878177839/10000000000)) ∧ ((1556149927/10000000000) ≤ Real.sin (5/32) ∧ Real.sin (5/32) ≤ (194518741/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (25/32) 25 32 (5680157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 24 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-124655799/125000000) ≤ Real.cos (3293/1024) ∧ Real.cos (3293/1024) ≤ (-9972463919/10000000000)) ∧ ((-46349697/625000000) ≤ Real.sin (3293/1024) ∧ Real.sin (3293/1024) ≤ (-741595151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (25/32) 25 32 (4771439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 24 32 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((4215287377/5000000000) ≤ Real.cos (11705/2048) ∧ Real.cos (11705/2048) ≤ (1686114951/2000000000)) ∧ ((-5378234777/10000000000) ≤ Real.sin (11705/2048) ∧ Real.sin (11705/2048) ≤ (-672279347/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (25/32) 25 32 (2068993/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 24 32 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((253834439/10000000000) ≤ Real.cos (3165/2048) ∧ Real.cos (3165/2048) ≤ (6345861/250000000)) ∧ ((2499194471/2500000000) ≤ Real.sin (3165/2048) ∧ Real.sin (3165/2048) ≤ (1999355577/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (25/32) 25 32 (3668485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 24 32 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-9725440931/10000000000) ≤ Real.cos (6915/2048) ∧ Real.cos (6915/2048) ≤ (-972544093/1000000000)) ∧ ((-581796717/2500000000) ≤ Real.sin (6915/2048) ∧ Real.sin (6915/2048) ≤ (-2327186867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (25/32) 25 32 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 24 32 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((110089317/400000000) ≤ Real.cos (5111/1024) ∧ Real.cos (5111/1024) ≤ (1376116463/5000000000)) ∧ ((-4806901651/5000000000) ≤ Real.sin (5111/1024) ∧ Real.sin (5111/1024) ≤ (-9613803301/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (25/32) 25 32 (753629/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 24 32 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 26 32 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((2:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4881017/8388608) :=
  rpow_hi 2 (by norm_num) (25/32) 25 32 (4881017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 26 32 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((3:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (7111629/16777216) :=
  rpow_hi 3 (by norm_num) (25/32) 25 32 (7111629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 26 32 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((4:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2840081/8388608) :=
  rpow_hi 4 (by norm_num) (25/32) 25 32 (2840081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 26 32 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((5:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1192861/4194304) :=
  rpow_hi 5 (by norm_num) (25/32) 25 32 (1192861/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 26 32 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((6:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4137991/16777216) :=
  rpow_hi 6 (by norm_num) (25/32) 25 32 (4137991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 26 32 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((7:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1834245/8388608) :=
  rpow_hi 7 (by norm_num) (25/32) 25 32 (1834245/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 26 32 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((8:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 8 (by norm_num) (25/32) 25 32 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt178 : ((-155222323/156250000) ≤ Real.cos (6669/2048) ∧ Real.cos (6669/2048) ≤ (-9934228671/10000000000)) ∧ ((-1145033059/10000000000) ≤ Real.sin (6669/2048) ∧ Real.sin (6669/2048) ≤ (-572516529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((-4160586723/5000000000) ≤ Real.cos (2615/1024) ∧ Real.cos (2615/1024) ≤ (-1664234689/2000000000)) ∧ ((5545996077/10000000000) ≤ Real.sin (2615/1024) ∧ Real.sin (2615/1024) ≤ (2772998039/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt180 : ((1217227549/1250000000) ≤ Real.cos (235/1024) ∧ Real.cos (235/1024) ≤ (9737820393/10000000000)) ∧ ((2274830541/10000000000) ≤ Real.sin (235/1024) ∧ Real.sin (235/1024) ≤ (1137415271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt181 : ((-4936781149/5000000000) ≤ Real.cos (845/256) ∧ Real.cos (845/256) ≤ (-9873562297/10000000000)) ∧ ((-317034229/2000000000) ≤ Real.sin (845/256) ∧ Real.sin (845/256) ≤ (-198146393/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((8901478867/10000000000) ≤ Real.cos (11899/2048) ∧ Real.cos (11899/2048) ≤ (2225369717/2500000000)) ∧ ((-284794841/625000000) ≤ Real.sin (11899/2048) ∧ Real.sin (11899/2048) ≤ (-911343491/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((-775631913/10000000000) ≤ Real.cos (211/128) ∧ Real.cos (211/128) ≤ (-96953989/1250000000)) ∧ ((9969874379/10000000000) ≤ Real.sin (211/128) ∧ Real.sin (211/128) ≤ (498493719/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((-4706648919/5000000000) ≤ Real.cos (7139/2048) ∧ Real.cos (7139/2048) ≤ (-9413297837/10000000000)) ∧ ((-3374881307/10000000000) ≤ Real.sin (7139/2048) ∧ Real.sin (7139/2048) ≤ (-1687440653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((1921939143/5000000000) ≤ Real.cos (10459/2048) ∧ Real.cos (10459/2048) ≤ (3843878287/10000000000)) ∧ ((-2307929263/2500000000) ≤ Real.sin (10459/2048) ∧ Real.sin (10459/2048) ≤ (-9231717051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((962716343/1000000000) ≤ Real.cos (561/2048) ∧ Real.cos (561/2048) ≤ (9627163431/10000000000)) ∧ ((676282313/2500000000) ≤ Real.sin (561/2048) ∧ Real.sin (561/2048) ≤ (2705129253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (25/32) 25 32 (10845/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 24 32 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((-146523677/10000000000) ≤ Real.cos (3247/2048) ∧ Real.cos (3247/2048) ≤ (-36630919/2500000000)) ∧ ((4999463241/5000000000) ≤ Real.sin (3247/2048) ∧ Real.sin (3247/2048) ≤ (9998926483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (25/32) 25 32 (2577101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((11:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (2777639/16777216) :=
  rpow_hi 11 (by norm_num) (3/4) 24 32 (2777639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (13/16) 26 32 (2814475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((9:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (3014521/16777216) :=
  rpow_hi 9 (by norm_num) (25/32) 25 32 (3014521/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (47/64) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-17/64) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1260553/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (2474882008185959487/256000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1784041/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3475/1024) (4841/524288) (by norm_num) hx2
  have hc2r : (-2426817723/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-77286553/80000000) := cos_encl2 _ (3475/1024) (isub (-2426817723/2500000000) (-77286553/80000000) (imul_py (-4842125711/5000000000) (-1936767719/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2301947/1000000000) (2301947/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-5164929/20000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201759821/5000000000) := sin_encl2 _ (3475/1024) (iadd (-5164929/20000000) (-1201759821/5000000000) (imul_py (-2493045209/10000000000) (-2492938933/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-89419291/10000000000) (89419291/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2426817723/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-77286553/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-5164929/20000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1201759821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5834831927/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1148871217/2000000000) := imul_px (-5834831927/10000000000) (-1148871217/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-310452783/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1429140997/10000000000) := imul_px (-310452783/2000000000) (-1429140997/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4165168073/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (851128783/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-310452783/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1429140997/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7487453/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (3922595176686159049/256000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2889643/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2837/1024) (15445/1048576) (by norm_num) hx3
  have hc3r : (-937275811/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9264920971/10000000000) := cos_encl2 _ (2837/1024) (isub (-937275811/1000000000) (-9264920971/10000000000) (imul_py (-4659672509/5000000000) (-9318334063/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13353273/2500000000) (13353273/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488603793/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3763535751/10000000000) := sin_encl2 _ (2837/1024) (iadd (3488603793/10000000000) (3763535751/10000000000) (imul_nn (906468271/2500000000) (181313323/500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-137269291/10000000000) (137269291/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-937275811/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9264920971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488603793/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3763535751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4182939877/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4064439287/10000000000) := imul_px (-4182939877/10000000000) (-4064439287/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (76520989/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1679616991/10000000000) := imul_nn (76520989/500000000) (1679616991/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-4442951/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (47801157/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-4368827/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (125237997/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3030765/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (4949764016375239539/256000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (547729/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (129/256) (19345/1048576) (by norm_num) hx4
  have hc4r : (4333230361/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4423055657/5000000000) := cos_encl2 _ (129/256) (isub (4333230361/5000000000) (4423055657/5000000000) (imul_nn (8755540883/10000000000) (8757031153/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-89080161/10000000000) (89080161/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4666120601/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4990056267/10000000000) := sin_encl2 _ (129/256) (iadd (4666120601/10000000000) (4990056267/10000000000) (imul_nn (4827677577/10000000000) (4828499291/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10097311/625000000) (10097311/625000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4333230361/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4423055657/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4666120601/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4990056267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (766013807/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3196058817/10000000000) := imul_nn (766013807/2500000000) (3196058817/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (329944407/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (225360511/1250000000) := imul_nn (329944407/2000000000) (225360511/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (95196357/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (677452689/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (16278779/100000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1026680041/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5145339/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (11492996132685245547/512000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3817427/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1853/512) (22483/1048576) (by norm_num) hx5
  have hc5r : (-897979107/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34299447/39062500) := cos_encl2 _ (1853/512) (isub (-897979107/1000000000) (-34299447/39062500) (imul_py (-8881245509/10000000000) (-8879203993/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-98545561/10000000000) (98545561/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-957291079/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404545177/10000000000) := sin_encl2 _ (1853/512) (iadd (-957291079/2000000000) (-4404545177/10000000000) (imul_py (-4596028527/10000000000) (-918994409/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-47606717/2500000000) (47606717/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-897979107/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-34299447/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-957291079/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404545177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2753977133/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2626027859/10000000000) := imul_px (-2753977133/10000000000) (-2626027859/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-733969677/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1317265491/10000000000) := imul_px (-733969677/5000000000) (-1317265491/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (292306291/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (380617793/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (79969273/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (736094591/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4500547/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (12794954369750871061/512000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3219279/524288) (3244209/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (789/128) (12465/524288) (by norm_num) hx6
  have hc6r : (9898071763/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (124467341/125000000) := cos_encl2 _ (789/128) (isub (9898071763/10000000000) (124467341/125000000) (imul_nn (9926326397/10000000000) (4964566323/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-14127317/5000000000) (14127317/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1424478897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-952010759/10000000000) := sin_encl2 _ (789/128) (iadd (-1424478897/10000000000) (-952010759/10000000000) (imul_py (-37137899/312500000) (-148509611/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-236066129/10000000000) (236066129/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9898071763/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (124467341/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1424478897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-952010759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1290942501/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2671104041/10000000000) := imul_nn (1290942501/5000000000) (2671104041/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-191060729/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-248329407/10000000000) := imul_px (-191060729/5000000000) (-248329407/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2874191293/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3432339627/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-433951/19531250) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (7621331/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4018845/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (13895744374397320439/512000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (526223/262144) (539761/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1041/512) (6769/262144) (by norm_num) hx7
  have hc7r : (-938426731/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4228447859/10000000000) := cos_encl2 _ (1041/512) (isub (-938426731/2000000000) (-4228447859/10000000000) (imul_py (-4461034367/10000000000) (-4459547147/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-28887411/1250000000) (28887411/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4415819491/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4532502763/5000000000) := sin_encl2 _ (1041/512) (iadd (4415819491/5000000000) (4532502763/5000000000) (imul_nn (894683041/1000000000) (4474907049/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-28797857/2500000000) (28797857/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-938426731/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4228447859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4415819491/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4532502763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-280990569/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-982555687/10000000000) := imul_px (-280990569/2500000000) (-982555687/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2052189693/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2171448001/10000000000) := imul_nn (2052189693/10000000000) (2171448001/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1750229017/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (122489197/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1830006781/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (531842637/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (14849292049129032041/512000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057285/1048576) (4115259/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7981/2048) (28987/1048576) (by norm_num) hx8
  have hc8r : (-186740739/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771952573/2500000000) := cos_encl2 _ (7981/2048) (isub (-186740739/250000000) (-1771952573/2500000000) (imul_py (-7280110791/10000000000) (-7277329061/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-189518769/10000000000) (189518769/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1764226543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6651781569/10000000000) := sin_encl2 _ (7981/2048) (iadd (-1764226543/2500000000) (-6651781569/10000000000) (imul_py (-6855653643/10000000000) (-3426517049/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-201252529/10000000000) (201252529/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-186740739/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771952573/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1764226543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6651781569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1622156301/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-745013819/5000000000) := imul_px (-1622156301/10000000000) (-745013819/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-766263221/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1398363947/10000000000) := imul_px (-766263221/5000000000) (-1398363947/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (32018179/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (479878151/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (297480339/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (630424619/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3341553/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (3922595176687815761/128000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5841069/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11349/2048) (30381/1048576) (by norm_num) hx9
  have hc9r : (3587259003/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7569062493/10000000000) := cos_encl2 _ (11349/2048) (isub (3587259003/5000000000) (7569062493/10000000000) (imul_nn (1842560707/2500000000) (7373337671/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-97862411/5000000000) (97862411/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3484459091/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3269409393/5000000000) := sin_encl2 _ (11349/2048) (iadd (-3484459091/5000000000) (-3269409393/5000000000) (imul_py (-6755286197/10000000000) (-6752450771/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-42726397/2000000000) (42726397/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3587259003/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7569062493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3484459091/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3269409393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (345183867/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (753772959/5000000000) := imul_nn (345183867/2500000000) (753772959/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1388013927/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-786497/6250000) := imul_px (-1388013927/10000000000) (-786497/6250000) hp9 hs9 (by norm_num)
  have hS9 : (188601023/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (123365111/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-272633397/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1227019/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3092753/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (1644276014906379851/51200000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (732377/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1493/2048) (32039/1048576) (by norm_num) hx10
  have hc10r : (290054713/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (957739571/1250000000) := cos_encl2 _ (1493/2048) (isub (290054713/400000000) (957739571/1250000000) (imul_nn (372745071/500000000) (7458382973/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-40706719/2000000000) (40706719/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3215135879/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1377831919/2000000000) := sin_encl2 _ (1493/2048) (iadd (3215135879/5000000000) (1377831919/2000000000) (imul_nn (1331632189/2000000000) (832658801/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-227889187/10000000000) (227889187/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (290054713/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (957739571/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3215135879/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1377831919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1289494609/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (706208213/5000000000) := imul_nn (1289494609/10000000000) (706208213/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (571740461/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1269964517/10000000000) := imul_nn (571740461/5000000000) (1269964517/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2798302793/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1939859323/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (26473667/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (254483711/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2883683/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (8561685071523238097/256000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (531563/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (2109/1024) (8341/262144) (by norm_num) hx11
  have hc11r : (-497636531/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412133477/10000000000) := cos_encl2 _ (2109/1024) (isub (-497636531/1000000000) (-4412133477/10000000000) (imul_py (-4695437821/10000000000) (-2346530483/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-280927489/10000000000) (280927489/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8675221291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8978493167/10000000000) := sin_encl2 _ (2109/1024) (iadd (8675221291/10000000000) (8978493167/10000000000) (imul_nn (8824622563/10000000000) (1765818379/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-18675159/1250000000) (18675159/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-497636531/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4412133477/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8675221291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8978493167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-855342153/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-730472323/10000000000) := imul_px (-855342153/10000000000) (-730472323/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (179533583/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (771615747/5000000000) := imul_nn (179533583/1250000000) (771615747/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (758969/3906250) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3149246323/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (744607999/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2815650049/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2705183/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (17744718386129416883/512000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399037/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3353/1024) (34435/1048576) (by norm_num) hx12
  have hc12r : (-2488853021/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616442943/625000000) := cos_encl2 _ (3353/1024) (isub (-2488853021/2500000000) (-616442943/625000000) (imul_py (-9911921967/10000000000) (-1981315441/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-43490117/10000000000) (43490117/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-329963507/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998092853/10000000000) := sin_encl2 _ (3353/1024) (iadd (-329963507/2000000000) (-998092853/10000000000) (imul_py (-662156123/5000000000) (-661799071/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-325505289/10000000000) (325505289/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2488853021/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-616442943/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-329963507/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-998092853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1605225297/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-305954231/2000000000) := imul_px (-1605225297/10000000000) (-305954231/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-4156547/156250000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-154804843/10000000000) := imul_px (-4156547/156250000) (-154804843/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (337735343/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (50608599/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (122319699/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1330422603/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (79711/524288) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (18316303361626137459/512000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4641081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8995/2048) (35641/1048576) (by norm_num) hx13
  have hc13r : (-433889651/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2824073989/10000000000) := cos_encl2 _ (8995/2048) (isub (-433889651/1250000000) (-2824073989/10000000000) (imul_py (-3148504977/10000000000) (-157334311/500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-322612231/10000000000) (322612231/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9598430163/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4689456301/5000000000) := sin_encl2 _ (8995/2048) (iadd (-9598430163/10000000000) (-4689456301/5000000000) (imul_py (-9491412773/10000000000) (-1185741249/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-10701739/1000000000) (10701739/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433889651/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2824073989/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9598430163/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4689456301/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-527737091/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-206247243/5000000000) := imul_px (-527737091/10000000000) (-206247243/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-145931333/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-68495899/500000000) := imul_px (-145931333/1000000000) (-68495899/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-47500437/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (603490341/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-11805817/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (645463613/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-80151061/2500000000) (10093843/2000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-3299403037/10000000000) (4509735761/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-6860582183/10000000000) (-2681214159/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-1310073683/1250000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (12726983941/10000000000) := iadd (-1310073683/1250000000) (12726983941/10000000000) (iadd (-3620007281/10000000000) (18089412259/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2655014661/10000000000) (16865904863/10000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (-68580509/2000000000) (62718403/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-1897107329/1000000000) (-890446687/500000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3772800169/2500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (18089940349/5000000000) := isub (3772800169/2500000000) (18089940349/5000000000) (isub (-339716633/1250000000) (1075550463/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (47/64) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (15/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (103123621/10000000000) (28036033/2000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-2548988579/1250000000) (-19106609951/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-20288785011/10000000000) (-9483214893/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1843601083/2500000000) (-1150634033/2000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (68495899/2000000000) (48453763/1250000000) hM hi13 (by norm_num)
  have hYI := isub (-1940508609/2500000000) (-304782483/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-51/256) (-47/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-977308163643/5000000000) (-1947098121643/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (65377807617/10000000000) (69868164063/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (80316723887/10000000000) (103152353459/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-2548988579/2500000000) (-4478111707/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (70120769571/10000000000) (18839226009/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1843601083/5000000000) (-1348399257/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (133368236283/5000000000) (57047953229/2000000000) hw hi13 (by norm_num)
  have hZI := isub (-288926968311/10000000000) (-6735831777/250000000) g3 g4 (by norm_num)
  have hPR2 : (-547882459/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (11737598897/5000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3257385911/2000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (38333761563/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_zero
  have hdI : (3257385911/2000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (47/64) (3/4) (14309/1024) (79711/524288) (0) (3257385911/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (47/64)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-17/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (4959121503309465663/512000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783819/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6987/2048) (4853/524288) (by norm_num) hx2
  have hc2r : (-2415581317/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505611/2000000000) := cos_encl2 _ (6987/2048) (isub (-2415581317/2500000000) (-1922505611/2000000000) (imul_py (-9637633101/10000000000) (-4818610111/5000000000) pt36.1 hd2.1 (by norm_num)) (imul_nx (-24692167/10000000000) (24692167/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1378398947/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2578264753/10000000000) := sin_encl2 _ (6987/2048) (iadd (-1378398947/5000000000) (-2578264753/10000000000) (imul_py (-166724279/625000000) (-2667474183/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_nx (-8920943/1000000000) (8920943/1000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2415581317/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505611/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1378398947/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2578264753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5871058947/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2888940589/5000000000) := imul_px (-5871058947/10000000000) (-2888940589/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-209387007/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-96858673/625000000) := imul_px (-209387007/1250000000) (-96858673/625000000) hp2 hs2 (by norm_num)
  have hS2 : (4128941053/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2111059411/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-209387007/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-96858673/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (7860021619269325001/512000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (184443/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (2867/1024) (955/65536) (by norm_num) hx3
  have hc3r : (-378816429/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371726859/10000000000) := cos_encl2 _ (2867/1024) (isub (-378816429/400000000) (-9371726859/10000000000) (imul_py (-4710784477/5000000000) (-942056863/1000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-48841771/10000000000) (48841771/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1607036697/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (872253543/2500000000) := sin_encl2 _ (2867/1024) (iadd (1607036697/5000000000) (872253543/2500000000) (imul_nn (67027317/200000000) (837930429/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_nx (-17161557/1250000000) (17161557/1250000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-378816429/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371726859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1607036697/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (872253543/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2149849543/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4182476849/10000000000) := imul_px (-2149849543/5000000000) (-4182476849/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (717199069/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (396015323/2500000000) := imul_nn (717199069/5000000000) (396015323/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-170758033/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (39641973/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-120348959/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8580631/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (9918243006625585011/512000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (586201/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1107/2048) (19417/1048576) (by norm_num) hx4
  have hc4r : (2119403861/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167415801/2500000000) := cos_encl2 _ (1107/2048) (isub (2119403861/2500000000) (2167415801/2500000000) (imul_nn (857290429/1000000000) (4287187179/5000000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-47644423/5000000000) (47644423/5000000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (498622409/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5304658203/10000000000) := sin_encl2 _ (1107/2048) (iadd (498622409/1000000000) (5304658203/10000000000) (imul_nn (2572500009/5000000000) (205835291/400000000) pt42.2 hd4.1 (by norm_num)) (imul_px (-19846991/1250000000) (19846991/1250000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2119403861/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167415801/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (498622409/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5304658203/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (11964533/39062500) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (200056091/625000000) := imul_nn (11964533/39062500) (200056091/625000000) hp4 hc4 (by norm_num)
  have hi4 : (900749027/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (78340607/400000000) := imul_nn (900749027/5000000000) (78340607/400000000) hp4 hs4 (by norm_num)
  have hS4 : (578432483/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3240539429/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (195100017/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1992837699/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (23029447089006186603/1024000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (477061/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (3749/1024) (2811/131072) (by norm_num) hx5
  have hc5r : (-8786952193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572003031/10000000000) := cos_encl2 _ (3749/1024) (isub (-8786952193/10000000000) (-8572003031/10000000000) (imul_py (-8680475739/10000000000) (-1735695897/2000000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-53238227/5000000000) (53238227/5000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-160967929/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4777505041/10000000000) := sin_encl2 _ (3749/1024) (iadd (-160967929/312500000) (-4777505041/10000000000) (imul_py (-992962053/2000000000) (-620458563/1250000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-186163463/10000000000) (186163463/10000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8786952193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572003031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-160967929/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4777505041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2763463767/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-657227913/2500000000) := imul_px (-2763463767/10000000000) (-657227913/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-161996207/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-73259649/500000000) := imul_px (-161996207/1000000000) (-73259649/500000000) hp5 hs5 (by norm_num)
  have hS5 : (16087331/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (611627777/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-29580967/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (527644719/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (25638286245170874389/1024000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1622087/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12721/2048) (6201/262144) (by norm_num) hx6
  have hc6r : (995451321/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995612003/5000000000) := cos_encl2 _ (12721/2048) (isub (995451321/1000000000) (4995612003/5000000000) (imul_nn (9971473317/10000000000) (9974263899/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-16960107/10000000000) (16960107/10000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952920143/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240419181/5000000000) := sin_encl2 _ (12721/2048) (iadd (-952920143/10000000000) (-240419181/5000000000) (imul_py (-716979551/10000000000) (-358389477/5000000000) pt48.2 hd6.1 (by norm_num)) (imul_px (-14746287/625000000) (14746287/625000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (995451321/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4995612003/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952920143/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-240419181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1335165047/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2756276241/10000000000) := imul_nn (1335165047/5000000000) (2756276241/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-13144091/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2015413/156250000) := imul_px (-13144091/500000000) (-2015413/156250000) hp6 hs6 (by norm_num)
  have hS6 : (1399514371/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1683952009/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-161021877/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (398658287/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (27844028322819109111/1024000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (553191/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4269/2048) (6759/262144) (by norm_num) hx7
  have hc7r : (-2569192267/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2343815437/5000000000) := cos_encl2 _ (4269/2048) (isub (-2569192267/5000000000) (-2343815437/5000000000) (imul_py (-4913824371/10000000000) (-4912191037/10000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-224560163/10000000000) (224560163/10000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (68638787/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4418067459/5000000000) := sin_encl2 _ (4269/2048) (iadd (68638787/80000000) (4418067459/5000000000) (imul_nn (8706544157/10000000000) (272169973/312500000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-63347891/5000000000) (63347891/5000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2569192267/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2343815437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (68638787/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4418067459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1268856837/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-561441137/5000000000) := imul_px (-1268856837/10000000000) (-561441137/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (513807503/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1090983959/5000000000) := imul_nn (513807503/2500000000) (1090983959/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (306034381/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (140313859/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (866593129/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (516125241/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (29754729019883394409/1024000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2086503/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4047/1024) (14439/524288) (by norm_num) hx8
  have hc8r : (-443158343/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-668876883/1000000000) := cos_encl2 _ (4047/1024) (isub (-443158343/625000000) (-668876883/1000000000) (imul_py (-3445478897/5000000000) (-1722086131/2500000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-99787847/5000000000) (99787847/5000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7436481151/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1763544041/2500000000) := sin_encl2 _ (4047/1024) (iadd (-7436481151/10000000000) (-1763544041/2500000000) (imul_py (-7246702747/10000000000) (-905494321/1250000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-47444601/2500000000) (47444601/2500000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-443158343/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-668876883/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7436481151/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1763544041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1590681561/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-726288601/5000000000) := imul_px (-1590681561/10000000000) (-726288601/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-834145517/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1531931471/10000000000) := imul_px (-834145517/5000000000) (-1531931471/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-7563707/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (396222271/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (8111903/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (524347367/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (7860021619272644689/256000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (184443/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (2867/512) (955/32768) (by norm_num) hx9
  have hc9r : (3782916563/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7937258751/10000000000) := cos_encl2 _ (2867/512) (isub (3782916563/5000000000) (7937258751/10000000000) (imul_nn (484368723/625000000) (7753192309/10000000000) pt57.1 hd9.1 (by norm_num)) (imul_nx (-92033221/5000000000) (92033221/5000000000) pt57.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1308331343/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1217410389/2000000000) := sin_encl2 _ (2867/512) (iadd (-1308331343/2000000000) (-1217410389/2000000000) (imul_py (-1578923863/2500000000) (-789126651/1250000000) pt57.2 hd9.1 (by norm_num)) (imul_px (-225961263/10000000000) (225961263/10000000000) pt57.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782916563/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7937258751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1308331343/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1217410389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (753450231/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1636096959/10000000000) := imul_nn (753450231/5000000000) (1636096959/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1348423303/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-60618449/500000000) := imul_px (-1348423303/10000000000) (-60618449/500000000) hp9 hs9 (by norm_num)
  have hS9 : (723195403/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2428541501/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1283528079/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-81837123/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (3294769009563841099/102400000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (199111/262144) (215097/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (809/1024) (7993/262144) (by norm_num) hx10
  have hc10r : (3409151341/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (906847123/1250000000) := cos_encl2 _ (809/1024) (isub (3409151341/5000000000) (906847123/1250000000) (imul_nn (1758725999/2500000000) (703817567/1000000000) pt60.1 hd10.1 (by norm_num)) (imul_px (-108300657/5000000000) (108300657/5000000000) pt60.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6885905339/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1829601949/2500000000) := sin_encl2 _ (809/1024) (iadd (6885905339/10000000000) (1829601949/2500000000) (imul_nn (1775126369/2500000000) (7103807659/10000000000) pt60.2 hd10.1 (by norm_num)) (imul_px (-214600137/10000000000) (214600137/10000000000) pt60.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3409151341/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (906847123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6885905339/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1829601949/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1256900547/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (346588757/2500000000) := imul_nn (1256900547/10000000000) (346588757/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (634681283/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (349628647/2500000000) := imul_nn (634681283/5000000000) (349628647/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2703291353/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3814896529/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-14165513/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (617420171/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (17155741729229241553/512000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (274121/131072) (282423/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1087/512) (4151/131072) (by norm_num) hx11
  have hc11r : (-5515663537/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2486898343/5000000000) := cos_encl2 _ (1087/512) (isub (-5515663537/10000000000) (-2486898343/5000000000) (imul_py (-655755689/1250000000) (-5243414711/10000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-10784721/400000000) (10784721/400000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8343050711/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169900141/2500000000) := sin_encl2 _ (1087/512) (iadd (8343050711/10000000000) (2169900141/2500000000) (imul_nn (4254595481/5000000000) (8513460313/10000000000) pt63.2 hd11.1 (by norm_num)) (imul_nx (-166140251/10000000000) (166140251/10000000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5515663537/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2486898343/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8343050711/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2169900141/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-984231301/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-213724793/2500000000) := imul_px (-984231301/10000000000) (-213724793/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (286801717/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (774406787/5000000000) := imul_nn (286801717/2000000000) (774406787/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (429765013/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2959997357/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2773131/19531250) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (695913479/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1352589/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2812281/16777216) := rpow_mid 12 (by norm_num) rp67 rp68 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (35556529251803084467/1024000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467551/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (855/256) (34529/1048576) (by norm_num) hx12
  have hc12r : (-493449073/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9733953651/10000000000) := cos_encl2 _ (855/256) (isub (-493449073/500000000) (-9733953651/10000000000) (imul_py (-2451031331/2500000000) (-9798809787/10000000000) pt66.1 hd12.1 (by norm_num)) (imul_nx (-8107017/1250000000) (8107017/1250000000) pt66.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-91695761/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-822818927/5000000000) := sin_encl2 _ (855/256) (iadd (-91695761/400000000) (-822818927/5000000000) (imul_py (-1969549859/10000000000) (-98424101/500000000) pt66.2 hd12.1 (by norm_num)) (imul_nx (-161422083/5000000000) (161422083/5000000000) pt66.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-493449073/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9733953651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-91695761/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-822818927/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1654288117/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1569514111/10000000000) := imul_px (-1654288117/10000000000) (-1569514111/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-96065643/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-265344579/10000000000) := imul_px (-96065643/2500000000) (-265344579/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (12954387/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (695241623/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2071161/20000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2518309337/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2550747/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2655055/16777216) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (36701860355903711091/1024000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640551/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9133/2048) (35545/1048576) (by norm_num) hx13
  have hc13r : (-1415242521/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-543162147/2500000000) := cos_encl2 _ (9133/2048) (isub (-1415242521/5000000000) (-543162147/2500000000) (imul_py (-2502285659/10000000000) (-2500847971/10000000000) pt69.1 hd13.1 (by norm_num)) (imul_nx (-328199383/10000000000) (328199383/10000000000) pt69.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9766691289/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198935231/1250000000) := sin_encl2 _ (9133/2048) (iadd (-9766691289/10000000000) (-1198935231/1250000000) (imul_py (-2420466981/2500000000) (-9676305213/10000000000) pt69.2 hd13.1 (by norm_num)) (imul_nx (-16964673/2000000000) (16964673/2000000000) pt69.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1415242521/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-543162147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9766691289/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1198935231/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-447934477/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-165160801/5000000000) := imul_px (-447934477/10000000000) (-165160801/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-386403539/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-182281759/1250000000) := imul_px (-386403539/2500000000) (-182281759/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-191581271/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (265040411/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-63754207/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (212011053/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2415637/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1258667/8388608) := rpow_mid 14 (by norm_num) rp73 rp74 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (472028391618141311/12800000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5799569/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1407/256) (36497/1048576) (by norm_num) hx14
  have hc14r : (6808273837/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7305617363/10000000000) := cos_encl2 _ (1407/256) (isub (6808273837/10000000000) (7305617363/10000000000) (imul_nn (7054807623/10000000000) (7059083577/10000000000) pt72.1 hd14.1 (by norm_num)) (imul_nx (-123266893/5000000000) (123266893/5000000000) pt72.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7328732009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6833041071/10000000000) := sin_encl2 _ (1407/256) (iadd (-7328732009/10000000000) (-6833041071/10000000000) (imul_py (-708303177/1000000000) (-707874131/1000000000) pt72.2 hd14.1 (by norm_num)) (imul_px (-245700239/10000000000) (245700239/10000000000) pt72.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808273837/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7305617363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7328732009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6833041071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (980276953/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (34255309/312500000) := imul_nn (980276953/10000000000) (34255309/312500000) hp14 hc14 (by norm_num)
  have hi14 : (-1099638121/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-491921509/5000000000) := imul_px (-1099638121/10000000000) (-491921509/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (597114411/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (539082883/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1609671777/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (76212247/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1148147/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2395547/16777216) := rpow_mid 15 (by norm_num) rp76 rp77 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (38749490327558086739/1024000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148761/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (91/512) (37607/1048576) (by norm_num) hx15
  have hc15r : (9772728643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9905876867/10000000000) := cos_encl2 _ (91/512) (isub (9772728643/10000000000) (9905876867/10000000000) (imul_nn (9836137697/10000000000) (9842467813/10000000000) pt75.1 hd15.1 (by norm_num)) (imul_px (-31704527/5000000000) (31704527/5000000000) pt75.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (282773087/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060499693/5000000000) := sin_encl2 _ (91/512) (iadd (282773087/2000000000) (1060499693/5000000000) (imul_nn (1766863871/10000000000) (35360019/200000000) pt75.2 hd15.1 (by norm_num)) (imul_px (-88249609/2500000000) (88249609/2500000000) pt75.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9772728643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9905876867/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (282773087/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1060499693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1337591299/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (17680223/125000000) := imul_nn (1337591299/10000000000) (17680223/125000000) hp15 hc15 (by norm_num)
  have hi15 : (96757731/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (151424221/5000000000) := imul_nn (96757731/5000000000) (151424221/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (193470571/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (892687343/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-283231263/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (379060689/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1094999/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2286963/16777216) := rpow_mid 16 (by norm_num) rp79 rp80 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (19836486013257795089/512000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094707/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2213/2048) (38349/1048576) (by norm_num) hx16
  have hc16r : (438248743/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (62886733/125000000) := cos_encl2 _ (2213/2048) (isub (438248743/1000000000) (62886733/125000000) (imul_nn (588142331/1250000000) (2354143711/5000000000) pt78.1 hd16.1 (by norm_num)) (imul_px (-161325609/5000000000) (161325609/5000000000) pt78.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (33766221/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (359777597/400000000) := sin_encl2 _ (2213/2048) (iadd (33766221/39062500) (359777597/400000000) (imul_nn (8816346213/10000000000) (551390393/625000000) pt78.2 hd16.1 (by norm_num)) (imul_px (-172193637/10000000000) (172193637/10000000000) pt78.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438248743/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (62886733/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (33766221/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (359777597/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (114412769/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (137157089/2000000000) := imul_nn (114412769/2000000000) (137157089/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1128356269/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (613032321/5000000000) := imul_nn (1128356269/10000000000) (613032321/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (501353911/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4256534817/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-143900023/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1605125331/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-598575209/5000000000) (-665860663/10000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-1007300161/2500000000) (11235877317/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (114412769/125000000) (137157089/125000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1963335229/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (32778461091/10000000000) := iadd (1963335229/5000000000) (32778461091/10000000000) (iadd (-2613175531/5000000000) (21805893971/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35028677307/10000000000) (29795743719/5000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (-902883/20000000) (80943763/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (1128356269/625000000) (613032321/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (1916337409/1250000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (20994614317/5000000000) := isub (1916337409/1250000000) (20994614317/5000000000) (isub (4368466693/1250000000) (30021464469/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (47/64) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-192877157/10000000000) (-75977229/5000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (1970904523/1250000000) (4291226247/2500000000) hT hi16 (by norm_num)
  have hY := iadd (15574359027/10000000000) (1701295053/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1598762023/2000000000) (960099623/1000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-344830681/10000000000) (-299719633/10000000000) hM hi16 (by norm_num)
  have hYI := isub (2073382437/2500000000) (9945826911/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-258178711/1250000000) (-1909179687/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-245258178711/1250000000) (-122158332467/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (30567321777/5000000000) (105/16) hT h2s (by norm_num)
  have g1 := imul_py (-67277795691/5000000000) (-111811784591/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (689816583/1000000000) (4023024607/5000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-7978589097/625000000) (-103765735377/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (139891677/400000000) (4500466983/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-7517559527/312500000) (-220540992399/10000000000) hw hi16 (by norm_num)
  have hZI := isub (56009571081/2500000000) (245062371847/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-40974119/78125000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (152817719/62500000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (288116297/250000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (39118830281/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_zero
  have hdI : (288116297/250000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (23/32) (47/64) (14) (2286963/16777216) (0) (288116297/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (47/64) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-17/64) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1260553/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (4959121503309465663/512000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783819/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6987/2048) (4853/524288) (by norm_num) hx2
  have hc2r : (-2415581317/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505611/2000000000) := cos_encl2 _ (6987/2048) (isub (-2415581317/2500000000) (-1922505611/2000000000) (imul_py (-9637633101/10000000000) (-4818610111/5000000000) pt36.1 hd2.1 (by norm_num)) (imul_nx (-24692167/10000000000) (24692167/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1378398947/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2578264753/10000000000) := sin_encl2 _ (6987/2048) (iadd (-1378398947/5000000000) (-2578264753/10000000000) (imul_py (-166724279/625000000) (-2667474183/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_nx (-8920943/1000000000) (8920943/1000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2415581317/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505611/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1378398947/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2578264753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2903908039/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5715642049/10000000000) := imul_px (-2903908039/5000000000) (-5715642049/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-414262993/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-766522519/5000000000) := imul_px (-414262993/2500000000) (-766522519/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2096091961/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4284357951/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-414262993/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-766522519/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7487453/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (7860021619269325001/512000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (184443/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (2867/1024) (955/65536) (by norm_num) hx3
  have hc3r : (-378816429/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371726859/10000000000) := cos_encl2 _ (2867/1024) (isub (-378816429/400000000) (-9371726859/10000000000) (imul_py (-4710784477/5000000000) (-942056863/1000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-48841771/10000000000) (48841771/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1607036697/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (872253543/2500000000) := sin_encl2 _ (2867/1024) (iadd (1607036697/5000000000) (872253543/2500000000) (imul_nn (67027317/200000000) (837930429/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_nx (-17161557/1250000000) (17161557/1250000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-378816429/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371726859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1607036697/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (872253543/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-528315121/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-411129409/1000000000) := imul_px (-528315121/1250000000) (-411129409/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (140998571/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (778550793/5000000000) := imul_nn (140998571/1000000000) (778550793/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-17168523/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (173063861/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-123533131/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6014137/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3030765/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (9918243006625585011/512000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (586201/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1107/2048) (19417/1048576) (by norm_num) hx4
  have hc4r : (2119403861/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167415801/2500000000) := cos_encl2 _ (1107/2048) (isub (2119403861/2500000000) (2167415801/2500000000) (imul_nn (857290429/1000000000) (4287187179/5000000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-47644423/5000000000) (47644423/5000000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (498622409/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5304658203/10000000000) := sin_encl2 _ (1107/2048) (iadd (498622409/1000000000) (5304658203/10000000000) (imul_nn (2572500009/5000000000) (205835291/400000000) pt42.2 hd4.1 (by norm_num)) (imul_px (-19846991/1250000000) (19846991/1250000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2119403861/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167415801/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (498622409/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5304658203/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2997288369/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3132308937/10000000000) := imul_nn (2997288369/10000000000) (3132308937/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (88144783/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1916548303/10000000000) := imul_nn (88144783/500000000) (1916548303/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2962951323/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1652686399/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (757914699/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1940604851/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5145339/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (23029447089006186603/1024000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (477061/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (3749/1024) (2811/131072) (by norm_num) hx5
  have hc5r : (-8786952193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572003031/10000000000) := cos_encl2 _ (3749/1024) (isub (-8786952193/10000000000) (-8572003031/10000000000) (imul_py (-8680475739/10000000000) (-1735695897/2000000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-53238227/5000000000) (53238227/5000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-160967929/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4777505041/10000000000) := sin_encl2 _ (3749/1024) (iadd (-160967929/312500000) (-4777505041/10000000000) (imul_py (-992962053/2000000000) (-620458563/1250000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-186163463/10000000000) (186163463/10000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8786952193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572003031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-160967929/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4777505041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2694836129/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-20509003/80000000) := imul_px (-2694836129/10000000000) (-20509003/80000000) hp5 hc5 (by norm_num)
  have hi5 : (-789866031/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-714403221/5000000000) := imul_px (-789866031/5000000000) (-714403221/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (134057597/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (741747423/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7987833/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (511798409/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4500547/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (25638286245170874389/1024000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1622087/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12721/2048) (6201/262144) (by norm_num) hx6
  have hc6r : (995451321/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995612003/5000000000) := cos_encl2 _ (12721/2048) (isub (995451321/1000000000) (4995612003/5000000000) (imul_nn (9971473317/10000000000) (9974263899/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-16960107/10000000000) (16960107/10000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952920143/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240419181/5000000000) := sin_encl2 _ (12721/2048) (iadd (-952920143/10000000000) (-240419181/5000000000) (imul_py (-716979551/10000000000) (-358389477/5000000000) pt48.2 hd6.1 (by norm_num)) (imul_px (-14746287/625000000) (14746287/625000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (995451321/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4995612003/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952920143/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-240419181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2596607599/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1340090431/5000000000) := imul_nn (2596607599/10000000000) (1340090431/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-255624169/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-62712687/5000000000) := imul_px (-255624169/10000000000) (-62712687/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2864722793/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (684385657/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-319526833/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (77274607/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4018845/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (27844028322819109111/1024000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (553191/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4269/2048) (6759/262144) (by norm_num) hx7
  have hc7r : (-2569192267/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2343815437/5000000000) := cos_encl2 _ (4269/2048) (isub (-2569192267/5000000000) (-2343815437/5000000000) (imul_py (-4913824371/10000000000) (-4912191037/10000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-224560163/10000000000) (224560163/10000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (68638787/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4418067459/5000000000) := sin_encl2 _ (4269/2048) (iadd (68638787/80000000) (4418067459/5000000000) (imul_nn (8706544157/10000000000) (272169973/312500000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-63347891/5000000000) (63347891/5000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2569192267/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2343815437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (68638787/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4418067459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-307714507/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-217851019/2000000000) := imul_px (-307714507/2500000000) (-217851019/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (199368163/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2116623917/10000000000) := imul_nn (199368163/1000000000) (2116623917/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (326772953/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (233267319/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1674154797/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (312874619/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (29754729019883394409/1024000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2086503/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4047/1024) (14439/524288) (by norm_num) hx8
  have hc8r : (-443158343/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-668876883/1000000000) := cos_encl2 _ (4047/1024) (isub (-443158343/625000000) (-668876883/1000000000) (imul_py (-3445478897/5000000000) (-1722086131/2500000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-99787847/5000000000) (99787847/5000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7436481151/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1763544041/2500000000) := sin_encl2 _ (4047/1024) (iadd (-7436481151/10000000000) (-1763544041/2500000000) (imul_py (-7246702747/10000000000) (-905494321/1250000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-47444601/2500000000) (47444601/2500000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-443158343/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-668876883/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7436481151/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1763544041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-769914591/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-351534889/2500000000) := imul_px (-769914591/5000000000) (-351534889/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-403739391/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-741478469/5000000000) := imul_px (-403739391/2500000000) (-741478469/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (94035583/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (463266817/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (59197233/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (510020007/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3341553/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (7860021619272644689/256000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (184443/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (2867/512) (955/32768) (by norm_num) hx9
  have hc9r : (3782916563/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7937258751/10000000000) := cos_encl2 _ (2867/512) (isub (3782916563/5000000000) (7937258751/10000000000) (imul_nn (484368723/625000000) (7753192309/10000000000) pt57.1 hd9.1 (by norm_num)) (imul_nx (-92033221/5000000000) (92033221/5000000000) pt57.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1308331343/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1217410389/2000000000) := sin_encl2 _ (2867/512) (iadd (-1308331343/2000000000) (-1217410389/2000000000) (imul_py (-1578923863/2500000000) (-789126651/1250000000) pt57.2 hd9.1 (by norm_num)) (imul_px (-225961263/10000000000) (225961263/10000000000) pt57.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782916563/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7937258751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1308331343/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1217410389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (291208807/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (395220083/2500000000) := imul_nn (291208807/2000000000) (395220083/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-325728843/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-36607897/312500000) := imul_px (-325728843/2500000000) (-36607897/312500000) hp9 hs9 (by norm_num)
  have hS9 : (775039809/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1253706983/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1243718139/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-15141269/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3092753/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (3294769009563841099/102400000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (199111/262144) (215097/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (809/1024) (7993/262144) (by norm_num) hx10
  have hc10r : (3409151341/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (906847123/1250000000) := cos_encl2 _ (809/1024) (isub (3409151341/5000000000) (906847123/1250000000) (imul_nn (1758725999/2500000000) (703817567/1000000000) pt60.1 hd10.1 (by norm_num)) (imul_px (-108300657/5000000000) (108300657/5000000000) pt60.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6885905339/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1829601949/2500000000) := sin_encl2 _ (809/1024) (iadd (6885905339/10000000000) (1829601949/2500000000) (imul_nn (1775126369/2500000000) (7103807659/10000000000) pt60.2 hd10.1 (by norm_num)) (imul_px (-214600137/10000000000) (214600137/10000000000) pt60.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3409151341/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (906847123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6885905339/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1829601949/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (606241799/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (33434083/250000000) := imul_nn (606241799/5000000000) (33434083/250000000) hp10 hc10 (by norm_num)
  have hi10 : (306126307/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1349093179/10000000000) := imul_nn (306126307/2500000000) (1349093179/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (172660201/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1922388643/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-19212911/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1197680489/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2883683/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (17155741729229241553/512000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (274121/131072) (282423/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1087/512) (4151/131072) (by norm_num) hx11
  have hc11r : (-5515663537/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2486898343/5000000000) := cos_encl2 _ (1087/512) (isub (-5515663537/10000000000) (-2486898343/5000000000) (imul_py (-655755689/1250000000) (-5243414711/10000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-10784721/400000000) (10784721/400000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8343050711/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169900141/2500000000) := sin_encl2 _ (1087/512) (iadd (8343050711/10000000000) (2169900141/2500000000) (imul_nn (4254595481/5000000000) (8513460313/10000000000) pt63.2 hd11.1 (by norm_num)) (imul_nx (-166140251/10000000000) (166140251/10000000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5515663537/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2486898343/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8343050711/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2169900141/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-474018609/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-823461221/10000000000) := imul_px (-474018609/5000000000) (-823461221/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (69063727/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (298371513/2000000000) := imul_nn (69063727/500000000) (298371513/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (907262999/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (604263213/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1362061629/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1344769027/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2705183/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (35556529251803084467/1024000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467551/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (855/256) (34529/1048576) (by norm_num) hx12
  have hc12r : (-493449073/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9733953651/10000000000) := cos_encl2 _ (855/256) (isub (-493449073/500000000) (-9733953651/10000000000) (imul_py (-2451031331/2500000000) (-9798809787/10000000000) pt66.1 hd12.1 (by norm_num)) (imul_nx (-8107017/1250000000) (8107017/1250000000) pt66.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-91695761/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-822818927/5000000000) := sin_encl2 _ (855/256) (iadd (-91695761/400000000) (-822818927/5000000000) (imul_py (-1969549859/10000000000) (-98424101/500000000) pt66.2 hd12.1 (by norm_num)) (imul_nx (-161422083/5000000000) (161422083/5000000000) pt66.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-493449073/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9733953651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-91695761/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-822818927/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-198911137/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-377435619/2500000000) := imul_px (-198911137/1250000000) (-377435619/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-369628987/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-25523949/1000000000) := imul_px (-369628987/10000000000) (-25523949/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (111618451/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1511573589/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (496216321/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (608574641/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (79711/524288) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (36701860355903711091/1024000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640551/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9133/2048) (35545/1048576) (by norm_num) hx13
  have hc13r : (-1415242521/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-543162147/2500000000) := cos_encl2 _ (9133/2048) (isub (-1415242521/5000000000) (-543162147/2500000000) (imul_py (-2502285659/10000000000) (-2500847971/10000000000) pt69.1 hd13.1 (by norm_num)) (imul_nx (-328199383/10000000000) (328199383/10000000000) pt69.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9766691289/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198935231/1250000000) := sin_encl2 _ (9133/2048) (iadd (-9766691289/10000000000) (-1198935231/1250000000) (imul_py (-2420466981/2500000000) (-9676305213/10000000000) pt69.2 hd13.1 (by norm_num)) (imul_nx (-16964673/2000000000) (16964673/2000000000) pt69.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1415242521/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-543162147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9766691289/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1198935231/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-53792189/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-31734493/1000000000) := imul_px (-53792189/1250000000) (-31734493/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-148489519/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-280193323/2000000000) := imul_px (-148489519/1000000000) (-280193323/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-20710061/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1194228659/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-123115637/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1033331949/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-79304247/2500000000) (550111/100000000) hM hS13 (by norm_num)
  have e2 := imul_px (-861809459/1250000000) (7233323643/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-699298457/1250000000) (-412548409/1000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-3201520079/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (1299521787/1250000000) := iadd (-3201520079/2500000000) (1299521787/1250000000) (iadd (-360584633/500000000) (7260829193/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-144970427/500000000) (8359600613/5000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (-274478799/10000000000) (26162073/2000000000) hM hI13 (by norm_num)
  have f3 := icmul (-1930363747/1000000000) (-3642513199/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1518234709/1000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (7259463499/2000000000) := isub (1518234709/1000000000) (7259463499/2000000000) (isub (-606043781/2000000000) (679747201/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (47/64) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (15/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (9917029/1250000000) (57154201/5000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-1039426633/500000000) (-978829653/500000000) hT hi13 (by norm_num)
  have hY := iadd (-5177299107/2500000000) (-9731142329/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-376545323/625000000) (-2217230763/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (350241653/10000000000) (78885057/2000000000) hM hi13 (by norm_num)
  have hYI := isub (-6419150453/10000000000) (-4784703179/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-51/256) (-47/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-50227/256) (-390892015457/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2046918869/312500000) (7) hT h2s (by norm_num)
  have g1 := imul_nx (62023799641/10000000000) (42215941827/5000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-1039426633/1000000000) (-9176527997/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (51629533311/10000000000) (75255355657/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-376545323/1250000000) (-25983173/125000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (136906665931/5000000000) (72833819051/2500000000) hw hi13 (by norm_num)
  have hZI := isub (-73586909697/2500000000) (-137945992851/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-2743979441/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (21233178637/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (392196371/250000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (37738354353/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_zero
  have hdI : (392196371/250000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (47/64) (3/4) (14) (79711/524288) (0) (392196371/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (869/64) ≤ t) (h4 : t ≤ (6979/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (869/64) ≤ t ∧ t ≤ (6979/512) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp82 rp83 h1 h2
  have hx2r : (301172449952891583/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2418737086567030243/256000000000000000) := imul_nn (301172449952891583/32000000000000000) (2418737086567030243/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (820105/262144) (829815/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6445/2048) (4855/262144) (by norm_num) hx2
  have hc2r : (-1000085167/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998571947/5000000000) := cos_encl2 _ (6445/2048) (isub (-1000085167/1000000000) (-4998571947/5000000000) (imul_py (-9999855279/10000000000) (-1999628057/2000000000) pt81.1 hd2.1 (by norm_num)) (imul_nx (-996391/10000000000) (996391/10000000000) pt81.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-746877/31250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (32852583/2500000000) := sin_encl2 _ (6445/2048) (iadd (-746877/31250000) (32852583/2500000000) (imul_py (-6724971/1250000000) (-2689527/500000000) pt81.2 hd2.1 (by norm_num)) (imul_nx (-23150109/1250000000) (23150109/1250000000) pt81.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1000085167/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998571947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-746877/31250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (32852583/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-297327179/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2846157731/5000000000) := imul_px (-297327179/500000000) (-2846157731/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-142110669/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4883567/625000000) := imul_px (-142110669/10000000000) (4883567/625000000) hp2 hs2 (by norm_num)
  have hS2 : (202672821/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2153842269/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-142110669/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4883567/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp85 rp86 h1 h2
  have hx3r : (477347039425888841/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7667215162620944021/512000000000000000) := imul_nn (477347039425888841/32000000000000000) (7667215162620944021/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2464911/1048576) (2526065/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2437/1024) (30577/1048576) (by norm_num) hx3
  have hc3r : (-74378241/100000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7032239257/10000000000) := cos_encl2 _ (2437/1024) (isub (-74378241/100000000) (-7032239257/10000000000) (imul_py (-904571257/1250000000) (-7233493301/10000000000) pt84.1 hd3.1 (by norm_num)) (imul_px (-50313511/2500000000) (50313511/2500000000) pt84.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (417977599/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3556309959/5000000000) := sin_encl2 _ (2437/1024) (iadd (417977599/625000000) (3556309959/5000000000) (imul_nn (6898663583/10000000000) (6901597919/10000000000) pt84.2 hd3.1 (by norm_num)) (imul_nx (-211021999/10000000000) (211021999/10000000000) pt84.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74378241/100000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7032239257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (417977599/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3556309959/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-815727547/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2880264919/10000000000) := imul_px (-815727547/2500000000) (-2880264919/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2739124587/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3120245879/10000000000) := imul_nn (2739124587/10000000000) (3120245879/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (98818279/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1427419619/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1298506959/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3198382951/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp88 rp89 h1 h2
  have hx4r : (602344899906187251/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (483747417313096181/25600000000000000) := imul_nn (602344899906187251/32000000000000000) (483747417313096181/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6560833/1048576) (6637503/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12889/2048) (38335/1048576) (by norm_num) hx4
  have hc4r : (9989034789/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003227649/10000000000) := cos_encl2 _ (12889/2048) (isub (9989034789/10000000000) (10003227649/10000000000) (imul_nn (4996394987/5000000000) (624967029/625000000) pt87.1 hd4.1 (by norm_num)) (imul_px (-751037/2000000000) (751037/2000000000) pt87.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-262924973/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (234143599/5000000000) := sin_encl2 _ (12889/2048) (iadd (-262924973/10000000000) (234143599/5000000000) (imul_nn (10264679/1000000000) (20543087/2000000000) pt87.2 hd4.1 (by norm_num)) (imul_px (-365571763/10000000000) (365571763/10000000000) pt87.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9989034789/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10003227649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-262924973/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (234143599/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (809635617/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3536676483/10000000000) := imul_nn (809635617/2500000000) (3536676483/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-46479027/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (82782297/5000000000) := imul_px (-46479027/5000000000) (82782297/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (40290887/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2482048051/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (313006983/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (672789509/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp91 rp92 h1 h2
  have hx5r : (1398601545904422123/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1123226719088379521/51200000000000000) := imul_nn (1398601545904422123/64000000000000000) (1123226719088379521/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (98413/32768) (101203/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (3119/1024) (1395/32768) (by norm_num) hx5
  have hc5r : (-999492483/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396182031/400000000) := cos_encl2 _ (3119/1024) (isub (-999492483/1000000000) (-396182031/400000000) (imul_py (-622140501/625000000) (-9945227589/10000000000) pt90.1 hd5.1 (by norm_num)) (imul_px (-20338407/5000000000) (20338407/5000000000) pt90.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (265422003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1379254777/10000000000) := sin_encl2 _ (3119/1024) (iadd (265422003/5000000000) (1379254777/10000000000) (imul_nn (954616467/10000000000) (238870579/2500000000) pt90.2 hd5.1 (by norm_num)) (imul_nx (-423772461/10000000000) (423772461/10000000000) pt90.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-999492483/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-396182031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (265422003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1379254777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-373647623/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-535736671/2000000000) := imul_px (-373647623/1250000000) (-535736671/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (17945829/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (412493563/10000000000) := imul_nn (17945829/1250000000) (412493563/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (259976929/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2285412747/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (82738203/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (944110277/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp94 rp95 h1 h2
  have hx6r : (1557038978758368149/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2500937867149761431/102400000000000000) := imul_nn (1557038978758368149/64000000000000000) (2500937867149761431/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (89769/16384) (91319/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (5659/1024) (775/16384) (by norm_num) hx6
  have hc6r : (6937327719/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7595026753/10000000000) := cos_encl2 _ (5659/1024) (isub (6937327719/10000000000) (7595026753/10000000000) (imul_nn (3631055219/5000000000) (3635122017/5000000000) pt93.1 hd6.1 (by norm_num)) (imul_nx (-324782719/10000000000) (324782719/10000000000) pt93.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-288400603/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6514535851/10000000000) := sin_encl2 _ (5659/1024) (iadd (-288400603/400000000) (-6514535851/10000000000) (imul_py (-3433058101/5000000000) (-1714608681/2500000000) pt93.2 hd6.1 (by norm_num)) (imul_px (-343898873/10000000000) (343898873/10000000000) pt93.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6937327719/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7595026753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-288400603/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6514535851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1617871753/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (990572131/5000000000) := imul_nn (1617871753/10000000000) (990572131/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-940357451/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1519271391/10000000000) := imul_px (-940357451/5000000000) (-1519271391/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2657779469/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4266557009/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (383453797/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2257169717/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp97 rp98 h1 h2
  have hx7r : (1690995919528255351/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3395126732565811929/128000000000000000) := imul_nn (1690995919528255351/64000000000000000) (3395126732565811929/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1351585/1048576) (1459295/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2745/2048) (53855/1048576) (by norm_num) hx7
  have hc7r : (1781260937/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (348039699/1250000000) := cos_encl2 _ (2745/2048) (isub (1781260937/10000000000) (348039699/1250000000) (imul_nn (2281282849/10000000000) (892303/3906250) pt96.1 hd7.1 (by norm_num)) (imul_px (-62502739/1250000000) (62502739/1250000000) pt96.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9605442091/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1231615767/1250000000) := sin_encl2 _ (2745/2048) (iadd (9605442091/10000000000) (1231615767/1250000000) (imul_nn (1944552763/2000000000) (2433901103/2500000000) pt96.2 hd7.1 (by norm_num)) (imul_px (-29330431/2500000000) (29330431/2500000000) pt96.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1781260937/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (348039699/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9605442091/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1231615767/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (366509387/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (646986953/10000000000) := imul_nn (366509387/10000000000) (646986953/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (988200163/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (457901403/2000000000) := imul_nn (988200163/5000000000) (457901403/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (378036107/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2456771981/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (34291349/125000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1136669183/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp100 rp101 h1 h2
  have hx8r : (1807034699718964969/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14512422519389793733/512000000000000000) := imul_nn (1807034699718964969/64000000000000000) (14512422519389793733/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (25413/8192) (26315/8192) hx8r (by norm_num)
  have hd8 := dtrig _ (3233/1024) (451/8192) (by norm_num) hx8
  have hc8r : (-10007384627/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-311719329/312500000) := cos_encl2 _ (3233/1024) (isub (-10007384627/10000000000) (-311719329/312500000) (imul_py (-999877793/1000000000) (-399345009/400000000) pt99.1 hd8.1 (by norm_num)) (imul_nx (-8606697/10000000000) (8606697/10000000000) pt99.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-706802551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (197187013/5000000000) := sin_encl2 _ (3233/1024) (iadd (-706802551/10000000000) (197187013/5000000000) (imul_py (-156332721/10000000000) (-39023951/2500000000) pt99.2 hd8.1 (by norm_num)) (imul_nx (-55046983/1000000000) (55046983/1000000000) pt99.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10007384627/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-311719329/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-706802551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (197187013/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2103795137/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1841419293/10000000000) := imul_px (-2103795137/10000000000) (-1841419293/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-148587051/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (82906993/10000000000) := imul_px (-148587051/10000000000) (82906993/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (920493719/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3072124669/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2594720869/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (185183349/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp103 rp104 h1 h2
  have hx9r : (477347039426090449/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15334430325235697669/512000000000000000) := imul_nn (477347039426090449/16000000000000000) (15334430325235697669/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2464799/524288) (2525665/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (9747/2048) (30433/524288) (by norm_num) hx9
  have hc9r : (-111903237/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (262134323/2500000000) := cos_encl2 _ (9747/2048) (isub (-111903237/10000000000) (262134323/2500000000) (imul_nn (46792221/1000000000) (93742369/2000000000) pt102.1 hd9.1 (by norm_num)) (imul_nx (-579825447/10000000000) (579825447/10000000000) pt102.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-10016216429/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9944974039/10000000000) := sin_encl2 _ (9747/2048) (iadd (-10016216429/10000000000) (-9944974039/10000000000) (imul_py (-9989009421/10000000000) (-9972181047/10000000000) pt102.2 hd9.1 (by norm_num)) (imul_px (-850219/312500000) (850219/312500000) pt102.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-111903237/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (262134323/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-10016216429/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9944974039/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-5383951/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (201791239/10000000000) := imul_px (-5383951/2500000000) (201791239/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1927623109/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-834163451/5000000000) := imul_px (-1927623109/10000000000) (-834163451/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (179791583/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (818478977/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (4169361/62500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2961256823/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-818478977/10000000000) (-168554609/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (2264484193/2500000000) (630694927/156250000) hT hI9 (by norm_num)
  have e3 := icmul (-48455559/2500000000) (1816121151/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (8045635559/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (4201204187/1000000000) := iadd (8045635559/10000000000) (4201204187/1000000000) (iadd (1647891559/2000000000) (40195920719/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12206162939/10000000000) (11156571837/2500000000) hT hS9 (by norm_num)
  have f2 := imul_py (-370157103/5000000000) (-12508083/1000000000) hM hI9 (by norm_num)
  have f3 := icmul (-17348607981/10000000000) (-7507471059/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (27346185887/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (12543041907/2000000000) := isub (27346185887/10000000000) (12543041907/2000000000) (isub (12331243769/10000000000) (22683300777/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-5044781/1000000000) (5383951/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-26275159527/10000000000) (-1415796951/625000000) hT hi9 (by norm_num)
  have hY := iadd (-26325607337/10000000000) (-4529473453/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-73387879/2500000000) (1375294001/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (156405647/5000000000) (240952889/5000000000) hM hi9 (by norm_num)
  have hYI := isub (-387728647/5000000000) (609444177/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1860034523011/10000000000) (-461265258789/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (869/128) (42596435547/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-37533867099/10000000000) (4005733893/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-3284394941/2000000000) (-1415796951/1250000000) hwi hi9 (by norm_num)
  have hZ := iadd (-13488960451/2500000000) (-1464128343/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-91734849/5000000000) (859558751/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (153908248039/5000000000) (35854455301/1000000000) hw hi9 (by norm_num)
  have hZI := isub (-89682005677/2500000000) (-19131086161/625000000) g3 g4 (by norm_num)
  have hPR2 : (18869728063/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (2755353091/500000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (22805741767/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (15067175799/2500000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18869728063/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (22805741767/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (3/4) (13/16) (6979/512) (3228779/16777216) (18869728063/10000000000) (22805741767/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (6979/512) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6979/512) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp82 rp83 h1 h2
  have hx2r : (2418737086560679353/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (2418737086560679353/256000000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (414797/131072) (419635/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6519/2048) (2419/131072) (by norm_num) hx2
  have hc2r : (-9999043869/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4991011953/5000000000) := cos_encl2 _ (6519/2048) (isub (-9999043869/10000000000) (-4991011953/5000000000) (imul_py (-9991384669/10000000000) (-4994841553/5000000000) pt105.1 hd2.1 (by norm_num)) (imul_nx (-4787/6250000) (4787/6250000) pt105.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-74925623/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-230542197/10000000000) := sin_encl2 _ (6519/2048) (iadd (-74925623/1250000000) (-230542197/10000000000) (imul_py (-41500893/1000000000) (-414938251/10000000000) pt105.2 hd2.1 (by norm_num)) (imul_nx (-92198027/5000000000) (92198027/5000000000) pt105.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9999043869/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4991011953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-74925623/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-230542197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1189093731/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5683706229/10000000000) := imul_px (-1189093731/2000000000) (-5683706229/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-22275527/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-131269383/10000000000) := imul_px (-22275527/625000000) (-131269383/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (810906269/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4316293771/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-22275527/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-131269383/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp85 rp86 h1 h2
  have hx3r : (3833607581304117631/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (3833607581304117631/256000000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1262697/524288) (1293207/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (39/16) (15255/524288) (by norm_num) hx3
  have hc3r : (-7810346979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7430411171/10000000000) := cos_encl2 _ (39/16) (isub (-7810346979/10000000000) (-7430411171/10000000000) (imul_py (-3810996147/5000000000) (-238086433/312500000) pt106.1 hd3.1 (by norm_num)) (imul_px (-37670937/2000000000) (37670937/2000000000) pt106.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1249782169/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6695199261/10000000000) := sin_encl2 _ (39/16) (iadd (1249782169/2000000000) (6695199261/10000000000) (imul_nn (1617671233/2500000000) (3236712587/5000000000) pt106.2 hd3.1 (by norm_num)) (imul_nx (-221774087/10000000000) (221774087/10000000000) pt106.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7810346979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7430411171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1249782169/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6695199261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-428291601/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3043348193/10000000000) := imul_px (-428291601/1250000000) (-3043348193/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (639857307/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1468563493/5000000000) := imul_nn (639857307/2500000000) (1468563493/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (628198537/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (636472789/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (550755199/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2805857603/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp88 rp89 h1 h2
  have hx4r : (4837474173124603941/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (4837474173124603941/256000000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (12275/262144) (31501/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (171/2048) (9613/262144) (by norm_num) hx4
  have hc4r : (124098487/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999149057/2000000000) := cos_encl2 _ (171/2048) (isub (124098487/125000000) (1999149057/2000000000) (imul_nn (4979230993/5000000000) (9965162259/10000000000) pt107.1 hd4.1 (by norm_num)) (imul_px (-15291513/5000000000) (15291513/5000000000) pt107.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (468001031/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1199420433/10000000000) := sin_encl2 _ (171/2048) (iadd (468001031/10000000000) (1199420433/10000000000) (imul_nn (208357589/2500000000) (208497777/2500000000) pt107.2 hd4.1 (by norm_num)) (imul_px (-14617173/400000000) (14617173/400000000) pt107.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (124098487/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1999149057/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (468001031/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1199420433/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (201169697/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3534031067/10000000000) := imul_nn (201169697/625000000) (3534031067/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (151730497/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (424059333/10000000000) := imul_nn (151730497/10000000000) (424059333/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3846913689/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (961395329/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2354751293/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (403739617/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp91 rp92 h1 h2
  have hx5r : (11232267190871072493/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (11232267190871072493/512000000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3238397/1048576) (3327491/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1603/512) (44547/1048576) (by norm_num) hx5
  have hc5r : (-10003983757/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399433623/400000000) := cos_encl2 _ (1603/512) (isub (-10003983757/10000000000) (-399433623/400000000) (imul_py (-999942399/1000000000) (-4995200171/5000000000) pt108.1 hd5.1 (by norm_num)) (imul_px (-4559767/10000000000) (4559767/10000000000) pt108.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3969687/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (532139553/10000000000) := sin_encl2 _ (1603/512) (iadd (-3969687/125000000) (532139553/10000000000) (imul_nn (107233867/10000000000) (53665363/5000000000) pt108.2 hd5.1 (by norm_num)) (imul_nx (-424808827/10000000000) (424808827/10000000000) pt108.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10003983757/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-399433623/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3969687/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (532139553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2991890237/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1350334081/5000000000) := imul_px (-2991890237/10000000000) (-1350334081/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-47488553/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (79573457/5000000000) := imul_px (-47488553/5000000000) (79573457/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (213755863/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2106308483/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2259774187/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (67781277/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp94 rp95 h1 h2
  have hx6r : (12504689335736077459/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (12504689335736077459/512000000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5844409/1048576) (5943879/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1439/256) (49735/1048576) (by norm_num) hx6
  have hc6r : (948327387/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1635734367/2000000000) := cos_encl2 _ (1439/256) (isub (948327387/1250000000) (1635734367/2000000000) (imul_nn (315128383/400000000) (1971770339/2500000000) pt109.1 hd6.1 (by norm_num)) (imul_nx (-291590479/10000000000) (291590479/10000000000) pt109.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6521770331/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5766670929/10000000000) := sin_encl2 _ (1439/256) (iadd (-6521770331/10000000000) (-5766670929/10000000000) (imul_py (-6147678237/10000000000) (-6140763023/10000000000) pt109.2 hd6.1 (by norm_num)) (imul_px (-187046047/5000000000) (187046047/5000000000) pt109.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (948327387/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1635734367/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6521770331/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5766670929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (884647319/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1066693331/5000000000) := imul_nn (884647319/5000000000) (1066693331/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-850593967/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-16810749/125000000) := imul_px (-850593967/5000000000) (-16810749/125000000) hp6 hs6 (by norm_num)
  have hS6 : (262431809/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (847939029/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (558586253/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (204420393/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp97 rp98 h1 h2
  have hx7r : (13580506930250511041/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (13580506930250511041/512000000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (91189/65536) (97931/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2955/2048) (3371/65536) (by norm_num) hx7
  have hc7r : (15278153/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1785936741/10000000000) := cos_encl2 _ (2955/2048) (isub (15278153/200000000) (1785936741/10000000000) (imul_nn (637039169/5000000000) (1275766053/10000000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-7971417/156250000) (7971417/156250000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1229943027/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983909261/10000000000) := sin_encl2 _ (2955/2048) (iadd (1229943027/1250000000) (9983909261/10000000000) (imul_nn (9905166277/10000000000) (12397859/12500000) pt110.2 hd7.1 (by norm_num)) (imul_px (-65622061/10000000000) (65622061/10000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (15278153/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1785936741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1229943027/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9983909261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (15718041/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (414994961/10000000000) := imul_nn (15718041/1000000000) (414994961/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2024568803/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (579985833/2500000000) := imul_nn (2024568803/10000000000) (579985833/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (5562997/20000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2327345053/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (161447191/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2182073631/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp100 rp101 h1 h2
  have hx8r : (14512422519377050079/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (14512422519377050079/512000000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3367717/1048576) (3482843/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3345/1024) (57563/1048576) (by norm_num) hx8
  have hc8r : (-4995206151/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-245964209/250000000) := cos_encl2 _ (3345/1024) (isub (-4995206151/5000000000) (-245964209/250000000) (imul_py (-1984393113/2000000000) (-9907015097/10000000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-68446737/10000000000) (68446737/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1791515469/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-700277247/10000000000) := sin_encl2 _ (3345/1024) (iadd (-1791515469/10000000000) (-700277247/10000000000) (imul_py (-77927233/625000000) (-311239247/2500000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-544679741/10000000000) (544679741/10000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4995206151/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-245964209/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1791515469/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-700277247/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1050113571/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-181623017/1000000000) := imul_px (-1050113571/5000000000) (-181623017/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-188310017/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-129273347/10000000000) := imul_px (-188310017/5000000000) (-129273347/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (340635679/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (88701873/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1103267511/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (846974783/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp103 rp104 h1 h2
  have hx9r : (3833607581305736759/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (3833607581305736759/128000000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5051321/1048576) (5173319/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9985/2048) (60999/1048576) (by norm_num) hx9
  have hc9r : (261753123/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2197783009/10000000000) := cos_encl2 _ (9985/2048) (isub (261753123/2500000000) (2197783009/10000000000) (imul_nn (1621023991/10000000000) (162377151/1000000000) pt112.1 hd9.1 (by norm_num)) (imul_nx (-574011499/10000000000) (574011499/10000000000) pt112.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9961747629/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4878065843/5000000000) := sin_encl2 _ (9985/2048) (iadd (-9961747629/10000000000) (-4878065843/5000000000) (imul_py (-9867287677/10000000000) (-4925295819/5000000000) pt112.2 hd9.1 (by norm_num)) (imul_px (-5903747/625000000) (5903747/625000000) pt112.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (261753123/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2197783009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9961747629/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4878065843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (175642399/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (105740959/2500000000) := imul_nn (175642399/10000000000) (105740959/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1917140577/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-818323753/5000000000) := imul_px (-1917140577/10000000000) (-818323753/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (856913757/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (815355943/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (57878889/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2598226409/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp114 rp115 h1 h2
  have hx10r : (1606974136399891469/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4032977790380633907/128000000000000000) := imul_nn (1606974136399891469/51200000000000000) (4032977790380633907/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6556773/1048576) (6684571/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12931/2048) (63899/1048576) (by norm_num) hx10
  have hc10r : (995795083/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2002803441/2000000000) := cos_encl2 _ (12931/2048) (isub (995795083/1000000000) (2002803441/2000000000) (imul_nn (124708807/125000000) (399810539/400000000) pt113.1 hd10.1 (by norm_num)) (imul_px (-1875373/1000000000) (1875373/1000000000) pt113.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-150962181/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (916846483/10000000000) := sin_encl2 _ (12931/2048) (iadd (-150962181/5000000000) (916846483/10000000000) (imul_nn (38396919/1250000000) (307746769/10000000000) pt113.2 hd10.1 (by norm_num)) (imul_px (-304549857/5000000000) (304549857/5000000000) pt113.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (995795083/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2002803441/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-150962181/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (916846483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (306689897/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (445193347/2500000000) := imul_nn (306689897/2000000000) (445193347/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-13422657/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (40760261/2500000000) := imul_px (-13422657/2500000000) (40760261/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1195181621/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (126054929/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (235703817/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2761267453/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-126054929/1000000000) (-448193107/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (3212845583/10000000000) (18892031031/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (306689897/200000000) (445193347/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (17286791143/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (11028720567/2000000000) := iadd (17286791143/10000000000) (11028720567/2000000000) (iadd (1952296293/10000000000) (7467173791/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16291352603/5000000000) (13799075509/2000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-10786201/156250000) (-8838893/2000000000) hM hI10 (by norm_num)
  have f3 := icmul (-13422657/250000000) (40760261/250000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (30996489231/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (70222600689/10000000000) := isub (30996489231/10000000000) (70222600689/10000000000) (isub (32626899671/10000000000) (69685694409/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-445193347/10000000000) (-143760889/5000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-367340371/5000000000) (2230987411/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-1179874089/10000000000) (1943465633/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1306389643/625000000) (24367379603/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (-40760261/10000000000) (13422657/10000000000) hM hi10 (by norm_num)
  have hYI := isub (20888811631/10000000000) (3051017483/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1874438629151/10000000000) (-185940952301/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6979/1024) (42761230469/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-41724380353/1250000000) (-142565528773/5000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-57396933/1250000000) (348591783/2500000000) hwi hi10 (by norm_num)
  have hZ := iadd (-20890888643/625000000) (-141868345207/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1306389643/1250000000) (3807403063/2500000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (-15280521551/5000000000) (2012795743/2000000000) hw hi10 (by norm_num)
  have hZI := isub (387138429/10000000000) (22895327677/5000000000) g3 g4 (by norm_num)
  have hPR2 : (6764803253/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (2668453373/500000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4698911363/2500000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (60159783669/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6764803253/5000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4698911363/2500000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (3/4) (13/16) (3503/256) (745865/4194304) (6764803253/5000000000) (4698911363/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (869/64) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (869/64) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp117 rp118 h1 h2
  have hx2r : (301172449952891583/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (301172449952891583/32000000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (820105/262144) (839287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3241/1024) (9591/262144) (by norm_num) hx2
  have hc2r : (-1250728619/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9981982843/10000000000) := cos_encl2 _ (3241/1024) (isub (-1250728619/1250000000) (-9981982843/10000000000) (imul_py (-78103527/78125000) (-9990560339/10000000000) pt116.1 hd2.1 (by norm_num)) (imul_nx (-1072187/1250000000) (1072187/1250000000) pt116.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-600209663/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1643517/125000000) := sin_encl2 _ (3241/1024) (iadd (-600209663/10000000000) (1643517/125000000) (imul_py (-14652663/625000000) (-46857139/2000000000) pt116.2 hd2.1 (by norm_num)) (imul_nx (-73153411/2000000000) (73153411/2000000000) pt116.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1250728619/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9981982843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-600209663/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1643517/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2848631833/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5442713019/10000000000) := imul_px (-2848631833/5000000000) (-5442713019/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-341756063/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1871619/250000000) := imul_px (-341756063/10000000000) (1871619/250000000) hp2 hs2 (by norm_num)
  have hS2 : (2151368167/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4557286981/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-341756063/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1871619/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp120 rp121 h1 h2
  have hx3r : (477347039425888841/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (477347039425888841/32000000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2464911/1048576) (2586481/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4933/2048) (60785/1048576) (by norm_num) hx3
  have hc3r : (-7820195059/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-281281893/400000000) := cos_encl2 _ (4933/2048) (isub (-7820195059/10000000000) (-281281893/400000000) (imul_py (-232261411/312500000) (-463742327/625000000) pt119.1 hd3.1 (by norm_num)) (imul_px (-387829907/10000000000) (387829907/10000000000) pt119.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6248199061/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121135077/10000000000) := sin_encl2 _ (4933/2048) (iadd (6248199061/10000000000) (7121135077/10000000000) (imul_nn (6679046531/10000000000) (6690287607/10000000000) pt119.2 hd3.1 (by norm_num)) (imul_nx (-43084747/1000000000) (43084747/1000000000) pt119.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7820195059/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-281281893/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6248199061/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7121135077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3202998229/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1344530089/5000000000) := imul_px (-3202998229/10000000000) (-1344530089/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1194658007/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2916676997/10000000000) := imul_nn (1194658007/5000000000) (2916676997/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (219947621/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1868226803/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2047559951/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2991541757/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp123 rp124 h1 h2
  have hx4r : (602344899906187251/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (602344899906187251/32000000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6560841/1048576) (6714295/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3241/512) (76727/1048576) (by norm_num) hx4
  have hc4r : (992796553/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10023307439/10000000000) := cos_encl2 _ (3241/512) (isub (992796553/1000000000) (10023307439/10000000000) (imul_nn (2490566409/2500000000) (9989007333/10000000000) pt122.1 hd4.1 (by norm_num)) (imul_px (-17150053/5000000000) (17150053/5000000000) pt122.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-263419907/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (149959709/1250000000) := sin_encl2 _ (3241/512) (iadd (-263419907/10000000000) (149959709/1250000000) (imul_nn (18700057/400000000) (23437817/500000000) pt122.2 hd4.1 (by norm_num)) (imul_px (-182730333/2500000000) (182730333/2500000000) pt122.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (992796553/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10023307439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-263419907/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (149959709/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2951600533/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (406207123/1250000000) := imul_nn (2951600533/10000000000) (406207123/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-85403381/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (97236889/2500000000) := imul_px (-85403381/10000000000) (97236889/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2025669319/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5117883787/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (196215657/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3380489313/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp126 rp127 h1 h2
  have hx5r : (1398601545904422123/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (1398601545904422123/64000000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3149309/1048576) (3327491/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6325/2048) (89091/1048576) (by norm_num) hx5
  have hc5r : (-5015517957/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1980922119/2000000000) := cos_encl2 _ (6325/2048) (isub (-5015517957/5000000000) (-1980922119/2000000000) (imul_py (-9985844827/10000000000) (-4974900841/5000000000) pt125.1 hd5.1 (by norm_num)) (imul_px (-45191087/10000000000) (45191087/10000000000) pt125.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-159234373/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (55212867/400000000) := sin_encl2 _ (6325/2048) (iadd (-159234373/5000000000) (55212867/400000000) (imul_nn (264983281/5000000000) (531886367/10000000000) pt125.2 hd5.1 (by norm_num)) (imul_nx (-212108827/2500000000) (212108827/2500000000) pt125.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-5015517957/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1980922119/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-159234373/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (55212867/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2712894221/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1211179191/5000000000) := imul_px (-2712894221/10000000000) (-1211179191/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-86129891/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (186654037/5000000000) := imul_px (-86129891/10000000000) (186654037/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1338444417/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (539105081/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1876026679/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3753797387/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp129 rp130 h1 h2
  have hx6r : (1557038978758368149/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (1557038978758368149/64000000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1436333/262144) (1485907/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11415/2048) (24787/262144) (by norm_num) hx6
  have hc6r : (433581523/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (164062419/200000000) := cos_encl2 _ (11415/2048) (isub (433581523/625000000) (164062419/200000000) (imul_nn (7553254137/10000000000) (7587171181/10000000000) pt128.1 hd6.1 (by norm_num)) (imul_nx (-615949769/10000000000) (615949769/10000000000) pt128.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3615803333/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-720959711/1250000000) := sin_encl2 _ (11415/2048) (iadd (-3615803333/5000000000) (-720959711/1250000000) (imul_py (-1302840489/2000000000) (-6485081909/10000000000) pt128.2 hd6.1 (by norm_num)) (imul_px (-717404221/10000000000) (717404221/10000000000) pt128.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (433581523/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (164062419/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3615803333/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-720959711/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1446465367/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1913073041/10000000000) := imul_nn (1446465367/10000000000) (1913073041/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1686503447/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1202591897/10000000000) := imul_px (-1686503447/10000000000) (-1202591897/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (348113723/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2304299223/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5922601/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (255120549/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp132 rp133 h1 h2
  have hx7r : (1690995919528255351/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (1690995919528255351/64000000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (84469/65536) (97931/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (1425/1024) (6731/65536) (by norm_num) hx7
  have hc7r : (381174421/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1396498039/5000000000) := cos_encl2 _ (1425/1024) (isub (381174421/5000000000) (1396498039/5000000000) (imul_nn (886486013/5000000000) (891186447/5000000000) pt131.1 hd7.1 (by norm_num)) (imul_px (-63163949/625000000) (63163949/625000000) pt131.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1920982869/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (125286717/125000000) := sin_encl2 _ (1425/1024) (iadd (1920982869/2000000000) (125286717/125000000) (imul_nn (2446994089/2500000000) (9839875349/10000000000) pt131.2 hd7.1 (by norm_num)) (imul_px (-183062011/10000000000) (183062011/10000000000) pt131.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (381174421/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1396498039/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1920982869/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (125286717/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (5555877/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (574683217/10000000000) := imul_nn (5555877/400000000) (574683217/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (218747147/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (206230647/1000000000) := imul_nn (218747147/1250000000) (206230647/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (2923806709/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5183281663/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (242437551/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (115337799/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp135 rp136 h1 h2
  have hx8r : (1807034699718964969/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (1807034699718964969/64000000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (25413/8192) (27211/8192) hx8r (by norm_num)
  have hd8 := dtrig _ (3289/1024) (899/8192) (by norm_num) hx8
  have hc8r : (-10052392663/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1229763733/1250000000) := cos_encl2 _ (3289/1024) (isub (-10052392663/10000000000) (-1229763733/1250000000) (imul_py (-1995056937/2000000000) (-4957608921/5000000000) pt134.1 hd8.1 (by norm_num)) (imul_nx (-38553989/5000000000) (38553989/5000000000) pt134.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-449333619/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (396296129/10000000000) := sin_encl2 _ (3289/1024) (iadd (-449333619/2500000000) (396296129/10000000000) (imul_py (-140526931/2000000000) (-174600923/2500000000) pt134.2 hd8.1 (by norm_num)) (imul_nx (-1094699821/10000000000) (1094699821/10000000000) pt134.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10052392663/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1229763733/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-449333619/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (396296129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-371141159/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-99675293/625000000) := imul_px (-371141159/2000000000) (-99675293/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-331794043/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (73157611/10000000000) := imul_px (-331794043/10000000000) (73157611/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (534050457/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (143539079/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (321541273/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4686669571/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp138 rp139 h1 h2
  have hx9r : (477347039426090449/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (477347039426090449/16000000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4929823/1048576) (5172961/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4933/1024) (121569/1048576) (by norm_num) hx9
  have hc9r : (-56010473/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2200998259/10000000000) := cos_encl2 _ (4933/1024) (isub (-56010473/5000000000) (2200998259/10000000000) (imul_nn (1040966963/10000000000) (20960207/200000000) pt137.1 hd9.1 (by norm_num)) (imul_nx (-1152987909/10000000000) (1152987909/10000000000) pt137.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-10066435513/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2439147889/2500000000) := sin_encl2 _ (4933/1024) (iadd (-10066435513/10000000000) (-2439147889/2500000000) (imul_py (-2486233023/2500000000) (-9878094977/10000000000) pt137.2 hd9.1 (by norm_num)) (imul_px (-121503421/10000000000) (121503421/10000000000) pt137.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-56010473/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2200998259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-10066435513/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2439147889/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-3758439/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (184615421/5000000000) := imul_px (-3758439/2000000000) (184615421/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-211088221/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-713354559/5000000000) := imul_px (-211088221/1250000000) (-713354559/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1049308719/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3957707817/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-80999403/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3259960453/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-92758777/1250000000) (-131163589/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-44334517/400000000) (557599681/125000000) hT hI9 (by norm_num)
  have e3 := icmul (-33825951/2000000000) (1661538789/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-126222681/625000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (47799888469/10000000000) := iadd (-126222681/625000000) (47799888469/10000000000) (iadd (-1850433141/10000000000) (44476810891/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (284952899/200000000) (1083113319/200000000) hT hS9 (by norm_num)
  have f2 := imul_nx (-122248517/2000000000) (15187389/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-1899793989/1250000000) (-6420191031/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (27072839623/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (69965260447/10000000000) := isub (27072839623/10000000000) (69965260447/10000000000) (isub (14232457561/10000000000) (10953381707/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-69230783/10000000000) (3523537/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-23107563693/10000000000) (-9686017371/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-5794198619/2500000000) (-3873702241/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-257144763/10000000000) (2526202421/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (178338639/10000000000) (79158083/2500000000) hM hi9 (by norm_num)
  have hYI := isub (-114755419/2000000000) (4874066203/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1874048004151/10000000000) (-461167602539/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (4345/512) (10509/1024) hT h2s (by norm_num)
  have g1 := imul_nx (-69195632253/10000000000) (1760873777/5000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-1733067277/1000000000) (-6053760857/5000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-86526305023/10000000000) (-107322177/125000000) g1 g2 (by norm_num)
  have g3 := imul_px (-48214643/2500000000) (236831477/625000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (263180809387/10000000000) (79117891853/2500000000) hw hi9 (by norm_num)
  have hZI := isub (-618485207/19531250) (-51878301151/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1372704643/2000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (59308787799/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10851864251/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (33925187897/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1372704643/2000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10851864251/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (13/16) (7/8) (3503/256) (175905/1048576) (1372704643/2000000000) (10851864251/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (1214047286749113021/128000000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (209803/65536) (212213/65536) hx2r (by norm_num)
  have hd2 := dtrig _ (3297/1024) (1205/65536) (by norm_num) hx2
  have hc2r : (-9983842733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953454019/10000000000) := cos_encl2 _ (3297/1024) (isub (-9983842733/10000000000) (-9953454019/10000000000) (imul_py (-2492372747/2500000000) (-2491951441/2500000000) pt140.1 hd2.1 (by norm_num)) (imul_nx (-2870349/2000000000) (2870349/2000000000) pt140.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1882523/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119420989/2000000000) := sin_encl2 _ (3297/1024) (iadd (-1882523/19531250) (-119420989/2000000000) (imul_py (-195136083/2500000000) (-780412389/10000000000) pt140.2 hd2.1 (by norm_num)) (imul_nx (-45826861/2500000000) (45826861/2500000000) pt140.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9983842733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953454019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1882523/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-119420989/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5936430003/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2895769679/5000000000) := imul_px (-5936430003/10000000000) (-2895769679/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-573109849/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-347432839/10000000000) := imul_px (-573109849/10000000000) (-347432839/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4063569997/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2104230321/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-573109849/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-347432839/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (1924219423600562267/128000000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586409/1048576) (2647255/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5111/2048) (30423/1048576) (by norm_num) hx3
  have hc3r : (-4079858571/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1561407931/2000000000) := cos_encl2 _ (5111/2048) (isub (-4079858571/5000000000) (-1561407931/2000000000) (imul_py (-7985058837/10000000000) (-199542449/250000000) pt143.1 hd3.1 (by norm_num)) (imul_px (-34931661/2000000000) (34931661/2000000000) pt143.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (90400949/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (312577281/500000000) := sin_encl2 _ (5111/2048) (iadd (90400949/156250000) (312577281/500000000) (imul_nn (6017336309/10000000000) (6019870047/10000000000) pt143.2 hd3.1 (by norm_num)) (imul_nx (-231675573/10000000000) (231675573/10000000000) pt143.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4079858571/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1561407931/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (90400949/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (312577281/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3579598527/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3309293423/10000000000) := imul_px (-3579598527/10000000000) (-3309293423/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1226229779/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1371249953/5000000000) := imul_nn (1226229779/5000000000) (1371249953/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (48397147/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (899167219/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1879349709/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2395067067/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (2428094573499854937/128000000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31315/262144) (50605/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (5/32) (9645/262144) (by norm_num) hx4
  have hc4r : (1962847343/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9935432883/10000000000) := cos_encl2 _ (5/32) (isub (1962847343/2000000000) (9935432883/10000000000) (imul_nn (9871491759/10000000000) (9878177839/10000000000) pt146.1 hd4.1 (by norm_num)) (imul_px (-14313761/2500000000) (14313761/2500000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (595825631/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1919595307/10000000000) := sin_encl2 _ (5/32) (iadd (595825631/5000000000) (1919595307/10000000000) (imul_nn (1555096641/10000000000) (194518741/1250000000) pt146.2 hd4.1 (by norm_num)) (imul_px (-363445379/10000000000) (363445379/10000000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1962847343/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9935432883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (595825631/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1919595307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3322744689/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (878176851/2500000000) := imul_nn (3322744689/10000000000) (878176851/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (100862477/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (84834963/1250000000) := imul_nn (100862477/2500000000) (84834963/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3806716159/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4411874623/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2282799617/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3073746771/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (5637861007253384001/256000000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (831871/262144) (854145/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3293/1024) (11137/262144) (by norm_num) hx5
  have hc5r : (-10003970059/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4965979029/5000000000) := cos_encl2 _ (3293/1024) (isub (-10003970059/10000000000) (-4965979029/5000000000) (imul_py (-124655799/125000000) (-9963464197/10000000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-31506139/10000000000) (31506139/10000000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-145658517/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317252909/10000000000) := sin_encl2 _ (3293/1024) (iadd (-145658517/1250000000) (-317252909/10000000000) (imul_py (-46349697/625000000) (-740925893/10000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-52959123/1250000000) (52959123/1250000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10003970059/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4965979029/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-145658517/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-317252909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-149594307/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2824648143/10000000000) := imul_px (-149594307/500000000) (-2824648143/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-87124151/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-5639169/625000000) := imul_px (-87124151/2500000000) (-5639169/625000000) hp5 hs5 (by norm_num)
  have hS5 : (814830019/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19840331/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1934303013/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2983520067/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (6276533420702604863/256000000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5943349/1048576) (6042571/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11705/2048) (49611/1048576) (by norm_num) hx6
  have hc6r : (8166679849/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (54281461/62500000) := cos_encl2 _ (11705/2048) (isub (8166679849/10000000000) (54281461/62500000) (imul_nn (4210569427/5000000000) (1686114951/2000000000) pt152.1 hd6.1 (by norm_num)) (imul_nx (-50891801/2000000000) (50891801/2000000000) pt152.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-288855417/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973341637/10000000000) := sin_encl2 _ (11705/2048) (iadd (-288855417/500000000) (-4973341637/10000000000) (imul_py (-5378234777/10000000000) (-6715269/12500000) pt152.2 hd6.1 (by norm_num)) (imul_px (-398873563/10000000000) (398873563/10000000000) pt152.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8166679849/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (54281461/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-288855417/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4973341637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2014255933/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2265469939/10000000000) := imul_nn (2014255933/10000000000) (2265469939/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-188368083/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-153330103/1250000000) := imul_px (-188368083/1250000000) (-153330103/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (11051117/39062500) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3852696419/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (427358349/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1756879243/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp156 rp157 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (6816523252137489637/256000000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566463/1048576) (1674497/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3165/2048) (54017/1048576) (by norm_num) hx7
  have hc7r : (-261482639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (76881471/1000000000) := cos_encl2 _ (3165/2048) (isub (-261482639/10000000000) (76881471/1000000000) (imul_nn (253497631/10000000000) (6345861/250000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-51498027/1000000000) (51498027/1000000000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9970437189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1251231759/1250000000) := sin_encl2 _ (3165/2048) (iadd (9970437189/10000000000) (1251231759/1250000000) (imul_nn (311984793/312500000) (1999355577/2000000000) pt155.2 hd7.1 (by norm_num)) (imul_px (-13076187/10000000000) (13076187/10000000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-261482639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (76881471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9970437189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1251231759/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-60760259/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (89324057/5000000000) := imul_px (-60760259/10000000000) (89324057/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (436024657/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1162986041/5000000000) := imul_nn (436024657/2000000000) (1162986041/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2768325693/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4031344533/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1303740817/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (163314053/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp159 rp160 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (7284283720501190203/256000000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3598127/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6915/2048) (57647/1048576) (by norm_num) hx8
  have hc8r : (-1970676287/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9582803283/10000000000) := cos_encl2 _ (6915/2048) (isub (-1970676287/2000000000) (-9582803283/10000000000) (imul_py (-9725440931/10000000000) (-9710743787/10000000000) pt158.1 hd8.1 (by norm_num)) (imul_nx (-15992563/1250000000) (15992563/1250000000) pt158.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-572371443/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1788999661/10000000000) := sin_encl2 _ (6915/2048) (iadd (-572371443/2000000000) (-1788999661/10000000000) (imul_py (-581796717/2500000000) (-290458751/1250000000) pt158.2 hd8.1 (by norm_num)) (imul_nx (-534670347/10000000000) (534670347/10000000000) pt158.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1970676287/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9582803283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-572371443/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1788999661/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-258927491/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1887787941/10000000000) := imul_px (-258927491/1250000000) (-1887787941/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-601631847/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-70485679/2000000000) := imul_px (-601631847/10000000000) (-70485679/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (139381153/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (133972287/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2005849787/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (373042293/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp162 rp163 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (1924219423601374963/64000000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2586409/524288) (2647255/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5111/1024) (30423/524288) (by norm_num) hx9
  have hc9r : (2189736579/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1655047831/5000000000) := cos_encl2 _ (5111/1024) (isub (2189736579/10000000000) (1655047831/5000000000) (imul_nn (549519863/2000000000) (1376116463/5000000000) pt161.1 hd9.1 (by norm_num)) (imul_nx (-34866421/625000000) (34866421/625000000) pt161.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9773507859/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4718956559/5000000000) := sin_encl2 _ (5111/1024) (iadd (-9773507859/10000000000) (-4718956559/5000000000) (imul_py (-4806901651/5000000000) (-383904707/400000000) pt161.2 hd9.1 (by norm_num)) (imul_px (-159704557/10000000000) (159704557/10000000000) pt161.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2189736579/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1655047831/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9773507859/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4718956559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (196725009/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (637028657/10000000000) := imul_nn (196725009/5000000000) (637028657/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-188091379/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1695796257/10000000000) := imul_px (-188091379/1000000000) (-1695796257/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1090355783/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2780585249/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (124935997/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2034626673/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-695146313/10000000000) (-238515327/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (1709573427/10000000000) (27948299593/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (1770525081/5000000000) (5733257913/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1138869319/2500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (33443042179/10000000000) := iadd (1138869319/2500000000) (33443042179/10000000000) (iadd (507213557/5000000000) (13854892133/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14919985577/10000000000) (119359473/31250000) hT hS9 (by norm_num)
  have f2 := imul_py (-508656669/10000000000) (-27329749/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-1692822411/1000000000) (-15262166313/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (30209481639/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (55631912139/10000000000) := isub (30209481639/10000000000) (55631912139/10000000000) (isub (7473657663/5000000000) (38703688029/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-31851433/2000000000) (-86067191/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-5167369799/2000000000) (-23204587063/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-324951327/125000000) (-11645327127/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5383810207/10000000000) (4375217329/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (370955431/10000000000) (14694639/312500000) hM hi9 (by norm_num)
  have hYI := isub (4913581759/10000000000) (8379479227/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1888820228577/10000000000) (-37480960083/200000000) hm hsq (by norm_num)
  have hwi := imul_nn (3503/512) (9658355713/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-120323261353/10000000000) (-4608401381/625000000) hw hr9 (by norm_num)
  have g2 := imul_px (-363330689/250000000) (-11602293531/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-134856488913/10000000000) (-85336715627/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2691905103/10000000000) (984423899/2000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (317800359087/10000000000) (355270801477/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-176289448187/5000000000) (-39109779949/1250000000) g3 g4 (by norm_num)
  have hPR2 : (14952133209/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (9130188097/2000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11377561307/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (12569525131/2500000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14952133209/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (11377561307/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (3/4) (25/32) (7033/512) (3228779/16777216) (14952133209/10000000000) (11377561307/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (25/32) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-7/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4881017/8388608) := rpow_mid 2 (by norm_num) rp164 rp165 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (1214047286749113021/128000000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (209803/65536) (212213/65536) hx2r (by norm_num)
  have hd2 := dtrig _ (3297/1024) (1205/65536) (by norm_num) hx2
  have hc2r : (-9983842733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953454019/10000000000) := cos_encl2 _ (3297/1024) (isub (-9983842733/10000000000) (-9953454019/10000000000) (imul_py (-2492372747/2500000000) (-2491951441/2500000000) pt140.1 hd2.1 (by norm_num)) (imul_nx (-2870349/2000000000) (2870349/2000000000) pt140.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1882523/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119420989/2000000000) := sin_encl2 _ (3297/1024) (iadd (-1882523/19531250) (-119420989/2000000000) (imul_py (-195136083/2500000000) (-780412389/10000000000) pt140.2 hd2.1 (by norm_num)) (imul_nx (-45826861/2500000000) (45826861/2500000000) pt140.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9983842733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953454019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1882523/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-119420989/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-290461219/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2833719351/5000000000) := imul_px (-290461219/500000000) (-2833719351/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-560829271/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-13599523/400000000) := imul_px (-560829271/10000000000) (-13599523/400000000) hp2 hs2 (by norm_num)
  have hS2 : (209538781/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2166280649/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-560829271/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-13599523/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7111629/16777216) := rpow_mid 3 (by norm_num) rp166 rp167 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (1924219423600562267/128000000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586409/1048576) (2647255/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5111/2048) (30423/1048576) (by norm_num) hx3
  have hc3r : (-4079858571/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1561407931/2000000000) := cos_encl2 _ (5111/2048) (isub (-4079858571/5000000000) (-1561407931/2000000000) (imul_py (-7985058837/10000000000) (-199542449/250000000) pt143.1 hd3.1 (by norm_num)) (imul_px (-34931661/2000000000) (34931661/2000000000) pt143.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (90400949/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (312577281/500000000) := sin_encl2 _ (5111/2048) (iadd (90400949/156250000) (312577281/500000000) (imul_nn (6017336309/10000000000) (6019870047/10000000000) pt143.2 hd3.1 (by norm_num)) (imul_nx (-231675573/10000000000) (231675573/10000000000) pt143.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4079858571/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1561407931/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (90400949/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (312577281/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3458790843/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3197607707/10000000000) := imul_px (-3458790843/10000000000) (-3197607707/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (296211403/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2649943419/10000000000) := imul_nn (296211403/1250000000) (2649943419/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (731984777/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1134953591/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1808861953/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (144372209/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2840081/8388608) := rpow_mid 4 (by norm_num) rp168 rp169 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (2428094573499854937/128000000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31315/262144) (50605/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (5/32) (9645/262144) (by norm_num) hx4
  have hc4r : (1962847343/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9935432883/10000000000) := cos_encl2 _ (5/32) (isub (1962847343/2000000000) (9935432883/10000000000) (imul_nn (9871491759/10000000000) (9878177839/10000000000) pt146.1 hd4.1 (by norm_num)) (imul_px (-14313761/2500000000) (14313761/2500000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (595825631/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1919595307/10000000000) := sin_encl2 _ (5/32) (iadd (595825631/5000000000) (1919595307/10000000000) (imul_nn (1555096641/10000000000) (194518741/1250000000) pt146.2 hd4.1 (by norm_num)) (imul_px (-363445379/10000000000) (363445379/10000000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1962847343/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9935432883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (595825631/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1919595307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (795467807/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3363780279/10000000000) := imul_nn (795467807/2500000000) (3363780279/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (386344957/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (649905939/10000000000) := imul_nn (386344957/10000000000) (649905939/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (782771201/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (449873387/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (219520691/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2959861283/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1192861/4194304) := rpow_mid 5 (by norm_num) rp170 rp171 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (5637861007253384001/256000000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (831871/262144) (854145/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3293/1024) (11137/262144) (by norm_num) hx5
  have hc5r : (-10003970059/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4965979029/5000000000) := cos_encl2 _ (3293/1024) (isub (-10003970059/10000000000) (-4965979029/5000000000) (imul_py (-124655799/125000000) (-9963464197/10000000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-31506139/10000000000) (31506139/10000000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-145658517/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317252909/10000000000) := sin_encl2 _ (3293/1024) (iadd (-145658517/1250000000) (-317252909/10000000000) (imul_py (-46349697/625000000) (-740925893/10000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-52959123/1250000000) (52959123/1250000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10003970059/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4965979029/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-145658517/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-317252909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2845131333/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2686095649/10000000000) := imul_px (-2845131333/10000000000) (-2686095649/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-8285063/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-21450243/2500000000) := imul_px (-8285063/250000000) (-21450243/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (16698823/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1812638221/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (186380439/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2874060311/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4137991/16777216) := rpow_mid 6 (by norm_num) rp172 rp173 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (6276533420702604863/256000000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5943349/1048576) (6042571/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11705/2048) (49611/1048576) (by norm_num) hx6
  have hc6r : (8166679849/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (54281461/62500000) := cos_encl2 _ (11705/2048) (isub (8166679849/10000000000) (54281461/62500000) (imul_nn (4210569427/5000000000) (1686114951/2000000000) pt152.1 hd6.1 (by norm_num)) (imul_nx (-50891801/2000000000) (50891801/2000000000) pt152.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-288855417/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973341637/10000000000) := sin_encl2 _ (11705/2048) (iadd (-288855417/500000000) (-4973341637/10000000000) (imul_py (-5378234777/10000000000) (-6715269/12500000) pt152.2 hd6.1 (by norm_num)) (imul_px (-398873563/10000000000) (398873563/10000000000) pt152.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8166679849/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (54281461/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-288855417/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4973341637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (952286037/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2142106983/10000000000) := imul_nn (952286037/5000000000) (2142106983/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1424886127/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-289961397/2500000000) := imul_px (-1424886127/10000000000) (-289961397/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1486648373/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (988686301/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (438918263/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1714214723/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1834245/8388608) := rpow_mid 7 (by norm_num) rp174 rp175 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (6816523252137489637/256000000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566463/1048576) (1674497/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3165/2048) (54017/1048576) (by norm_num) hx7
  have hc7r : (-261482639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (76881471/1000000000) := cos_encl2 _ (3165/2048) (isub (-261482639/10000000000) (76881471/1000000000) (imul_nn (253497631/10000000000) (6345861/250000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-51498027/1000000000) (51498027/1000000000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9970437189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1251231759/1250000000) := sin_encl2 _ (3165/2048) (iadd (9970437189/10000000000) (1251231759/1250000000) (imul_nn (311984793/312500000) (1999355577/2000000000) pt155.2 hd7.1 (by norm_num)) (imul_px (-13076187/10000000000) (13076187/10000000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-261482639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (76881471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9970437189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1251231759/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-7146943/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (168108289/10000000000) := imul_px (-7146943/1250000000) (168108289/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2051501131/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (547186279/2500000000) := imul_nn (2051501131/10000000000) (547186279/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1458060601/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4122853493/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1245209697/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3902959839/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 8 (by norm_num) rp176 rp177 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (7284283720501190203/256000000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3598127/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6915/2048) (57647/1048576) (by norm_num) hx8
  have hc8r : (-1970676287/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9582803283/10000000000) := cos_encl2 _ (6915/2048) (isub (-1970676287/2000000000) (-9582803283/10000000000) (imul_py (-9725440931/10000000000) (-9710743787/10000000000) pt158.1 hd8.1 (by norm_num)) (imul_nx (-15992563/1250000000) (15992563/1250000000) pt158.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-572371443/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1788999661/10000000000) := sin_encl2 _ (6915/2048) (iadd (-572371443/2000000000) (-1788999661/10000000000) (imul_py (-581796717/2500000000) (-290458751/1250000000) pt158.2 hd8.1 (by norm_num)) (imul_nx (-534670347/10000000000) (534670347/10000000000) pt158.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1970676287/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9582803283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-572371443/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1788999661/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1941094089/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-353803029/2000000000) := imul_px (-1941094089/10000000000) (-353803029/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-281889733/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-165127437/5000000000) := imul_px (-281889733/5000000000) (-165127437/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (975027113/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (588459587/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (240829991/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (714540993/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-514902139/10000000000) (-182817583/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (26363358077/10000000000) (24537923847/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1941094089/1250000000) (-353803029/250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (5159851613/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (34740908951/10000000000) := iadd (5159851613/5000000000) (34740908951/10000000000) (iadd (12924227969/5000000000) (48893030111/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13341874909/10000000000) (16166547951/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-195382303/2500000000) (-180622493/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (-281889733/625000000) (-165127437/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (16345158887/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (18812430421/5000000000) := isub (16345158887/10000000000) (18812430421/5000000000) (isub (2740623979/2000000000) (16557312557/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (25/32) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (9/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (331690339/10000000000) (106153583/2500000000) hM hr8 (by norm_num)
  have u2 := imul_px (-968032467/1250000000) (-4519073529/10000000000) hT hi8 (by norm_num)
  have hY := iadd (-7412569397/10000000000) (-4094459197/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-26663505329/10000000000) (-24206484581/10000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (15480697/2500000000) (123326759/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-3348354011/1250000000) (-24268407369/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-91/512) (-75/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1888644447327/10000000000) (-18738722229/100000000) hm hsq (by norm_num)
  have hwi := imul_nn (76970214843/10000000000) (42926025391/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (33149083421/1000000000) (366603657293/10000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-968032467/2000000000) (-127098943/500000000) hwi hi8 (by norm_num)
  have hZ := iadd (20905643/640000) (364061678433/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-16664690831/10000000000) (-13616147577/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (30942771743/5000000000) (53238947899/5000000000) hw hi8 (by norm_num)
  have hZI := isub (-123142586629/10000000000) (-75501691063/10000000000) g3 g4 (by norm_num)
  have hPR2 : (15769543989/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (42239502801/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (27196627293/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (25115900469/5000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15769543989/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (27196627293/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (25/32) (13/16) (7033/512) (1652537/8388608) (15769543989/10000000000) (27196627293/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (2437452060435772731/256000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (424415/131072) (429217/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6669/2048) (2401/131072) (by norm_num) hx2
  have hc2r : (-995520359/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-991158701/1000000000) := cos_encl2 _ (6669/2048) (isub (-995520359/1000000000) (-991158701/1000000000) (imul_py (-155222323/156250000) (-1241570241/1250000000) pt178.1 hd2.1 (by norm_num)) (imul_nx (-10487459/5000000000) (10487459/5000000000) pt178.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1327010011/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-481431997/5000000000) := sin_encl2 _ (6669/2048) (iadd (-1327010011/10000000000) (-481431997/5000000000) (imul_py (-1145033059/10000000000) (-572420473/5000000000) pt178.2 hd2.1 (by norm_num)) (imul_nx (-22747119/1250000000) (22747119/1250000000) pt178.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-995520359/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-991158701/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1327010011/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-481431997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2959700531/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-230687141/400000000) := imul_px (-2959700531/5000000000) (-230687141/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-394522543/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-56025423/1000000000) := imul_px (-394522543/5000000000) (-56025423/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (2040299469/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (169312859/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-394522543/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-56025423/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (3863270113098131437/256000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323579/524288) (1354181/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2615/1024) (15301/524288) (by norm_num) hx3
  have hc3r : (-848302969/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077886761/5000000000) := cos_encl2 _ (2615/1024) (isub (-848302969/1000000000) (-4077886761/5000000000) (imul_py (-4160586723/5000000000) (-4158814883/5000000000) pt179.1 hd3.1 (by norm_num)) (imul_px (-40464061/2500000000) (40464061/2500000000) pt179.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1325196569/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1157768809/2000000000) := sin_encl2 _ (2615/1024) (iadd (1325196569/2500000000) (1157768809/2000000000) (imul_nn (5543634243/10000000000) (2772998039/5000000000) pt179.2 hd3.1 (by norm_num)) (imul_nx (-242847967/10000000000) (242847967/10000000000) pt179.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-848302969/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4077886761/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1325196569/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1157768809/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3721432993/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-691423353/2000000000) := imul_px (-3721432993/10000000000) (-691423353/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2246928149/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (126975833/500000000) := imul_nn (2246928149/10000000000) (126975833/500000000) hp3 hs3 (by norm_num)
  have hS3 : (71833189/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (77570471/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1457883063/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (197926243/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (4874904120874815807/256000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (50551/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (235/1024) (9609/262144) (by norm_num) hx4
  have hc4r : (4823946771/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2455301319/2500000000) := cos_encl2 _ (235/1024) (isub (4823946771/5000000000) (2455301319/2500000000) (imul_nn (389251137/400000000) (9737820393/10000000000) pt180.1 hd4.1 (by norm_num)) (imul_px (-83384883/10000000000) (83384883/10000000000) pt180.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (191635833/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1315887249/5000000000) := sin_encl2 _ (235/1024) (iadd (191635833/1000000000) (1315887249/5000000000) (imul_nn (1136651143/5000000000) (1137415271/5000000000) pt180.2 hd4.1 (by norm_num)) (imul_px (-89235989/2500000000) (89235989/2500000000) pt180.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4823946771/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2455301319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (191635833/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1315887249/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3266426923/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (347232183/1000000000) := imul_nn (3266426923/10000000000) (347232183/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (648809443/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (465236587/5000000000) := imul_nn (648809443/10000000000) (465236587/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (906398217/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (212401327/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1053346253/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (727433901/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (11319176838142463511/512000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (106765/32768) (109555/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (845/256) (1395/32768) (by norm_num) hx5
  have hc5r : (-9941046239/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797131047/10000000000) := cos_encl2 _ (845/256) (isub (-9941046239/10000000000) (-9797131047/10000000000) (imul_py (-4936781149/5000000000) (-2466153747/2500000000) pt181.1 hd5.1 (by norm_num)) (imul_nx (-67483941/10000000000) (67483941/10000000000) pt181.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-501377163/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1163397173/10000000000) := sin_encl2 _ (845/256) (iadd (-501377163/2500000000) (-1163397173/10000000000) (imul_py (-317034229/2000000000) (-39593367/250000000) pt181.2 hd5.1 (by norm_num)) (imul_nx (-420337507/10000000000) (420337507/10000000000) pt181.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9941046239/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9797131047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-501377163/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1163397173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2973067521/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2786303351/10000000000) := imul_px (-2973067521/10000000000) (-2786303351/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-119957447/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-33087007/1000000000) := imul_px (-119957447/2000000000) (-33087007/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (652525347/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1461723189/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1506905271/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1289432767/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (12601444347074341993/512000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6042563/1048576) (6142013/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11899/2048) (49725/1048576) (by norm_num) hx6
  have hc6r : (4337691947/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4558782521/5000000000) := cos_encl2 _ (11899/2048) (isub (4337691947/5000000000) (4558782521/5000000000) (imul_nn (2222867517/2500000000) (2225369717/2500000000) pt182.1 hd6.1 (by norm_num)) (imul_nx (-108043087/5000000000) (108043087/5000000000) pt182.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4978838539/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4129472811/10000000000) := sin_encl2 _ (11899/2048) (iadd (-4978838539/10000000000) (-4129472811/10000000000) (imul_py (-284794841/625000000) (-2275796947/5000000000) pt182.2 hd6.1 (by norm_num)) (imul_px (-422121083/10000000000) (422121083/10000000000) pt182.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4337691947/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4558782521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4978838539/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4129472811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (13373277/62500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (148643417/625000000) := imul_nn (13373277/62500000) (148643417/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-1298717927/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1018506329/10000000000) := imul_px (-1298717927/10000000000) (-1018506329/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2792249667/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3840017861/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (13011709/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (312071841/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp156 rp157 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (13685586078299447507/512000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (209311/131072) (222817/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (211/128) (6753/131072) (by norm_num) hx7
  have hc7r : (-257858563/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-130470787/5000000000) := cos_encl2 _ (211/128) (isub (-257858563/2000000000) (-130470787/5000000000) (imul_py (-775631913/10000000000) (-193650619/2500000000) pt183.1 hd7.1 (by norm_num)) (imul_px (-256830451/5000000000) (256830451/5000000000) pt183.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9916680573/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5004917973/5000000000) := sin_encl2 _ (211/128) (iadd (9916680573/10000000000) (5004917973/5000000000) (imul_nn (9956642139/10000000000) (498493719/500000000) pt183.2 hd7.1 (by norm_num)) (imul_nx (-19980783/5000000000) (19980783/5000000000) pt183.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-257858563/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-130470787/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9916680573/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5004917973/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-299590691/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-57057157/10000000000) := imul_px (-299590691/10000000000) (-57057157/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2168368931/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (232596787/1000000000) := imul_nn (2168368931/10000000000) (232596787/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (77895593/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (59108761/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (95062251/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (155453083/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp159 rp160 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (14624712362627710733/512000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (899381/262144) (928203/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7139/2048) (14411/262144) (by norm_num) hx8
  have hc8r : (-9598827221/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1151693063/1250000000) := cos_encl2 _ (7139/2048) (isub (-9598827221/10000000000) (-1151693063/1250000000) (imul_py (-4706648919/5000000000) (-9399073887/10000000000) pt184.1 hd8.1 (by norm_num)) (imul_nx (-185529383/10000000000) (185529383/10000000000) pt184.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3892364199/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-713074701/2500000000) := sin_encl2 _ (7139/2048) (iadd (-3892364199/10000000000) (-713074701/2500000000) (imul_py (-3374881307/10000000000) (-52652839/156250000) pt184.2 hd8.1 (by norm_num)) (imul_nx (-129370723/2500000000) (129370723/2500000000) pt184.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9598827221/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1151693063/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3892364199/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-713074701/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1008953227/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1815044899/10000000000) := imul_px (-1008953227/5000000000) (-1815044899/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-409134713/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-56189563/1000000000) := imul_px (-409134713/5000000000) (-56189563/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (237376261/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (393583161/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1558286849/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (664886289/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp162 rp163 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (3863270113099763093/128000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5294193/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10459/2048) (60815/1048576) (by norm_num) hx9
  have hc9r : (660399001/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1094824169/2500000000) := cos_encl2 _ (10459/2048) (isub (660399001/2000000000) (1094824169/2500000000) (imul_nn (1918706697/5000000000) (3843878287/10000000000) pt185.1 hd9.1 (by norm_num)) (imul_nx (-535418389/10000000000) (535418389/10000000000) pt185.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4727326583/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4496627209/5000000000) := sin_encl2 _ (10459/2048) (iadd (-4727326583/5000000000) (-4496627209/5000000000) (imul_py (-2307929263/2500000000) (-2304047633/2500000000) pt185.2 hd9.1 (by norm_num)) (imul_px (-111468057/5000000000) (111468057/5000000000) pt185.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (660399001/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1094824169/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4727326583/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4496627209/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (593299673/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (842796633/10000000000) := imul_nn (593299673/10000000000) (842796633/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1819550133/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1615900357/10000000000) := imul_px (-1819550133/10000000000) (-1615900357/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (213610439/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1405356219/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-65315821/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (106783193/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp187 rp188 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (1619408095902054263/51200000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (350977/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (561/2048) (63745/1048576) (by norm_num) hx10
  have hc10r : (2361230979/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4895806783/5000000000) := cos_encl2 _ (561/2048) (isub (2361230979/2500000000) (4895806783/5000000000) (imul_nn (9609374051/10000000000) (9627163431/10000000000) pt186.1 hd10.1 (by norm_num)) (imul_px (-32890027/2000000000) (32890027/2000000000) pt186.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (528719101/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3290383477/10000000000) := sin_encl2 _ (561/2048) (iadd (528719101/2500000000) (3290383477/10000000000) (imul_nn (675032657/2500000000) (2705129253/10000000000) pt186.2 hd10.1 (by norm_num)) (imul_px (-36578389/625000000) (36578389/625000000) pt186.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2361230979/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4895806783/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (528719101/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3290383477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1562960813/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1741223777/10000000000) := imul_nn (1562960813/10000000000) (1741223777/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (174986531/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (117024511/2000000000) := imul_nn (174986531/5000000000) (117024511/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (164438313/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (910387243/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (44354889/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2293653643/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp190 rp191 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (8432198726792176661/256000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596027/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3247/2048) (66437/1048576) (by norm_num) hx11
  have hc11r : (-390024133/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (60911877/1250000000) := cos_encl2 _ (3247/2048) (isub (-390024133/5000000000) (60911877/1250000000) (imul_py (-146523677/10000000000) (-146229573/10000000000) pt189.1 hd11.1 (by norm_num)) (imul_px (-633524589/10000000000) (633524589/10000000000) pt189.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (398782921/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2001642023/2000000000) := sin_encl2 _ (3247/2048) (iadd (398782921/400000000) (2001642023/2000000000) (imul_nn (9978856657/10000000000) (9998926483/10000000000) pt189.2 hd11.1 (by norm_num)) (imul_nx (-580227/625000000) (580227/625000000) pt189.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-390024133/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (60911877/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (398782921/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2001642023/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-16143117/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (40338327/5000000000) := imul_px (-16143117/1250000000) (40338327/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (765699047/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (207120141/1250000000) := imul_nn (765699047/5000000000) (207120141/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (312733509/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4632612869/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (50628371/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3950614771/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-579076609/5000000000) (-13682091/250000000) hM hS11 (by norm_num)
  have e2 := imul_nn (22254333327/10000000000) (54475273991/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-177574287/1250000000) (443721597/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (19675585813/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (10963086709/2000000000) := iadd (19675585813/10000000000) (10963086709/2000000000) (iadd (21096180109/10000000000) (53927990351/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17183240381/5000000000) (63879388389/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-987653693/10000000000) (-354398597/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (8422689517/5000000000) (2278321551/1250000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (16494306951/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (6002707881/1250000000) := isub (16494306951/10000000000) (6002707881/1250000000) (isub (34720879359/10000000000) (32433521041/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-5042291/2500000000) (16143117/5000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (21035786709/10000000000) (4569588111/2000000000) hT hi11 (by norm_num)
  have hY := iadd (4203123509/2000000000) (22880226789/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-356157519/2000000000) (44498217/400000000) hT hr11 (by norm_num)
  have v2 := imul_py (-207120141/5000000000) (-334993333/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-722897131/5000000000) (1526695707/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-190333557129/1000000000) (-29507933259/156250000) hm hsq (by norm_num)
  have hwi := imul_nn (7033/1024) (77563476563/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-7677737267/5000000000) (4916123011/2000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (5258946677/5000000000) (6425983281/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-241879059/500000000) (37432581617/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-500846511/5000000000) (625756177/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-315375305517/10000000000) (-72301428401/2500000000) hw hi11 (by norm_num)
  have hZI := isub (144102010291/5000000000) (158000530847/5000000000) g3 g4 (by norm_num)
  have hPR2 : (327952963/400000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (44591204937/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17914322889/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (51138507617/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (327952963/400000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (17914322889/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (3/4) (25/32) (1765/128) (2777639/16777216) (327952963/400000000) (17914322889/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (25/32) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-7/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4881017/8388608) := rpow_mid 2 (by norm_num) rp164 rp165 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (2437452060435772731/256000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (424415/131072) (429217/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6669/2048) (2401/131072) (by norm_num) hx2
  have hc2r : (-995520359/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-991158701/1000000000) := cos_encl2 _ (6669/2048) (isub (-995520359/1000000000) (-991158701/1000000000) (imul_py (-155222323/156250000) (-1241570241/1250000000) pt178.1 hd2.1 (by norm_num)) (imul_nx (-10487459/5000000000) (10487459/5000000000) pt178.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1327010011/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-481431997/5000000000) := sin_encl2 _ (6669/2048) (iadd (-1327010011/10000000000) (-481431997/5000000000) (imul_py (-1145033059/10000000000) (-572420473/5000000000) pt178.2 hd2.1 (by norm_num)) (imul_nx (-22747119/1250000000) (22747119/1250000000) pt178.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-995520359/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-991158701/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1327010011/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-481431997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1158512067/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5643599871/10000000000) := imul_px (-1158512067/2000000000) (-5643599871/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-386068727/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-109649829/2000000000) := imul_px (-386068727/5000000000) (-109649829/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (841487933/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4356400129/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-386068727/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-109649829/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7111629/16777216) := rpow_mid 3 (by norm_num) rp166 rp167 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (3863270113098131437/256000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323579/524288) (1354181/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2615/1024) (15301/524288) (by norm_num) hx3
  have hc3r : (-848302969/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077886761/5000000000) := cos_encl2 _ (2615/1024) (isub (-848302969/1000000000) (-4077886761/5000000000) (imul_py (-4160586723/5000000000) (-4158814883/5000000000) pt179.1 hd3.1 (by norm_num)) (imul_px (-40464061/2500000000) (40464061/2500000000) pt179.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1325196569/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1157768809/2000000000) := sin_encl2 _ (2615/1024) (iadd (1325196569/2500000000) (1157768809/2000000000) (imul_nn (5543634243/10000000000) (2772998039/5000000000) pt179.2 hd3.1 (by norm_num)) (imul_nx (-242847967/10000000000) (242847967/10000000000) pt179.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-848302969/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4077886761/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1325196569/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1157768809/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-224739909/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1670221071/5000000000) := imul_px (-224739909/625000000) (-1670221071/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1085548159/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (613452661/2500000000) := imul_nn (1085548159/5000000000) (613452661/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (611601121/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1015957987/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (87434929/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1905561499/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2840081/8388608) := rpow_mid 4 (by norm_num) rp168 rp169 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (4874904120874815807/256000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (50551/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (235/1024) (9609/262144) (by norm_num) hx4
  have hc4r : (4823946771/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2455301319/2500000000) := cos_encl2 _ (235/1024) (isub (4823946771/5000000000) (2455301319/2500000000) (imul_nn (389251137/400000000) (9737820393/10000000000) pt180.1 hd4.1 (by norm_num)) (imul_px (-83384883/10000000000) (83384883/10000000000) pt180.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (191635833/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1315887249/5000000000) := sin_encl2 _ (235/1024) (iadd (191635833/1000000000) (1315887249/5000000000) (imul_nn (1136651143/5000000000) (1137415271/5000000000) pt180.2 hd4.1 (by norm_num)) (imul_px (-89235989/2500000000) (89235989/2500000000) pt180.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4823946771/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2455301319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (191635833/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1315887249/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (62558823/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3325106919/10000000000) := imul_nn (62558823/200000000) (3325106919/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (310651027/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (445512101/5000000000) := imul_nn (310651027/5000000000) (445512101/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3739542271/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2170532453/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1010130459/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2796585701/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1192861/4194304) := rpow_mid 5 (by norm_num) rp170 rp171 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (11319176838142463511/512000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (106765/32768) (109555/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (845/256) (1395/32768) (by norm_num) hx5
  have hc5r : (-9941046239/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797131047/10000000000) := cos_encl2 _ (845/256) (isub (-9941046239/10000000000) (-9797131047/10000000000) (imul_py (-4936781149/5000000000) (-2466153747/2500000000) pt181.1 hd5.1 (by norm_num)) (imul_nx (-67483941/10000000000) (67483941/10000000000) pt181.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-501377163/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1163397173/10000000000) := sin_encl2 _ (845/256) (iadd (-501377163/2500000000) (-1163397173/10000000000) (imul_py (-317034229/2000000000) (-39593367/250000000) pt181.2 hd5.1 (by norm_num)) (imul_nx (-420337507/10000000000) (420337507/10000000000) pt181.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9941046239/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9797131047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-501377163/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1163397173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-353404473/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-662407929/2500000000) := imul_px (-353404473/1250000000) (-662407929/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-71295889/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-314640483/10000000000) := imul_px (-71295889/1250000000) (-314640483/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (912306487/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (169143319/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (724946903/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1240972609/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4137991/16777216) := rpow_mid 6 (by norm_num) rp172 rp173 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (12601444347074341993/512000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6042563/1048576) (6142013/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11899/2048) (49725/1048576) (by norm_num) hx6
  have hc6r : (4337691947/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4558782521/5000000000) := cos_encl2 _ (11899/2048) (isub (4337691947/5000000000) (4558782521/5000000000) (imul_nn (2222867517/2500000000) (2225369717/2500000000) pt182.1 hd6.1 (by norm_num)) (imul_nx (-108043087/5000000000) (108043087/5000000000) pt182.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4978838539/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4129472811/10000000000) := sin_encl2 _ (11899/2048) (iadd (-4978838539/10000000000) (-4129472811/10000000000) (imul_py (-284794841/625000000) (-2275796947/5000000000) pt182.2 hd6.1 (by norm_num)) (imul_px (-422121083/10000000000) (422121083/10000000000) pt182.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4337691947/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4558782521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4978838539/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4129472811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2023208231/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (449757601/2000000000) := imul_nn (2023208231/10000000000) (449757601/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-613999041/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-240761201/2500000000) := imul_px (-613999041/5000000000) (-240761201/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1467757359/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (788044239/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (55473931/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (759450207/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1834245/8388608) := rpow_mid 7 (by norm_num) rp174 rp175 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (13685586078299447507/512000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (209311/131072) (222817/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (211/128) (6753/131072) (by norm_num) hx7
  have hc7r : (-257858563/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-130470787/5000000000) := cos_encl2 _ (211/128) (isub (-257858563/2000000000) (-130470787/5000000000) (imul_py (-775631913/10000000000) (-193650619/2500000000) pt183.1 hd7.1 (by norm_num)) (imul_px (-256830451/5000000000) (256830451/5000000000) pt183.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9916680573/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5004917973/5000000000) := sin_encl2 _ (211/128) (iadd (9916680573/10000000000) (5004917973/5000000000) (imul_nn (9956642139/10000000000) (498493719/500000000) pt183.2 hd7.1 (by norm_num)) (imul_nx (-19980783/5000000000) (19980783/5000000000) pt183.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-257858563/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-130470787/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9916680573/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5004917973/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-140957767/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-26845459/5000000000) := imul_px (-140957767/5000000000) (-26845459/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (31881879/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (68398161/312500000) := imul_nn (31881879/156250000) (68398161/312500000) hp7 hs7 (by norm_num)
  have hS7 : (165849949/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3886530277/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (113116799/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1853820783/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 8 (by norm_num) rp176 rp177 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (14624712362627710733/512000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (899381/262144) (928203/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7139/2048) (14411/262144) (by norm_num) hx8
  have hc8r : (-9598827221/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1151693063/1250000000) := cos_encl2 _ (7139/2048) (isub (-9598827221/10000000000) (-1151693063/1250000000) (imul_py (-4706648919/5000000000) (-9399073887/10000000000) pt184.1 hd8.1 (by norm_num)) (imul_nx (-185529383/10000000000) (185529383/10000000000) pt184.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3892364199/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-713074701/2500000000) := sin_encl2 _ (7139/2048) (iadd (-3892364199/10000000000) (-713074701/2500000000) (imul_py (-3374881307/10000000000) (-52652839/156250000) pt184.2 hd8.1 (by norm_num)) (imul_nx (-129370723/2500000000) (129370723/2500000000) pt184.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9598827221/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1151693063/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3892364199/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-713074701/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-945473739/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1700848831/10000000000) := imul_px (-945473739/5000000000) (-1700848831/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-191696759/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-526543187/10000000000) := imul_px (-191696759/2500000000) (-526543187/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (381325853/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1092840723/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (93471809/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3181098379/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3014521/16777216) := rpow_mid 9 (by norm_num) rp192 rp193 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (3863270113099763093/128000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5294193/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10459/2048) (60815/1048576) (by norm_num) hx9
  have hc9r : (660399001/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1094824169/2500000000) := cos_encl2 _ (10459/2048) (isub (660399001/2000000000) (1094824169/2500000000) (imul_nn (1918706697/5000000000) (3843878287/10000000000) pt185.1 hd9.1 (by norm_num)) (imul_nx (-535418389/10000000000) (535418389/10000000000) pt185.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4727326583/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4496627209/5000000000) := sin_encl2 _ (10459/2048) (iadd (-4727326583/5000000000) (-4496627209/5000000000) (imul_py (-2307929263/2500000000) (-2304047633/2500000000) pt185.2 hd9.1 (by norm_num)) (imul_px (-111468057/5000000000) (111468057/5000000000) pt185.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (660399001/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1094824169/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4727326583/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4496627209/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (138482189/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (786869633/10000000000) := imul_nn (138482189/2500000000) (786869633/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1698806913/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1508670433/10000000000) := imul_px (-1698806913/10000000000) (-1508670433/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (658290231/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2972551079/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-203257969/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (836213973/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-650245549/10000000000) (-61714709/2500000000) hM hS9 (by norm_num)
  have e2 := imul_px (-2802736839/10000000000) (922448539/400000000) hT hI9 (by norm_num)
  have e3 := icmul (1246339701/2500000000) (7081826697/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (47886763/312500000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (3737022667/1250000000) := iadd (47886763/312500000) (3737022667/1250000000) (iadd (-863245597/2500000000) (22814354639/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4521245307/2500000000) (40988692613/10000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (-182921807/5000000000) (44462681/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-15289262217/10000000000) (-13578033897/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (7904638111/2500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (14160949611/2500000000) := isub (7904638111/2500000000) (14160949611/2500000000) (isub (18040518547/10000000000) (41354536227/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (25/32) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (9/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-172127733/10000000000) (-103861641/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-23424954699/10000000000) (-207235921/100000000) hT hi9 (by norm_num)
  have hY := iadd (-368704413/156250000) (-20827453741/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (152178943/200000000) (10850194549/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (141437853/5000000000) (371614013/10000000000) hM hi9 (by norm_num)
  have hYI := isub (7237333137/10000000000) (10567318843/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-91/512) (-75/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-47578994751/250000000) (-944165973663/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (77266845703/10000000000) (8825/1024) hT h2s (by norm_num)
  have g1 := imul_py (-149753864553/10000000000) (-104600136649/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-14640596687/10000000000) (-2914255139/2500000000) hwi hi9 (by norm_num)
  have hZ := iadd (-4109861531/250000000) (-23251431441/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1070008193/2500000000) (6781371593/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (142443528831/5000000000) (323310100787/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-63806013603/2000000000) (-278105686069/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2605983087/2500000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (40618267393/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2338091091/1000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (12612519807/2500000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2605983087/2500000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2338091091/1000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (25/32) (13/16) (1765/128) (3014521/16777216) (2605983087/2500000000) (2338091091/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

end RB2_H_c105
end EM

#print axioms EM.RB2_H_c105.tile0
#print axioms EM.RB2_H_c105.tile1
#print axioms EM.RB2_H_c105.tile2
#print axioms EM.RB2_H_c105.tile3
#print axioms EM.RB2_H_c105.tile4
#print axioms EM.RB2_H_c105.tile5
#print axioms EM.RB2_H_c105.tile6
#print axioms EM.RB2_H_c105.tile7
#print axioms EM.RB2_H_c105.tile8
#print axioms EM.RB2_H_c105.tile9
