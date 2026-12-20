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
namespace RB2_H_c106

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

theorem pt0 : ((-2492372747/2500000000) ≤ Real.cos (3297/1024) ∧ Real.cos (3297/1024) ≤ (-9969490987/10000000000)) ∧ ((-195136083/2500000000) ≤ Real.sin (3297/1024) ∧ Real.sin (3297/1024) ≤ (-780544331/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 14 16 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 13 16 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-7985058837/10000000000) ≤ Real.cos (5111/2048) ∧ Real.cos (5111/2048) ≤ (-1996264709/2500000000)) ∧ ((3009935023/5000000000) ≤ Real.sin (5111/2048) ∧ Real.sin (5111/2048) ≤ (6019870047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 14 16 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 13 16 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4939088919/5000000000) ≤ Real.cos (5/32) ∧ Real.cos (5/32) ≤ (9878177839/10000000000)) ∧ ((1556149927/10000000000) ≤ Real.sin (5/32) ∧ Real.sin (5/32) ≤ (194518741/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 14 16 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 13 16 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-124655799/125000000) ≤ Real.cos (3293/1024) ∧ Real.cos (3293/1024) ≤ (-9972463919/10000000000)) ∧ ((-46349697/625000000) ≤ Real.sin (3293/1024) ∧ Real.sin (3293/1024) ≤ (-741595151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 14 16 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 13 16 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4215287377/5000000000) ≤ Real.cos (11705/2048) ∧ Real.cos (11705/2048) ≤ (1686114951/2000000000)) ∧ ((-5378234777/10000000000) ≤ Real.sin (11705/2048) ∧ Real.sin (11705/2048) ≤ (-672279347/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 14 16 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 13 16 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((253834439/10000000000) ≤ Real.cos (3165/2048) ∧ Real.cos (3165/2048) ≤ (6345861/250000000)) ∧ ((2499194471/2500000000) ≤ Real.sin (3165/2048) ∧ Real.sin (3165/2048) ≤ (1999355577/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 14 16 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 13 16 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9725440931/10000000000) ≤ Real.cos (6915/2048) ∧ Real.cos (6915/2048) ≤ (-972544093/1000000000)) ∧ ((-581796717/2500000000) ≤ Real.sin (6915/2048) ∧ Real.sin (6915/2048) ≤ (-2327186867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 14 16 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 8 (by norm_num) (13/16) 13 16 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-155222323/156250000) ≤ Real.cos (6669/2048) ∧ Real.cos (6669/2048) ≤ (-9934228671/10000000000)) ∧ ((-1145033059/10000000000) ≤ Real.sin (6669/2048) ∧ Real.sin (6669/2048) ≤ (-572516529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((-4160586723/5000000000) ≤ Real.cos (2615/1024) ∧ Real.cos (2615/1024) ≤ (-1664234689/2000000000)) ∧ ((5545996077/10000000000) ≤ Real.sin (2615/1024) ∧ Real.sin (2615/1024) ≤ (2772998039/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((1217227549/1250000000) ≤ Real.cos (235/1024) ∧ Real.cos (235/1024) ≤ (9737820393/10000000000)) ∧ ((2274830541/10000000000) ≤ Real.sin (235/1024) ∧ Real.sin (235/1024) ≤ (1137415271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((-4936781149/5000000000) ≤ Real.cos (845/256) ∧ Real.cos (845/256) ≤ (-9873562297/10000000000)) ∧ ((-317034229/2000000000) ≤ Real.sin (845/256) ∧ Real.sin (845/256) ≤ (-198146393/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((8901478867/10000000000) ≤ Real.cos (11899/2048) ∧ Real.cos (11899/2048) ≤ (2225369717/2500000000)) ∧ ((-284794841/625000000) ≤ Real.sin (11899/2048) ∧ Real.sin (11899/2048) ≤ (-911343491/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((-775631913/10000000000) ≤ Real.cos (211/128) ∧ Real.cos (211/128) ≤ (-96953989/1250000000)) ∧ ((9969874379/10000000000) ≤ Real.sin (211/128) ∧ Real.sin (211/128) ≤ (498493719/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((-4706648919/5000000000) ≤ Real.cos (7139/2048) ∧ Real.cos (7139/2048) ≤ (-9413297837/10000000000)) ∧ ((-3374881307/10000000000) ≤ Real.sin (7139/2048) ∧ Real.sin (7139/2048) ≤ (-1687440653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((1921939143/5000000000) ≤ Real.cos (10459/2048) ∧ Real.cos (10459/2048) ≤ (3843878287/10000000000)) ∧ ((-2307929263/2500000000) ≤ Real.sin (10459/2048) ∧ Real.sin (10459/2048) ≤ (-9231717051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp29 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 14 16 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((9:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (175905/1048576) :=
  rpow_hi 9 (by norm_num) (13/16) 13 16 (175905/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt31 : ((962716343/1000000000) ≤ Real.cos (561/2048) ∧ Real.cos (561/2048) ≤ (9627163431/10000000000)) ∧ ((676282313/2500000000) ≤ Real.sin (561/2048) ∧ Real.sin (561/2048) ≤ (2705129253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp32 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (7/8) 14 16 (2237275/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((10:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1291785/8388608) :=
  rpow_hi 10 (by norm_num) (13/16) 13 16 (1291785/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt34 : ((-78103527/78125000) ≤ Real.cos (3241/1024) ∧ Real.cos (3241/1024) ≤ (-1999450291/2000000000)) ∧ ((-14652663/625000000) ≤ Real.sin (3241/1024) ∧ Real.sin (3241/1024) ≤ (-234442607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp35 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt37 : ((-232261411/312500000) ≤ Real.cos (4933/2048) ∧ Real.cos (4933/2048) ≤ (-7432365151/10000000000)) ∧ ((3345143803/5000000000) ≤ Real.sin (4933/2048) ∧ Real.sin (4933/2048) ≤ (6690287607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp38 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt40 : ((2497251833/2500000000) ≤ Real.cos (3241/512) ∧ Real.cos (3241/512) ≤ (9989007333/10000000000)) ∧ ((468756339/10000000000) ≤ Real.sin (3241/512) ∧ Real.sin (3241/512) ≤ (23437817/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((-9985844827/10000000000) ≤ Real.cos (6325/2048) ∧ Real.cos (6325/2048) ≤ (-4992922413/5000000000)) ∧ ((265943183/5000000000) ≤ Real.sin (6325/2048) ∧ Real.sin (6325/2048) ≤ (531886367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((379358559/500000000) ≤ Real.cos (11415/2048) ∧ Real.cos (11415/2048) ≤ (7587171181/10000000000)) ∧ ((-1302840489/2000000000) ≤ Real.sin (11415/2048) ∧ Real.sin (11415/2048) ≤ (-1628550611/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((1782372893/10000000000) ≤ Real.cos (1425/1024) ∧ Real.cos (1425/1024) ≤ (891186447/5000000000)) ∧ ((2459968837/2500000000) ≤ Real.sin (1425/1024) ∧ Real.sin (1425/1024) ≤ (9839875349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 8 8 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((7:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3056747/16777216) :=
  rpow_hi 7 (by norm_num) (7/8) 7 8 (3056747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt52 : ((-1995056937/2000000000) ≤ Real.cos (3289/1024) ∧ Real.cos (3289/1024) ≤ (-2493821171/2500000000)) ∧ ((-140526931/2000000000) ≤ Real.sin (3289/1024) ∧ Real.sin (3289/1024) ≤ (-351317327/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 8 (by norm_num) (1) 8 8 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((8:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 8 (by norm_num) (7/8) 7 8 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((-4976646491/5000000000) ≤ Real.cos (829/256) ∧ Real.cos (829/256) ≤ (-9953292981/10000000000)) ∧ ((-19307603/200000000) ≤ Real.sin (829/256) ∧ Real.sin (829/256) ≤ (-965380149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (8760001/16777216) ≤ (((2:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (15/16) 15 16 (8760001/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 14 16 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((-8155145529/10000000000) ≤ Real.cos (2585/1024) ∧ Real.cos (2585/1024) ≤ (-1019393191/1250000000)) ∧ ((578736567/1000000000) ≤ Real.sin (2585/1024) ∧ Real.sin (2585/1024) ≤ (5787365671/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (2994943/8388608) ≤ (((3:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (15/16) 15 16 (2994943/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 14 16 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((613411223/625000000) ≤ Real.cos (395/2048) ∧ Real.cos (395/2048) ≤ (9814579569/10000000000)) ∧ ((1916775389/10000000000) ≤ Real.sin (395/2048) ∧ Real.sin (395/2048) ≤ (191677539/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (2286959/8388608) ≤ (((4:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (15/16) 15 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 14 16 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt64 : ((-9931973333/10000000000) ≤ Real.cos (6673/2048) ∧ Real.cos (6673/2048) ≤ (-2482993333/2500000000)) ∧ ((-1164433653/10000000000) ≤ Real.sin (6673/2048) ∧ Real.sin (6673/2048) ≤ (-291108413/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (927631/4194304) ≤ (((5:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (15/16) 15 16 (927631/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 14 16 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((2168939017/2500000000) ≤ Real.cos (5901/1024) ∧ Real.cos (5901/1024) ≤ (8675756069/10000000000)) ∧ ((-99461061/200000000) ≤ Real.sin (5901/1024) ∧ Real.sin (5901/1024) ≤ (-4973053049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (3127539/16777216) ≤ (((6:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (15/16) 15 16 (3127539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 14 16 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((-64701177/2500000000) ≤ Real.cos (1635/1024) ∧ Real.cos (1635/1024) ≤ (-258804707/10000000000)) ∧ ((1999330089/2000000000) ≤ Real.sin (1635/1024) ∧ Real.sin (1635/1024) ≤ (4998325223/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (676675/4194304) ≤ (((7:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (15/16) 15 16 (676675/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((7:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3056747/16777216) :=
  rpow_hi 7 (by norm_num) (7/8) 14 16 (3056747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((-4791848451/5000000000) ≤ Real.cos (7027/2048) ∧ Real.cos (7027/2048) ≤ (-9583696901/10000000000)) ∧ ((-713825683/2500000000) ≤ Real.sin (7027/2048) ∧ Real.sin (7027/2048) ≤ (-2855302731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (1194105/8388608) ≤ (((8:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (15/16) 15 16 (1194105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((8:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 8 (by norm_num) (7/8) 14 16 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 16 16 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((2:ℕ)):ℝ)^(-((15/16):ℝ)) ≤ (4380003/8388608) :=
  rpow_hi 2 (by norm_num) (15/16) 15 16 (4380003/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 16 16 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((3:ℕ)):ℝ)^(-((15/16):ℝ)) ≤ (5989891/16777216) :=
  rpow_hi 3 (by norm_num) (15/16) 15 16 (5989891/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 16 16 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((4:ℕ)):ℝ)^(-((15/16):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 4 (by norm_num) (15/16) 15 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 16 16 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((5:ℕ)):ℝ)^(-((15/16):ℝ)) ≤ (3710529/16777216) :=
  rpow_hi 5 (by norm_num) (15/16) 15 16 (3710529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 16 16 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((6:ℕ)):ℝ)^(-((15/16):ℝ)) ≤ (390943/2097152) :=
  rpow_hi 6 (by norm_num) (15/16) 15 16 (390943/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 16 16 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((7:ℕ)):ℝ)^(-((15/16):ℝ)) ≤ (2706705/16777216) :=
  rpow_hi 7 (by norm_num) (15/16) 15 16 (2706705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((-2474802373/2500000000) ≤ Real.cos (6725/2048) ∧ Real.cos (6725/2048) ≤ (-9899209491/10000000000)) ∧ ((-1416210243/10000000000) ≤ Real.sin (6725/2048) ∧ Real.sin (6725/2048) ≤ (-708105121/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (25/32) 25 32 (9762029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 24 32 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((-8554254031/10000000000) ≤ Real.cos (5319/2048) ∧ Real.cos (5319/2048) ≤ (-855425403/1000000000)) ∧ ((517926037/1000000000) ≤ Real.sin (5319/2048) ∧ Real.sin (5319/2048) ≤ (5179260371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (25/32) 25 32 (888953/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 24 32 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((9598919667/10000000000) ≤ Real.cos (291/1024) ∧ Real.cos (291/1024) ≤ (2399729917/2500000000)) ∧ ((2803701343/10000000000) ≤ Real.sin (291/1024) ∧ Real.sin (291/1024) ≤ (87615667/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (25/32) 25 32 (5680157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 24 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-390124947/400000000) ≤ Real.cos (3445/1024) ∧ Real.cos (3445/1024) ≤ (-4876561837/5000000000)) ∧ ((-552074417/2500000000) ≤ Real.sin (3445/1024) ∧ Real.sin (3445/1024) ≤ (-2208297667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (25/32) 25 32 (4771439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 24 32 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((9201527427/10000000000) ≤ Real.cos (3011/512) ∧ Real.cos (3011/512) ≤ (2300381857/2500000000)) ∧ ((-31324769/80000000) ≤ Real.sin (3011/512) ∧ Real.sin (3011/512) ≤ (-978899031/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (25/32) 25 32 (2068993/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 24 32 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((-192112209/1250000000) ≤ Real.cos (3533/2048) ∧ Real.cos (3533/2048) ≤ (-1536897671/10000000000)) ∧ ((617574469/625000000) ≤ Real.sin (3533/2048) ∧ Real.sin (3533/2048) ≤ (1976238301/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (25/32) 25 32 (3668485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 24 32 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((-2275772139/2500000000) ≤ Real.cos (1827/512) ∧ Real.cos (1827/512) ≤ (-1820617711/2000000000)) ∧ ((-4139296891/10000000000) ≤ Real.sin (1827/512) ∧ Real.sin (1827/512) ≤ (-413929689/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (25/32) 25 32 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 24 32 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((2315362609/5000000000) ≤ Real.cos (10637/2048) ∧ Real.cos (10637/2048) ≤ (4630725219/10000000000)) ∧ ((-8863203933/10000000000) ≤ Real.sin (10637/2048) ∧ Real.sin (10637/2048) ≤ (-2215800983/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (25/32) 25 32 (753629/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 24 32 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((9342143627/10000000000) ≤ Real.cos (747/2048) ∧ Real.cos (747/2048) ≤ (2335535907/2500000000)) ∧ ((3567121031/10000000000) ≤ Real.sin (747/2048) ∧ Real.sin (747/2048) ≤ (445890129/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (25/32) 25 32 (10845/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 24 32 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((-4935614839/5000000000) ≤ Real.cos (6763/2048) ∧ Real.cos (6763/2048) ≤ (-9871229677/10000000000)) ∧ ((-799816333/5000000000) ≤ Real.sin (6763/2048) ∧ Real.sin (6763/2048) ≤ (-319926533/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-8699891109/10000000000) ≤ Real.cos (2689/1024) ∧ Real.cos (2689/1024) ≤ (-2174972777/2500000000)) ∧ ((4930709351/10000000000) ≤ Real.sin (2689/1024) ∧ Real.sin (2689/1024) ≤ (616338669/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((9489832147/10000000000) ≤ Real.cos (657/2048) ∧ Real.cos (657/2048) ≤ (2372458037/2500000000)) ∧ ((394158237/1250000000) ≤ Real.sin (657/2048) ∧ Real.sin (657/2048) ≤ (3153265897/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-1930108699/2000000000) ≤ Real.cos (6977/2048) ∧ Real.cos (6977/2048) ≤ (-4825271747/5000000000)) ∧ ((-163781131/625000000) ≤ Real.sin (6977/2048) ∧ Real.sin (6977/2048) ≤ (-524099619/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((9376594703/10000000000) ≤ Real.cos (12141/2048) ∧ Real.cos (12141/2048) ≤ (586037169/625000000)) ∧ ((-434444181/1250000000) ≤ Real.sin (12141/2048) ∧ Real.sin (12141/2048) ≤ (-3475553447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-1020630171/5000000000) ≤ Real.cos (1819/1024) ∧ Real.cos (1819/1024) ≤ (-2041260341/10000000000)) ∧ ((1957889233/2000000000) ≤ Real.sin (1819/1024) ∧ Real.sin (1819/1024) ≤ (4894723083/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-110790307/125000000) ≤ Real.cos (1855/512) ∧ Real.cos (1855/512) ≤ (-8863224559/10000000000)) ∧ ((-4630685739/10000000000) ≤ Real.sin (1855/512) ∧ Real.sin (1855/512) ≤ (-2315342869/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((2568810529/5000000000) ≤ Real.cos (2689/512) ∧ Real.cos (2689/512) ≤ (5137621059/10000000000)) ∧ ((-8579326889/10000000000) ≤ Real.sin (2689/512) ∧ Real.sin (2689/512) ≤ (-1072415861/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((9107163293/10000000000) ≤ Real.cos (109/256) ∧ Real.cos (109/256) ≤ (4553581647/5000000000)) ∧ ((258145253/625000000) ≤ Real.sin (109/256) ∧ Real.sin (109/256) ≤ (4130324049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-4942822503/5000000000) ≤ Real.cos (843/256) ∧ Real.cos (843/256) ≤ (-1977129001/2000000000)) ∧ ((-1507986349/10000000000) ≤ Real.sin (843/256) ∧ Real.sin (843/256) ≤ (-376996587/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 26 32 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((2:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4881017/8388608) :=
  rpow_hi 2 (by norm_num) (25/32) 25 32 (4881017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((-2156683281/2500000000) ≤ Real.cos (1337/512) ∧ Real.cos (1337/512) ≤ (-8626733123/10000000000)) ∧ ((2528807803/5000000000) ≤ Real.sin (1337/512) ∧ Real.sin (1337/512) ≤ (5057615607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 26 32 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((3:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (7111629/16777216) :=
  rpow_hi 3 (by norm_num) (25/32) 25 32 (7111629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((2386312139/2500000000) ≤ Real.cos (155/512) ∧ Real.cos (155/512) ≤ (9545248557/10000000000)) ∧ ((745328367/2500000000) ≤ Real.sin (155/512) ∧ Real.sin (155/512) ≤ (2981313469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 26 32 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((4:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2840081/8388608) :=
  rpow_hi 4 (by norm_num) (25/32) 25 32 (2840081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-9703432601/10000000000) ≤ Real.cos (3467/1024) ∧ Real.cos (3467/1024) ≤ (-48517163/50000000)) ∧ ((-2417311683/10000000000) ≤ Real.sin (3467/1024) ∧ Real.sin (3467/1024) ≤ (-1208655841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 26 32 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((5:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1192861/4194304) :=
  rpow_hi 5 (by norm_num) (25/32) 25 32 (1192861/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((185815273/200000000) ≤ Real.cos (3023/512) ∧ Real.cos (3023/512) ≤ (9290763651/10000000000)) ∧ ((-924719917/2500000000) ≤ Real.sin (3023/512) ∧ Real.sin (3023/512) ≤ (-3698879667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 26 32 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((6:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4137991/16777216) :=
  rpow_hi 6 (by norm_num) (25/32) 25 32 (4137991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((-1792068943/10000000000) ≤ Real.cos (1793/1024) ∧ Real.cos (1793/1024) ≤ (-896034471/5000000000)) ∧ ((2459528523/2500000000) ≤ Real.sin (1793/1024) ∧ Real.sin (1793/1024) ≤ (9838114093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 26 32 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((7:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1834245/8388608) :=
  rpow_hi 7 (by norm_num) (25/32) 25 32 (1834245/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt142 : ((-8986515871/10000000000) ≤ Real.cos (1841/512) ∧ Real.cos (1841/512) ≤ (-898651587/1000000000)) ∧ ((-548328889/1250000000) ≤ Real.sin (1841/512) ∧ Real.sin (1841/512) ≤ (-4386631111/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp143 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 26 32 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((8:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 8 (by norm_num) (25/32) 25 32 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt145 : ((39072839/80000000) ≤ Real.cos (1337/256) ∧ Real.cos (1337/256) ≤ (1221026219/2500000000)) ∧ ((-545383751/625000000) ≤ Real.sin (1337/256) ∧ Real.sin (1337/256) ≤ (-1745228003/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (13/16) 26 32 (2814475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((9:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (3014521/16777216) :=
  rpow_hi 9 (by norm_num) (25/32) 25 32 (3014521/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt148 : ((9228010349/10000000000) ≤ Real.cos (405/1024) ∧ Real.cos (405/1024) ≤ (184560207/200000000)) ∧ ((3852768483/10000000000) ≤ Real.sin (405/1024) ∧ Real.sin (405/1024) ≤ (963192121/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (13/16) 26 32 (2583565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((10:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2776325/16777216) :=
  rpow_hi 10 (by norm_num) (25/32) 25 32 (2776325/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((-1406498271/10000000000) ≤ Real.cos (1753/1024) ∧ Real.cos (1753/1024) ≤ (-140649827/1000000000)) ∧ ((9900594053/10000000000) ≤ Real.sin (1753/1024) ∧ Real.sin (1753/1024) ≤ (4950297027/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (13/16) 26 32 (1195523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((11:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1288553/8388608) :=
  rpow_hi 11 (by norm_num) (25/32) 25 32 (1288553/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt154 : ((-123009009/125000000) ≤ Real.cos (425/128) ∧ Real.cos (425/128) ≤ (-9840720719/10000000000)) ∧ ((-1777699561/10000000000) ≤ Real.sin (425/128) ∧ Real.sin (425/128) ≤ (-44442489/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-8838308341/10000000000) ≤ Real.cos (5437/2048) ∧ Real.cos (5437/2048) ≤ (-441915417/500000000)) ∧ ((2339033223/5000000000) ≤ Real.sin (5437/2048) ∧ Real.sin (5437/2048) ≤ (4678066447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((9368019193/10000000000) ≤ Real.cos (183/512) ∧ Real.cos (183/512) ≤ (4684009597/5000000000)) ∧ ((1749301031/5000000000) ≤ Real.sin (183/512) ∧ Real.sin (183/512) ≤ (3498602063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-74457427/78125000) ≤ Real.cos (883/256) ∧ Real.cos (883/256) ≤ (-1906110131/2000000000)) ∧ ((-302797031/1000000000) ≤ Real.sin (883/256) ∧ Real.sin (883/256) ≤ (-3027970309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((9529152067/10000000000) ≤ Real.cos (12237/2048) ∧ Real.cos (12237/2048) ≤ (2382288017/2500000000)) ∧ ((-379046107/1250000000) ≤ Real.sin (12237/2048) ∧ Real.sin (12237/2048) ≤ (-606473771/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-1270129301/5000000000) ≤ Real.cos (3743/2048) ∧ Real.cos (3743/2048) ≤ (-2540258601/10000000000)) ∧ ((9671974267/10000000000) ≤ Real.sin (3743/2048) ∧ Real.sin (3743/2048) ≤ (2417993567/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-8596859723/10000000000) ≤ Real.cos (1883/512) ∧ Real.cos (1883/512) ≤ (-4298429861/5000000000)) ∧ ((-5108228941/10000000000) ≤ Real.sin (1883/512) ∧ Real.sin (1883/512) ≤ (-255411447/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((351446179/625000000) ≤ Real.cos (5437/1024) ∧ Real.cos (5437/1024) ≤ (1124627773/2000000000)) ∧ ((-8269238739/10000000000) ≤ Real.sin (5437/1024) ∧ Real.sin (5437/1024) ≤ (-4134619369/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((442027493/500000000) ≤ Real.cos (249/512) ∧ Real.cos (249/512) ≤ (8840549861/10000000000)) ∧ ((1168457267/2500000000) ≤ Real.sin (249/512) ∧ Real.sin (249/512) ≤ (4673829069/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-1168319973/5000000000) ≤ Real.cos (925/512) ∧ Real.cos (925/512) ≤ (-467327989/2000000000)) ∧ ((4861587029/5000000000) ≤ Real.sin (925/512) ∧ Real.sin (925/512) ≤ (9723174059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp164 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (25/32) 25 32 (2577101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((11:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (2777639/16777216) :=
  rpow_hi 11 (by norm_num) (3/4) 24 32 (2777639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt166 : ((-9806044037/10000000000) ≤ Real.cos (3419/1024) ∧ Real.cos (3419/1024) ≤ (-2451511009/2500000000)) ∧ ((-1959974581/10000000000) ≤ Real.sin (3419/1024) ∧ Real.sin (3419/1024) ≤ (-97998729/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-1794309749/2000000000) ≤ Real.cos (5497/2048) ∧ Real.cos (5497/2048) ≤ (-1121443593/1250000000)) ∧ ((2208580603/5000000000) ≤ Real.sin (5497/2048) ∧ Real.sin (5497/2048) ≤ (4417161207/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((184672883/200000000) ≤ Real.cos (807/2048) ∧ Real.cos (807/2048) ≤ (9233644151/10000000000)) ∧ ((3839246761/10000000000) ≤ Real.sin (807/2048) ∧ Real.sin (807/2048) ≤ (1919623381/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((-4696680833/5000000000) ≤ Real.cos (7151/2048) ∧ Real.cos (7151/2048) ≤ (-1878672333/2000000000)) ∧ ((-34299791/100000000) ≤ Real.sin (7151/2048) ∧ Real.sin (7151/2048) ≤ (-3429979099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((1207754379/1250000000) ≤ Real.cos (6167/1024) ∧ Real.cos (6167/1024) ≤ (9662035033/10000000000)) ∧ ((-64445127/250000000) ≤ Real.sin (6167/1024) ∧ Real.sin (6167/1024) ≤ (-2577805079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((-3032581091/10000000000) ≤ Real.cos (481/256) ∧ Real.cos (481/256) ≤ (-303258109/1000000000)) ∧ ((9529084527/10000000000) ≤ Real.sin (481/256) ∧ Real.sin (481/256) ≤ (595567783/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-8302069511/10000000000) ≤ Real.cos (7645/2048) ∧ Real.cos (7645/2048) ≤ (-830206951/1000000000)) ∧ ((-5574553063/10000000000) ≤ Real.sin (7645/2048) ∧ Real.sin (7645/2048) ≤ (-2787276531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((6093866651/10000000000) ≤ Real.cos (10993/2048) ∧ Real.cos (10993/2048) ≤ (1523466663/2500000000)) ∧ ((-7928731881/10000000000) ≤ Real.sin (10993/2048) ∧ Real.sin (10993/2048) ≤ (-198218297/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((4270768771/5000000000) ≤ Real.cos (35/64) ∧ Real.cos (35/64) ≤ (8541537543/10000000000)) ∧ ((5200205419/10000000000) ≤ Real.sin (35/64) ∧ Real.sin (35/64) ≤ (260010271/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((-2948713321/10000000000) ≤ Real.cos (1915/1024) ∧ Real.cos (1915/1024) ≤ (-73717833/250000000)) ∧ ((9555369681/10000000000) ≤ Real.sin (1915/1024) ∧ Real.sin (1915/1024) ≤ (4777684841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((-1995973209/2000000000) ≤ Real.cos (197/64) ∧ Real.cos (197/64) ≤ (-2494966511/2500000000)) ∧ ((634250527/10000000000) ≤ Real.sin (197/64) ∧ Real.sin (197/64) ≤ (19820329/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (2407737/16777216) ≤ (((12:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (25/32) 25 32 (2407737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((12:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1301081/8388608) :=
  rpow_hi 12 (by norm_num) (3/4) 24 32 (1301081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (1214047286749113021/128000000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (209803/65536) (212213/65536) hx2r (by norm_num)
  have hd2 := dtrig _ (3297/1024) (1205/65536) (by norm_num) hx2
  have hc2r : (-9983842733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953454019/10000000000) := cos_encl2 _ (3297/1024) (isub (-9983842733/10000000000) (-9953454019/10000000000) (imul_py (-2492372747/2500000000) (-2491951441/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2870349/2000000000) (2870349/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1882523/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119420989/2000000000) := sin_encl2 _ (3297/1024) (iadd (-1882523/19531250) (-119420989/2000000000) (imul_py (-195136083/2500000000) (-780412389/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-45826861/2500000000) (45826861/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9983842733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953454019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1882523/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-119420989/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1136948967/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1356789393/2500000000) := imul_px (-1136948967/2000000000) (-1356789393/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-548811871/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-325573677/10000000000) := imul_px (-548811871/10000000000) (-325573677/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (863051033/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1143210607/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-548811871/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-325573677/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (1924219423600562267/128000000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586409/1048576) (2647255/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5111/2048) (30423/1048576) (by norm_num) hx3
  have hc3r : (-4079858571/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1561407931/2000000000) := cos_encl2 _ (5111/2048) (isub (-4079858571/5000000000) (-1561407931/2000000000) (imul_py (-7985058837/10000000000) (-199542449/250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-34931661/2000000000) (34931661/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (90400949/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (312577281/500000000) := sin_encl2 _ (5111/2048) (iadd (90400949/156250000) (312577281/500000000) (imul_nn (6017336309/10000000000) (6019870047/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-231675573/10000000000) (231675573/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4079858571/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1561407931/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (90400949/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (312577281/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3342059803/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-746354457/2500000000) := imul_px (-3342059803/10000000000) (-746354457/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2212441011/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2560510243/10000000000) := imul_nn (2212441011/10000000000) (2560510243/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (486597681/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7937123/50000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (83181457/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1117468283/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (2428094573499854937/128000000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31315/262144) (50605/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (5/32) (9645/262144) (by norm_num) hx4
  have hc4r : (1962847343/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9935432883/10000000000) := cos_encl2 _ (5/32) (isub (1962847343/2000000000) (9935432883/10000000000) (imul_nn (9871491759/10000000000) (9878177839/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-14313761/2500000000) (14313761/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (595825631/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1919595307/10000000000) := sin_encl2 _ (5/32) (iadd (595825631/5000000000) (1919595307/10000000000) (imul_nn (1555096641/10000000000) (194518741/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-363445379/10000000000) (363445379/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1962847343/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9935432883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (595825631/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1919595307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2917788769/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (322116717/1000000000) := imul_nn (2917788769/10000000000) (322116717/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (177139943/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (622352087/10000000000) := imul_nn (177139943/5000000000) (622352087/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3890984131/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (480859177/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1008954513/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2857288653/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (5637861007253384001/256000000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (831871/262144) (854145/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3293/1024) (11137/262144) (by norm_num) hx5
  have hc5r : (-10003970059/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4965979029/5000000000) := cos_encl2 _ (3293/1024) (isub (-10003970059/10000000000) (-4965979029/5000000000) (imul_py (-124655799/125000000) (-9963464197/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-31506139/10000000000) (31506139/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-145658517/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317252909/10000000000) := sin_encl2 _ (3293/1024) (iadd (-145658517/1250000000) (-317252909/10000000000) (imul_py (-46349697/625000000) (-740925893/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-52959123/1250000000) (52959123/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10003970059/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4965979029/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-145658517/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-317252909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2705574259/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2429046717/10000000000) := imul_px (-2705574259/10000000000) (-2429046717/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-315146833/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-9698769/1250000000) := imul_px (-315146833/10000000000) (-9698769/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (74088117/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2379545053/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1702762193/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2779698501/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (6276533420702604863/256000000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5943349/1048576) (6042571/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11705/2048) (49611/1048576) (by norm_num) hx6
  have hc6r : (8166679849/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (54281461/62500000) := cos_encl2 _ (11705/2048) (isub (8166679849/10000000000) (54281461/62500000) (imul_nn (4210569427/5000000000) (1686114951/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-50891801/2000000000) (50891801/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-288855417/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973341637/10000000000) := sin_encl2 _ (11705/2048) (iadd (-288855417/500000000) (-4973341637/10000000000) (imul_py (-5378234777/10000000000) (-6715269/12500000) pt12.2 hd6.1 (by norm_num)) (imul_px (-398873563/10000000000) (398873563/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8166679849/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (54281461/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-288855417/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4973341637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1702796783/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (202546129/1000000000) := imul_nn (1702796783/10000000000) (202546129/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-673647889/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1036968547/10000000000) := imul_px (-673647889/5000000000) (-1036968547/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (577641331/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4405006343/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (71093283/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (871364977/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (6816523252137489637/256000000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566463/1048576) (1674497/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3165/2048) (54017/1048576) (by norm_num) hx7
  have hc7r : (-261482639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (76881471/1000000000) := cos_encl2 _ (3165/2048) (isub (-261482639/10000000000) (76881471/1000000000) (imul_nn (253497631/10000000000) (6345861/250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-51498027/1000000000) (51498027/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9970437189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1251231759/1250000000) := sin_encl2 _ (3165/2048) (iadd (9970437189/10000000000) (1251231759/1250000000) (imul_nn (311984793/312500000) (1999355577/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-13076187/10000000000) (13076187/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-261482639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (76881471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9970437189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1251231759/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-26901163/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (158190309/10000000000) := imul_px (-26901163/5000000000) (158190309/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (56767937/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (205961447/1000000000) := imul_nn (56767937/312500000) (205961447/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (2834404329/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1140799163/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2172040399/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (475293053/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (7284283720501190203/256000000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3598127/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6915/2048) (57647/1048576) (by norm_num) hx8
  have hc8r : (-1970676287/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9582803283/10000000000) := cos_encl2 _ (6915/2048) (isub (-1970676287/2000000000) (-9582803283/10000000000) (imul_py (-9725440931/10000000000) (-9710743787/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-15992563/1250000000) (15992563/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-572371443/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1788999661/10000000000) := sin_encl2 _ (6915/2048) (iadd (-572371443/2000000000) (-1788999661/10000000000) (imul_py (-581796717/2500000000) (-290458751/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-534670347/10000000000) (534670347/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1970676287/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9582803283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-572371443/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1788999661/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1818967647/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-155341827/1000000000) := imul_px (-1818967647/10000000000) (-155341827/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-528308553/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-145002703/5000000000) := imul_px (-528308553/10000000000) (-145002703/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (507718341/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1504889191/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (821865923/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1756169509/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-564333447/10000000000) (-25385917/2000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (11246079407/5000000000) (24123320619/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1818967647/1250000000) (-155341827/125000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7376084191/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (35692365493/10000000000) := iadd (7376084191/10000000000) (35692365493/10000000000) (iadd (21927825367/10000000000) (48119711653/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2778964607/2000000000) (41343303439/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-329281783/5000000000) (-2568331/125000000) hM hI8 (by norm_num)
  have f3 := icmul (-528308553/1250000000) (-145002703/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (16420332763/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (46228335429/10000000000) := isub (16420332763/10000000000) (46228335429/10000000000) (isub (2820057903/2000000000) (8400373401/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (194177283/10000000000) (170528217/5000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-1814254909/2500000000) (-3968316161/10000000000) hT hi8 (by norm_num)
  have hY := iadd (-7062842353/10000000000) (-3627259727/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-390405257/156250000) (-2125634453/1000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (1450027/400000000) (49528927/5000000000) hM hi8 (by norm_num)
  have hYI := isub (-12542497151/5000000000) (-4258519041/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1888507728577/10000000000) (-37468460083/200000000) hm hsq (by norm_num)
  have hwi := imul_nn (85522460937/10000000000) (51511230469/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (18188809513/625000000) (17175672297/500000000) hw hr8 (by norm_num)
  have g2 := imul_px (-5442764727/10000000000) (-3100247/12500000) hwi hi8 (by norm_num)
  have hZ := iadd (285578187481/10000000000) (17051662417/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-18739452337/10000000000) (-13285215331/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (13582569973/2500000000) (49885739271/5000000000) hw hi8 (by norm_num)
  have hZI := isub (-118510930879/10000000000) (-67615495223/10000000000) g3 g4 (by norm_num)
  have hPR2 : (304112171/250000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (42776216341/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25832141501/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (11613300901/2000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (304112171/250000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (25832141501/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (13/16) (7/8) (7033/512) (3097131/16777216) (304112171/250000000) (25832141501/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (2437452060435772731/256000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (424415/131072) (429217/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6669/2048) (2401/131072) (by norm_num) hx2
  have hc2r : (-995520359/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-991158701/1000000000) := cos_encl2 _ (6669/2048) (isub (-995520359/1000000000) (-991158701/1000000000) (imul_py (-155222323/156250000) (-1241570241/1250000000) pt21.1 hd2.1 (by norm_num)) (imul_nx (-10487459/5000000000) (10487459/5000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1327010011/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-481431997/5000000000) := sin_encl2 _ (6669/2048) (iadd (-1327010011/10000000000) (-481431997/5000000000) (imul_py (-1145033059/10000000000) (-572420473/5000000000) pt21.2 hd2.1 (by norm_num)) (imul_nx (-22747119/1250000000) (22747119/1250000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-995520359/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-991158701/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1327010011/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-481431997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1133687573/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5404329431/10000000000) := imul_px (-1133687573/2000000000) (-5404329431/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-755592161/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-525005149/10000000000) := imul_px (-755592161/10000000000) (-525005149/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (866312427/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4595670569/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-755592161/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-525005149/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (3863270113098131437/256000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323579/524288) (1354181/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2615/1024) (15301/524288) (by norm_num) hx3
  have hc3r : (-848302969/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077886761/5000000000) := cos_encl2 _ (2615/1024) (isub (-848302969/1000000000) (-4077886761/5000000000) (imul_py (-4160586723/5000000000) (-4158814883/5000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-40464061/2500000000) (40464061/2500000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1325196569/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1157768809/2000000000) := sin_encl2 _ (2615/1024) (iadd (1325196569/2500000000) (1157768809/2000000000) (imul_nn (5543634243/10000000000) (2772998039/5000000000) pt22.2 hd3.1 (by norm_num)) (imul_nx (-242847967/10000000000) (242847967/10000000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-848302969/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4077886761/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1325196569/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1157768809/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3474482269/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-19492337/62500000) := imul_px (-3474482269/10000000000) (-19492337/62500000) hp3 hc3 (by norm_num)
  have hi3 : (2027024653/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (237099677/1000000000) := imul_nn (2027024653/10000000000) (237099677/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (428539933/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1476896649/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (317858123/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1845991621/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (4874904120874815807/256000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (50551/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (235/1024) (9609/262144) (by norm_num) hx4
  have hc4r : (4823946771/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2455301319/2500000000) := cos_encl2 _ (235/1024) (isub (4823946771/5000000000) (2455301319/2500000000) (imul_nn (389251137/400000000) (9737820393/10000000000) pt23.1 hd4.1 (by norm_num)) (imul_px (-83384883/10000000000) (83384883/10000000000) pt23.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (191635833/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1315887249/5000000000) := sin_encl2 _ (235/1024) (iadd (191635833/1000000000) (1315887249/5000000000) (imul_nn (1136651143/5000000000) (1137415271/5000000000) pt23.2 hd4.1 (by norm_num)) (imul_px (-89235989/2500000000) (89235989/2500000000) pt23.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4823946771/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2455301319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (191635833/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1315887249/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2868334669/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (398016679/1250000000) := imul_nn (2868334669/10000000000) (398016679/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (569736493/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (106655967/1250000000) := imul_nn (569736493/10000000000) (106655967/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (745082907/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4661030081/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (368233797/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2699239357/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (11319176838142463511/512000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (106765/32768) (109555/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (845/256) (1395/32768) (by norm_num) hx5
  have hc5r : (-9941046239/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797131047/10000000000) := cos_encl2 _ (845/256) (isub (-9941046239/10000000000) (-9797131047/10000000000) (imul_py (-4936781149/5000000000) (-2466153747/2500000000) pt24.1 hd5.1 (by norm_num)) (imul_nx (-67483941/10000000000) (67483941/10000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-501377163/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1163397173/10000000000) := sin_encl2 _ (845/256) (iadd (-501377163/2500000000) (-1163397173/10000000000) (imul_py (-317034229/2000000000) (-39593367/250000000) pt24.2 hd5.1 (by norm_num)) (imul_nx (-420337507/10000000000) (420337507/10000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9941046239/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9797131047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-501377163/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1163397173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2688556509/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1198036121/5000000000) := imul_px (-2688556509/10000000000) (-1198036121/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-542389927/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-284530609/10000000000) := imul_px (-542389927/10000000000) (-284530609/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (518429013/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2264957839/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (649389529/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (603677187/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (12601444347074341993/512000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6042563/1048576) (6142013/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11899/2048) (49725/1048576) (by norm_num) hx6
  have hc6r : (4337691947/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4558782521/5000000000) := cos_encl2 _ (11899/2048) (isub (4337691947/5000000000) (4558782521/5000000000) (imul_nn (2222867517/2500000000) (2225369717/2500000000) pt25.1 hd6.1 (by norm_num)) (imul_nx (-108043087/5000000000) (108043087/5000000000) pt25.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4978838539/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4129472811/10000000000) := sin_encl2 _ (11899/2048) (iadd (-4978838539/10000000000) (-4129472811/10000000000) (imul_py (-284794841/625000000) (-2275796947/5000000000) pt25.2 hd6.1 (by norm_num)) (imul_px (-422121083/10000000000) (422121083/10000000000) pt25.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4337691947/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4558782521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4978838539/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4129472811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (5652701/31250000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1063166567/5000000000) := imul_nn (5652701/31250000) (1063166567/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-58056451/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-861017347/10000000000) := imul_px (-58056451/500000000) (-861017347/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1422861173/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4391290973/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (68825019/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1553691401/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (13685586078299447507/512000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (209311/131072) (222817/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (211/128) (6753/131072) (by norm_num) hx7
  have hc7r : (-257858563/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-130470787/5000000000) := cos_encl2 _ (211/128) (isub (-257858563/2000000000) (-130470787/5000000000) (imul_py (-775631913/10000000000) (-193650619/2500000000) pt26.1 hd7.1 (by norm_num)) (imul_px (-256830451/5000000000) (256830451/5000000000) pt26.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9916680573/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5004917973/5000000000) := sin_encl2 _ (211/128) (iadd (9916680573/10000000000) (5004917973/5000000000) (imul_nn (9956642139/10000000000) (498493719/500000000) pt26.2 hd7.1 (by norm_num)) (imul_nx (-19980783/5000000000) (19980783/5000000000) pt26.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-257858563/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-130470787/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9916680573/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5004917973/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-132641601/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-11885629/2500000000) := imul_px (-132641601/5000000000) (-11885629/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (903389871/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (102980537/500000000) := imul_nn (903389871/5000000000) (102980537/500000000) hp7 hs7 (by norm_num)
  have hS7 : (322554893/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4343748457/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (97221489/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3613302141/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (14624712362627710733/512000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (899381/262144) (928203/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7139/2048) (14411/262144) (by norm_num) hx8
  have hc8r : (-9598827221/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1151693063/1250000000) := cos_encl2 _ (7139/2048) (isub (-9598827221/10000000000) (-1151693063/1250000000) (imul_py (-4706648919/5000000000) (-9399073887/10000000000) pt27.1 hd8.1 (by norm_num)) (imul_nx (-185529383/10000000000) (185529383/10000000000) pt27.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3892364199/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-713074701/2500000000) := sin_encl2 _ (7139/2048) (iadd (-3892364199/10000000000) (-713074701/2500000000) (imul_py (-3374881307/10000000000) (-52652839/156250000) pt27.2 hd8.1 (by norm_num)) (imul_nx (-129370723/2500000000) (129370723/2500000000) pt27.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9598827221/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1151693063/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3892364199/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-713074701/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-70879043/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-746779827/5000000000) := imul_px (-70879043/400000000) (-746779827/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-718543639/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-92474257/2000000000) := imul_px (-718543639/10000000000) (-92474257/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (808463069/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2850188803/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1225886141/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (393866357/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp29 rp30 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (3863270113099763093/128000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5294193/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10459/2048) (60815/1048576) (by norm_num) hx9
  have hc9r : (660399001/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1094824169/2500000000) := cos_encl2 _ (10459/2048) (isub (660399001/2000000000) (1094824169/2500000000) (imul_nn (1918706697/5000000000) (3843878287/10000000000) pt28.1 hd9.1 (by norm_num)) (imul_nx (-535418389/10000000000) (535418389/10000000000) pt28.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4727326583/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4496627209/5000000000) := sin_encl2 _ (10459/2048) (iadd (-4727326583/5000000000) (-4496627209/5000000000) (imul_py (-2307929263/2500000000) (-2304047633/2500000000) pt28.2 hd9.1 (by norm_num)) (imul_px (-111468057/5000000000) (111468057/5000000000) pt28.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (660399001/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1094824169/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4727326583/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4496627209/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (96570331/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (734653647/10000000000) := imul_nn (96570331/2000000000) (734653647/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1586075559/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-263017223/2000000000) := imul_px (-1586075559/10000000000) (-263017223/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (322828681/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (71696849/200000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-180094709/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1835844741/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291785/8388608) := rpow_mid 10 (by norm_num) rp32 rp33 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (1619408095902054263/51200000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (350977/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (561/2048) (63745/1048576) (by norm_num) hx10
  have hc10r : (2361230979/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4895806783/5000000000) := cos_encl2 _ (561/2048) (isub (2361230979/2500000000) (4895806783/5000000000) (imul_nn (9609374051/10000000000) (9627163431/10000000000) pt31.1 hd10.1 (by norm_num)) (imul_px (-32890027/2000000000) (32890027/2000000000) pt31.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (528719101/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3290383477/10000000000) := sin_encl2 _ (561/2048) (iadd (528719101/2500000000) (3290383477/10000000000) (imul_nn (675032657/2500000000) (2705129253/10000000000) pt31.2 hd10.1 (by norm_num)) (imul_px (-36578389/625000000) (36578389/625000000) pt31.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2361230979/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4895806783/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (528719101/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3290383477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (31487483/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1507837717/10000000000) := imul_nn (31487483/250000000) (1507837717/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (282022959/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (506695273/10000000000) := imul_nn (282022959/10000000000) (506695273/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (637703511/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5092680167/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-78166459/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1171270007/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-238719383/2500000000) (-63770351/2000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-1077842189/10000000000) (16150715331/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (31487483/25000000) (1507837717/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (10562273479/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (47060956077/10000000000) := iadd (10562273479/10000000000) (47060956077/10000000000) (iadd (-2032719721/10000000000) (31982578907/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17519409347/5000000000) (17555821279/2500000000) hT hS10 (by norm_num)
  have f2 := imul_nx (-439226253/10000000000) (3664053/2500000000) hM hI10 (by norm_num)
  have f3 := icmul (282022959/1000000000) (506695273/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (3744651219/1250000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (67842281779/10000000000) := isub (3744651219/1250000000) (67842281779/10000000000) (isub (17512081241/5000000000) (70662511369/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-70679893/2500000000) (-31487483/2000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (3873959903/10000000000) (1746713197/2500000000) hT hi10 (by norm_num)
  have hY := iadd (3591240331/10000000000) (6829415373/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4325223983/2500000000) (519791713/250000000) hT hr10 (by norm_num)
  have v2 := imul_py (-23751341/2500000000) (-35252869/10000000000) hM hi10 (by norm_num)
  have hYI := isub (17336148801/10000000000) (5221668471/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-190302307129/1000000000) (-14749083817/78125000) hm hsq (by norm_num)
  have hwi := imul_nn (85852050781/10000000000) (5295/512) hT h2s (by norm_num)
  have g1 := imul_py (-143472498161/5000000000) (-29722337661/1250000000) hw hr10 (by norm_num)
  have g2 := imul_nn (2421224939/10000000000) (5240139591/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-284523771383/10000000000) (-232538561697/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10813059957/10000000000) (1559375139/1000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-12053159933/1250000000) (-10648525467/2000000000) hw hi10 (by norm_num)
  have hZI := isub (16013921823/2500000000) (56009515427/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4776534363/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (8665502913/2000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5011917551/2500000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (60107699303/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4776534363/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5011917551/2500000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (13/16) (7/8) (1765/128) (1291785/8388608) (4776534363/10000000000) (5011917551/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (869/64) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (869/64) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp35 rp36 h1 h2
  have hx2r : (301172449952891583/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (301172449952891583/32000000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (820105/262144) (839287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3241/1024) (9591/262144) (by norm_num) hx2
  have hc2r : (-1250728619/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9981982843/10000000000) := cos_encl2 _ (3241/1024) (isub (-1250728619/1250000000) (-9981982843/10000000000) (imul_py (-78103527/78125000) (-9990560339/10000000000) pt34.1 hd2.1 (by norm_num)) (imul_nx (-1072187/1250000000) (1072187/1250000000) pt34.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-600209663/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1643517/125000000) := sin_encl2 _ (3241/1024) (iadd (-600209663/10000000000) (1643517/125000000) (imul_py (-14652663/625000000) (-46857139/2000000000) pt34.2 hd2.1 (by norm_num)) (imul_nx (-73153411/2000000000) (73153411/2000000000) pt34.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1250728619/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9981982843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-600209663/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1643517/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5455718181/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4990990231/10000000000) := imul_px (-5455718181/10000000000) (-4990990231/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-65453343/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (71690737/10000000000) := imul_px (-65453343/2000000000) (71690737/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4544281819/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5009009769/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-65453343/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (71690737/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3r : (477347039425888841/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (477347039425888841/32000000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2464911/1048576) (2586481/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4933/2048) (60785/1048576) (by norm_num) hx3
  have hc3r : (-7820195059/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-281281893/400000000) := cos_encl2 _ (4933/2048) (isub (-7820195059/10000000000) (-281281893/400000000) (imul_py (-232261411/312500000) (-463742327/625000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-387829907/10000000000) (387829907/10000000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6248199061/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121135077/10000000000) := sin_encl2 _ (4933/2048) (iadd (6248199061/10000000000) (7121135077/10000000000) (imul_nn (6679046531/10000000000) (6690287607/10000000000) pt37.2 hd3.1 (by norm_num)) (imul_nx (-43084747/1000000000) (43084747/1000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7820195059/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-281281893/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6248199061/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7121135077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-747612699/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2344014797/10000000000) := imul_px (-747612699/2500000000) (-2344014797/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2082732151/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (108925181/400000000) := imul_nn (2082732151/10000000000) (108925181/400000000) hp3 hs3 (by norm_num)
  have hS3 : (1553831023/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (666248743/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (438866359/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1397410131/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp41 rp42 h1 h2
  have hx4r : (602344899906187251/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (602344899906187251/32000000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6560841/1048576) (6714295/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3241/512) (76727/1048576) (by norm_num) hx4
  have hc4r : (992796553/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10023307439/10000000000) := cos_encl2 _ (3241/512) (isub (992796553/1000000000) (10023307439/10000000000) (imul_nn (2490566409/2500000000) (9989007333/10000000000) pt40.1 hd4.1 (by norm_num)) (imul_px (-17150053/5000000000) (17150053/5000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-263419907/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (149959709/1250000000) := sin_encl2 _ (3241/512) (iadd (-263419907/10000000000) (149959709/1250000000) (imul_nn (18700057/400000000) (23437817/500000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-182730333/2500000000) (182730333/2500000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (992796553/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10023307439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-263419907/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (149959709/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1240995099/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (744987207/2500000000) := imul_nn (1240995099/5000000000) (744987207/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-19578813/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (356666509/10000000000) := imul_px (-19578813/2500000000) (356666509/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4035821221/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (28224719/50000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (209643773/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3151486771/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp44 rp45 h1 h2
  have hx5r : (1398601545904422123/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (1398601545904422123/64000000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3149309/1048576) (3327491/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6325/2048) (89091/1048576) (by norm_num) hx5
  have hc5r : (-5015517957/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1980922119/2000000000) := cos_encl2 _ (6325/2048) (isub (-5015517957/5000000000) (-1980922119/2000000000) (imul_py (-9985844827/10000000000) (-4974900841/5000000000) pt43.1 hd5.1 (by norm_num)) (imul_px (-45191087/10000000000) (45191087/10000000000) pt43.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-159234373/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (55212867/400000000) := sin_encl2 _ (6325/2048) (iadd (-159234373/5000000000) (55212867/400000000) (imul_nn (264983281/5000000000) (531886367/10000000000) pt43.2 hd5.1 (by norm_num)) (imul_nx (-212108827/2500000000) (212108827/2500000000) pt43.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-5015517957/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1980922119/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-159234373/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (55212867/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2453281057/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-99046041/500000000) := imul_px (-2453281057/10000000000) (-99046041/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-77887603/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (337583979/10000000000) := imul_px (-77887603/10000000000) (337583979/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (395635041/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (183201149/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1599262581/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (13956283/40000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp47 rp48 h1 h2
  have hx6r : (1557038978758368149/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (1557038978758368149/64000000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1436333/262144) (1485907/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11415/2048) (24787/262144) (by norm_num) hx6
  have hc6r : (433581523/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (164062419/200000000) := cos_encl2 _ (11415/2048) (isub (433581523/625000000) (164062419/200000000) (imul_nn (7553254137/10000000000) (7587171181/10000000000) pt46.1 hd6.1 (by norm_num)) (imul_nx (-615949769/10000000000) (615949769/10000000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3615803333/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-720959711/1250000000) := sin_encl2 _ (11415/2048) (iadd (-3615803333/5000000000) (-720959711/1250000000) (imul_py (-1302840489/2000000000) (-6485081909/10000000000) pt46.2 hd6.1 (by norm_num)) (imul_px (-717404221/10000000000) (717404221/10000000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (433581523/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (164062419/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3615803333/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-720959711/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (289054073/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (342079479/2000000000) := imul_nn (289054073/2500000000) (342079479/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1507831139/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-961278697/10000000000) := imul_px (-1507831139/10000000000) (-961278697/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (342344557/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (42995363/80000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (45715721/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2527792053/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp50 rp51 h1 h2
  have hx7r : (1690995919528255351/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (1690995919528255351/64000000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (84469/65536) (97931/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (1425/1024) (6731/65536) (by norm_num) hx7
  have hc7r : (381174421/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1396498039/5000000000) := cos_encl2 _ (1425/1024) (isub (381174421/5000000000) (1396498039/5000000000) (imul_nn (886486013/5000000000) (891186447/5000000000) pt49.1 hd7.1 (by norm_num)) (imul_px (-63163949/625000000) (63163949/625000000) pt49.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1920982869/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (125286717/125000000) := sin_encl2 _ (1425/1024) (iadd (1920982869/2000000000) (125286717/125000000) (imul_nn (2446994089/2500000000) (9839875349/10000000000) pt49.2 hd7.1 (by norm_num)) (imul_px (-183062011/10000000000) (183062011/10000000000) pt49.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (381174421/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1396498039/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1920982869/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (125286717/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (170167/15625000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (101774721/2000000000) := imul_nn (170167/15625000) (101774721/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1372129393/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (913071147/5000000000) := imul_nn (1372129393/10000000000) (913071147/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (355957917/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (294164699/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (292712167/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4353934347/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 8 (by norm_num) rp53 rp54 h1 h2
  have hx8r : (1807034699718964969/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (1807034699718964969/64000000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (25413/8192) (27211/8192) hx8r (by norm_num)
  have hd8 := dtrig _ (3289/1024) (899/8192) (by norm_num) hx8
  have hc8r : (-10052392663/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1229763733/1250000000) := cos_encl2 _ (3289/1024) (isub (-10052392663/10000000000) (-1229763733/1250000000) (imul_py (-1995056937/2000000000) (-4957608921/5000000000) pt52.1 hd8.1 (by norm_num)) (imul_nx (-38553989/5000000000) (38553989/5000000000) pt52.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-449333619/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (396296129/10000000000) := sin_encl2 _ (3289/1024) (iadd (-449333619/2500000000) (396296129/10000000000) (imul_py (-140526931/2000000000) (-174600923/2500000000) pt52.2 hd8.1 (by norm_num)) (imul_nx (-1094699821/10000000000) (1094699821/10000000000) pt52.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10052392663/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1229763733/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-449333619/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (396296129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-101846497/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-240188/1953125) := imul_px (-101846497/625000000) (-240188/1953125) hp8 hc8 (by norm_num)
  have hi8 : (-2276227/78125000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (32120809/5000000000) := imul_px (-2276227/78125000) (32120809/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (152264923/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (232676571/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1172203779/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (883635193/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-145422857/2500000000) (0) hM hS8 (by norm_num)
  have e2 := imul_nn (3979082359/2500000000) (30228262511/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-101846497/78125000) (-1921504/1953125) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (287285799/1250000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (25309212271/5000000000) := iadd (287285799/1250000000) (25309212271/5000000000) (iadd (1916829751/1250000000) (30228262511/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (826988863/500000000) (12735406691/2000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-138067999/2500000000) (0) hM hI8 (by norm_num)
  have f3 := icmul (-2276227/9765625) (32120809/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4006461079/2500000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (66560161899/10000000000) := isub (4006461079/2500000000) (66560161899/10000000000) (isub (826988863/500000000) (64229305451/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (101846497/5000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-3986811591/10000000000) (879056203/10000000000) hT hi8 (by norm_num)
  have hY := iadd (-3986811591/10000000000) (1082749197/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22298017437/10000000000) (-52180843/31250000) hT hr8 (by norm_num)
  have v2 := imul_nx (-8030203/10000000000) (2276227/625000000) hM hi8 (by norm_num)
  have hYI := isub (-22334437069/10000000000) (-16689839557/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1873657379151/10000000000) (-460913696289/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2607/256) (3503/256) hT h2s (by norm_num)
  have g1 := imul_nx (113362881417/5000000000) (38165088129/1250000000) hw hr8 (by norm_num)
  have g2 := imul_px (-3986811591/10000000000) (879056203/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (222738951243/10000000000) (61239952247/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-22298017437/10000000000) (-156542529/125000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (-6018339081/5000000000) (10918065959/2000000000) hw hi8 (by norm_num)
  have hZI := isub (-2402760851/312500000) (-243362079/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4077109201/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (11160282237/2000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2356984381/1000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (77722310391/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4077109201/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2356984381/1000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (7/8) (1) (3503/256) (339959/2097152) (4077109201/10000000000) (2356984381/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (15/16)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (8760001/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp56 rp57 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (1214047286749113021/128000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3357077/1048576) (3434091/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (829/256) (38507/1048576) (by norm_num) hx2
  have hc2r : (-998874477/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911129743/10000000000) := cos_encl2 _ (829/256) (isub (-998874477/1000000000) (-9911129743/10000000000) (imul_py (-4976646491/5000000000) (-9946581531/10000000000) pt55.1 hd2.1 (by norm_num)) (imul_nx (-8862947/2500000000) (8862947/2500000000) pt55.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1330896291/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-599213057/10000000000) := sin_encl2 _ (829/256) (iadd (-1330896291/10000000000) (-599213057/10000000000) (imul_py (-19307603/200000000) (-482364599/5000000000) pt55.2 hd2.1 (by norm_num)) (imul_nx (-365516141/10000000000) (365516141/10000000000) pt55.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-998874477/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9911129743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1330896291/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-599213057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2723201481/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5174965051/10000000000) := imul_px (-2723201481/5000000000) (-5174965051/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-181419129/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-78217789/2500000000) := imul_px (-181419129/2500000000) (-78217789/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (2276798519/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4825034949/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-181419129/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-78217789/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2994943/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (1924219423600562267/128000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (323271/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2585/1024) (7609/131072) (by norm_num) hx3
  have hc3r : (-4245557023/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7805435419/10000000000) := cos_encl2 _ (2585/1024) (isub (-4245557023/5000000000) (-7805435419/10000000000) (imul_py (-8155145529/10000000000) (-254418873/312500000) pt58.1 hd3.1 (by norm_num)) (imul_px (-335968517/10000000000) (335968517/10000000000) pt58.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1060838163/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6260788693/10000000000) := sin_encl2 _ (2585/1024) (iadd (1060838163/2000000000) (6260788693/10000000000) (imul_nn (5777613837/10000000000) (5787365671/10000000000) pt58.2 hd3.1 (by norm_num)) (imul_nx (-236711511/5000000000) (236711511/5000000000) pt58.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4245557023/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7805435419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1060838163/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6260788693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-81175273/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2786735793/10000000000) := imul_px (-81175273/250000000) (-2786735793/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (189372887/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (478826433/2000000000) := imul_nn (189372887/1000000000) (478826433/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (653293059/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (509574789/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (584026177/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2081261009/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2286959/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp62 rp63 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (2428094573499854937/128000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31351/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (395/2048) (19209/262144) (by norm_num) hx4
  have hc4r : (4823887749/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955034199/10000000000) := cos_encl2 _ (395/2048) (isub (4823887749/5000000000) (9955034199/10000000000) (imul_nn (611764383/625000000) (9814579569/10000000000) pt61.1 hd4.1 (by norm_num)) (imul_px (-14045463/1000000000) (14045463/1000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1192451141/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (329494203/1250000000) := sin_encl2 _ (395/2048) (iadd (1192451141/10000000000) (329494203/1250000000) (imul_nn (3058607/16000000) (191677539/1000000000) pt61.2 hd4.1 (by norm_num)) (imul_px (-359589117/5000000000) (359589117/5000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4823887749/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9955034199/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1192451141/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (329494203/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (328780219/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2959651061/10000000000) := imul_nn (328780219/1250000000) (2959651061/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (40636761/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (195918537/2500000000) := imul_nn (40636761/1250000000) (195918537/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (393682787/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4997950217/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (746573221/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2864935157/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (927631/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (5637861007253384001/256000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (831871/262144) (876417/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6673/2048) (22273/262144) (by norm_num) hx5
  have hc5r : (-200618183/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797188011/10000000000) := cos_encl2 _ (6673/2048) (isub (-200618183/200000000) (-9797188011/10000000000) (imul_py (-9931973333/10000000000) (-2474030957/2500000000) pt64.1 hd5.1 (by norm_num)) (imul_nx (-98935817/10000000000) (98935817/10000000000) pt64.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2008301307/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-316362969/10000000000) := sin_encl2 _ (6673/2048) (iadd (-2008301307/10000000000) (-316362969/10000000000) (imul_py (-1164433653/10000000000) (-1160230623/10000000000) pt64.2 hd5.1 (by norm_num)) (imul_nx (-421933827/5000000000) (421933827/5000000000) pt64.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-200618183/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9797188011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2008301307/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-316362969/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1226625027/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-541697461/2500000000) := imul_px (-1226625027/5000000000) (-541697461/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-49116837/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-34984123/5000000000) := imul_px (-49116837/1000000000) (-34984123/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (185447227/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2831160373/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (125247259/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2794966911/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3127539/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (6276533420702604863/256000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (3070881/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (5901/1024) (49569/524288) (by norm_num) hx6
  have hc6r : (4083400709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4572967591/5000000000) := cos_encl2 _ (5901/1024) (isub (4083400709/5000000000) (4572967591/5000000000) (imul_nn (8636980531/10000000000) (8675756069/10000000000) pt67.1 hd6.1 (by norm_num)) (imul_nx (-470179113/10000000000) (470179113/10000000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5793305569/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2065286951/5000000000) := sin_encl2 _ (5901/1024) (iadd (-5793305569/10000000000) (-2065286951/5000000000) (imul_py (-99461061/200000000) (-4950826421/10000000000) pt67.2 hd6.1 (by norm_num)) (imul_px (-820252519/10000000000) (820252519/10000000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4083400709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4572967591/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5793305569/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2065286951/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1522421237/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1906979527/10000000000) := imul_nn (1522421237/10000000000) (1906979527/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-150992147/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-770004449/10000000000) := imul_px (-150992147/1250000000) (-770004449/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3005999053/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (47381399/100000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3218111/156250000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1012481231/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (676675/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp71 rp72 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (6816523252137489637/256000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (783191/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1635/1024) (53929/524288) (by norm_num) hx7
  have hc7r : (-1287074213/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (48177121/625000000) := cos_encl2 _ (1635/1024) (isub (-1287074213/10000000000) (48177121/625000000) (imul_py (-64701177/2500000000) (-257435569/10000000000) pt70.1 hd7.1 (by norm_num)) (imul_px (-205653901/2000000000) (205653901/2000000000) pt70.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4958572403/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5011635731/5000000000) := sin_encl2 _ (1635/1024) (iadd (4958572403/5000000000) (5011635731/5000000000) (imul_nn (4971882911/5000000000) (4998325223/5000000000) pt70.2 hd7.1 (by norm_num)) (imul_nx (-3327627/1250000000) (3327627/1250000000) pt70.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1287074213/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (48177121/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4958572403/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5011635731/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-46900037/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (70221553/5000000000) := imul_px (-46900037/2000000000) (70221553/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (799975867/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (913101583/5000000000) := imul_nn (799975867/5000000000) (913101583/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (692874717/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2439291503/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (139399263/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (962791407/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1194105/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 8 (by norm_num) rp74 rp75 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (7284283720501190203/256000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3712815/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7027/2048) (114991/1048576) (by norm_num) hx8
  have hc8r : (-9896820717/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-921294543/1000000000) := cos_encl2 _ (7027/2048) (isub (-9896820717/10000000000) (-921294543/1000000000) (imul_py (-4791848451/5000000000) (-1905213849/2000000000) pt73.1 hd8.1 (by norm_num)) (imul_nx (-62624763/2000000000) (62624763/2000000000) pt73.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1953144459/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-357429469/2000000000) := sin_encl2 _ (7027/2048) (iadd (-1953144459/5000000000) (-357429469/2000000000) (imul_py (-713825683/2500000000) (-2838133531/10000000000) pt73.2 hd8.1 (by norm_num)) (imul_nx (-525493093/5000000000) (525493093/5000000000) pt73.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9896820717/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-921294543/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1953144459/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-357429469/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1604324949/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1311448121/10000000000) := imul_px (-1604324949/10000000000) (-1311448121/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-158307323/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-12719879/500000000) := imul_px (-158307323/2500000000) (-12719879/500000000) hp8 hs8 (by norm_num)
  have hS8 : (1167173919/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (713426977/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (380381669/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (224798003/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-445891861/10000000000) (-72948369/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (10409976457/10000000000) (12399014853/2500000000) hT hI8 (by norm_num)
  have e3 := icmul (-1604324949/1250000000) (-1311448121/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-717628749/2500000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (1561261043/400000000) := iadd (-717628749/2500000000) (1561261043/400000000) (iadd (2491021149/2500000000) (49523111043/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15971133743/10000000000) (12296861469/2500000000) hT hS8 (by norm_num)
  have f2 := imul_py (-224798003/5000000000) (-11886927/2500000000) hM hI8 (by norm_num)
  have f3 := icmul (-158307323/312500000) (-12719879/62500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (18053862091/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (27351438109/5000000000) := isub (18053862091/10000000000) (27351438109/5000000000) (isub (16018681451/10000000000) (24818520941/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (15/16) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (81965507/10000000000) (200540619/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-1746327657/2000000000) (-696214627/2000000000) hT hi8 (by norm_num)
  have hY := iadd (-4324836389/5000000000) (-820133129/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22122136993/10000000000) (-17945323311/10000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (1987481/1250000000) (39576831/5000000000) hM hi8 (by norm_num)
  have hYI := isub (-4440258131/2000000000) (-17961223159/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/128) (-7/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-190255432129/1000000000) (-37459085083/200000000) hm hsq (by norm_num)
  have hwi := imul_nn (10509/1024) (12355/1024) hT h2s (by norm_num)
  have g1 := imul_nx (61407058433/2500000000) (4769242757/156250000) hw hr8 (by norm_num)
  have g2 := imul_px (-7640183499/10000000000) (-2610804851/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (237988050233/10000000000) (302620731597/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-19356869869/10000000000) (-13458992483/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (4764750297/1000000000) (120475312587/10000000000) hw hi8 (by norm_num)
  have hZI := isub (-17479022807/1250000000) (-61106495453/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1248793451/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (5813582719/1250000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6394472109/2500000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (2036468611/312500000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1248793451/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6394472109/2500000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (7/8) (15/16) (1765/128) (339959/2097152) (1248793451/10000000000) (6394472109/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (15/16) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-1/16) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4380003/8388608) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (1214047286749113021/128000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3357077/1048576) (3434091/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (829/256) (38507/1048576) (by norm_num) hx2
  have hc2r : (-998874477/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911129743/10000000000) := cos_encl2 _ (829/256) (isub (-998874477/1000000000) (-9911129743/10000000000) (imul_py (-4976646491/5000000000) (-9946581531/10000000000) pt55.1 hd2.1 (by norm_num)) (imul_nx (-8862947/2500000000) (8862947/2500000000) pt55.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1330896291/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-599213057/10000000000) := sin_encl2 _ (829/256) (iadd (-1330896291/10000000000) (-599213057/10000000000) (imul_py (-19307603/200000000) (-482364599/5000000000) pt55.2 hd2.1 (by norm_num)) (imul_nx (-365516141/10000000000) (365516141/10000000000) pt55.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-998874477/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9911129743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1330896291/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-599213057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5215493687/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-495556369/1000000000) := imul_px (-5215493687/10000000000) (-495556369/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-347455129/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-299606457/10000000000) := imul_px (-347455129/5000000000) (-299606457/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4784506313/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (504443631/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-347455129/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-299606457/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (5989891/16777216) := rpow_mid 3 (by norm_num) rp78 rp79 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (1924219423600562267/128000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (323271/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2585/1024) (7609/131072) (by norm_num) hx3
  have hc3r : (-4245557023/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7805435419/10000000000) := cos_encl2 _ (2585/1024) (isub (-4245557023/5000000000) (-7805435419/10000000000) (imul_py (-8155145529/10000000000) (-254418873/312500000) pt58.1 hd3.1 (by norm_num)) (imul_px (-335968517/10000000000) (335968517/10000000000) pt58.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1060838163/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6260788693/10000000000) := sin_encl2 _ (2585/1024) (iadd (1060838163/2000000000) (6260788693/10000000000) (imul_nn (5777613837/10000000000) (5787365671/10000000000) pt58.2 hd3.1 (by norm_num)) (imul_nx (-236711511/5000000000) (236711511/5000000000) pt58.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4245557023/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7805435419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1060838163/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6260788693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-606308551/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-16261317/62500000) := imul_px (-606308551/2000000000) (-16261317/62500000) hp3 hc3 (by norm_num)
  have hi3 : (1768062867/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (55881503/250000000) := imul_nn (1768062867/10000000000) (55881503/250000000) hp3 hs3 (by norm_num)
  have hS3 : (876481779/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (244262559/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1073152609/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1935653663/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 4 (by norm_num) rp80 rp81 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (2428094573499854937/128000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31351/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (395/2048) (19209/262144) (by norm_num) hx4
  have hc4r : (4823887749/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955034199/10000000000) := cos_encl2 _ (395/2048) (isub (4823887749/5000000000) (9955034199/10000000000) (imul_nn (611764383/625000000) (9814579569/10000000000) pt61.1 hd4.1 (by norm_num)) (imul_px (-14045463/1000000000) (14045463/1000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1192451141/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (329494203/1250000000) := sin_encl2 _ (395/2048) (iadd (1192451141/10000000000) (329494203/1250000000) (imul_nn (3058607/16000000) (191677539/1000000000) pt61.2 hd4.1 (by norm_num)) (imul_px (-359589117/5000000000) (359589117/5000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4823887749/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9955034199/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1192451141/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (329494203/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (602985681/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2714011663/10000000000) := imul_nn (602985681/2500000000) (2714011663/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (298112643/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (179658069/2500000000) := imul_nn (298112643/10000000000) (179658069/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2082453141/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5156637253/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (342816313/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2654285939/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3710529/16777216) := rpow_mid 5 (by norm_num) rp82 rp83 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (5637861007253384001/256000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (831871/262144) (876417/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6673/2048) (22273/262144) (by norm_num) hx5
  have hc5r : (-200618183/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797188011/10000000000) := cos_encl2 _ (6673/2048) (isub (-200618183/200000000) (-9797188011/10000000000) (imul_py (-9931973333/10000000000) (-2474030957/2500000000) pt64.1 hd5.1 (by norm_num)) (imul_nx (-98935817/10000000000) (98935817/10000000000) pt64.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2008301307/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-316362969/10000000000) := sin_encl2 _ (6673/2048) (iadd (-2008301307/10000000000) (-316362969/10000000000) (imul_py (-1164433653/10000000000) (-1160230623/10000000000) pt64.2 hd5.1 (by norm_num)) (imul_nx (-421933827/5000000000) (421933827/5000000000) pt64.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-200618183/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9797188011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2008301307/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-316362969/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-443696729/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1959436317/10000000000) := imul_px (-443696729/2000000000) (-1959436317/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-444165483/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-7909069/1250000000) := imul_px (-444165483/10000000000) (-7909069/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (1946422637/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (399650117/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (927099769/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2591013387/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (390943/2097152) := rpow_mid 6 (by norm_num) rp84 rp85 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (6276533420702604863/256000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (3070881/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (5901/1024) (49569/524288) (by norm_num) hx6
  have hc6r : (4083400709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4572967591/5000000000) := cos_encl2 _ (5901/1024) (isub (4083400709/5000000000) (4572967591/5000000000) (imul_nn (8636980531/10000000000) (8675756069/10000000000) pt67.1 hd6.1 (by norm_num)) (imul_nx (-470179113/10000000000) (470179113/10000000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5793305569/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2065286951/5000000000) := sin_encl2 _ (5901/1024) (iadd (-5793305569/10000000000) (-2065286951/5000000000) (imul_py (-99461061/200000000) (-4950826421/10000000000) pt67.2 hd6.1 (by norm_num)) (imul_px (-820252519/10000000000) (820252519/10000000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4083400709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4572967591/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5793305569/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2065286951/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1361132271/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1704950017/10000000000) := imul_nn (1361132271/10000000000) (1704950017/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-215993143/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-688428327/10000000000) := imul_px (-215993143/2000000000) (-688428327/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (826888727/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4902150953/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-76432973/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (95129253/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2706705/16777216) := rpow_mid 7 (by norm_num) rp86 rp87 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (6816523252137489637/256000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (783191/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1635/1024) (53929/524288) (by norm_num) hx7
  have hc7r : (-1287074213/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (48177121/625000000) := cos_encl2 _ (1635/1024) (isub (-1287074213/10000000000) (48177121/625000000) (imul_py (-64701177/2500000000) (-257435569/10000000000) pt70.1 hd7.1 (by norm_num)) (imul_px (-205653901/2000000000) (205653901/2000000000) pt70.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4958572403/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5011635731/5000000000) := sin_encl2 _ (1635/1024) (iadd (4958572403/5000000000) (5011635731/5000000000) (imul_nn (4971882911/5000000000) (4998325223/5000000000) pt70.2 hd7.1 (by norm_num)) (imul_nx (-3327627/1250000000) (3327627/1250000000) pt70.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1287074213/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (48177121/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4958572403/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5011635731/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-103823251/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (15545041/1250000000) := imul_px (-103823251/5000000000) (15545041/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (283346741/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1617076337/10000000000) := imul_nn (283346741/2000000000) (1617076337/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1549954203/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5026511281/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1263867759/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3519661397/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-78539239/2500000000) (0) hM hS7 (by norm_num)
  have e2 := imul_nn (17294252967/10000000000) (48532830983/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-726762757/5000000000) (108815287/1250000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (15526570497/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (49403353279/10000000000) := iadd (15526570497/10000000000) (49403353279/10000000000) (iadd (16980096011/10000000000) (48532830983/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (42417887289/10000000000) (69310878211/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-109989419/5000000000) (0) hM hI7 (by norm_num)
  have f3 := icmul (1983427187/2000000000) (11319534359/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (3109835293/1000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (29806860557/5000000000) := isub (3109835293/1000000000) (29806860557/5000000000) (isub (42417887289/10000000000) (69530857049/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (15/16) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (7/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-7772521/10000000000) (12977907/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (19386008471/10000000000) (22297966679/10000000000) hT hi7 (by norm_num)
  have hY := iadd (387564719/200000000) (11155472293/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1431625297/5000000000) (107175771/625000000) hT hr7 (by norm_num)
  have v2 := imul_py (-12633409/1250000000) (0) hM hi7 (by norm_num)
  have hYI := isub (-1431625297/5000000000) (226984951/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/16) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-190200744629/1000000000) (-37448147583/200000000) hm hsq (by norm_num)
  have hwi := imul_nn (1870803833/156250000) (1765/128) hT h2s (by norm_num)
  have g1 := imul_nx (-5913356747/2500000000) (39494519301/10000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (4240689353/2500000000) (22297966679/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-836333697/1250000000) (3089624299/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1431625297/5000000000) (107175771/625000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-15378456171/500000000) (-265270264353/10000000000) hw hi7 (by norm_num)
  have hZI := isub (262407013759/10000000000) (77320983939/2500000000) g3 g4 (by norm_num)
  have hPR2 : (34331579/80000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (20224930069/5000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16657153073/5000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (16181824507/2500000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (34331579/80000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16657153073/5000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (15/16) (1) (1765/128) (2706705/16777216) (34331579/80000000) (16657153073/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp89 rp90 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (122340477368665971/12800000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433499/1048576) (3452901/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6725/2048) (9701/1048576) (by norm_num) hx2
  have hc2r : (-1982462339/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885683641/10000000000) := cos_encl2 _ (6725/2048) (isub (-1982462339/2000000000) (-9885683641/10000000000) (imul_py (-2474802373/2500000000) (-2474696461/2500000000) pt88.1 hd2.1 (by norm_num)) (imul_nx (-13102203/10000000000) (13102203/10000000000) pt88.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-376948429/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16557077/125000000) := sin_encl2 _ (6725/2048) (iadd (-376948429/2500000000) (-16557077/125000000) (imul_py (-1416210243/10000000000) (-1416149633/10000000000) pt88.2 hd2.1 (by norm_num)) (imul_nx (-91583473/10000000000) (91583473/10000000000) pt88.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1982462339/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885683641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-376948429/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-16557077/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2946948691/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1438026583/2500000000) := imul_px (-2946948691/5000000000) (-1438026583/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-896539749/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-770715073/10000000000) := imul_px (-896539749/10000000000) (-770715073/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2053051309/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1061973417/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-896539749/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-770715073/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp92 rp93 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (193905068949756917/12800000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2738749/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5319/2048) (15421/1048576) (by norm_num) hx3
  have hc3r : (-4315211701/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8477159583/10000000000) := cos_encl2 _ (5319/2048) (isub (-4315211701/5000000000) (-8477159583/10000000000) (imul_py (-8554254031/10000000000) (-4276664477/5000000000) pt91.1 hd3.1 (by norm_num)) (imul_px (-76169371/10000000000) (76169371/10000000000) pt91.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5052896181/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5305064463/10000000000) := sin_encl2 _ (5319/2048) (iadd (5052896181/10000000000) (5305064463/10000000000) (imul_nn (5178700273/10000000000) (5179260371/10000000000) pt91.2 hd3.1 (by norm_num)) (imul_nx (-31451023/2500000000) (31451023/2500000000) pt91.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4315211701/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8477159583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5052896181/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5305064463/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3786093361/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-44916847/125000000) := imul_px (-3786093361/10000000000) (-44916847/125000000) hp3 hc3 (by norm_num)
  have hi3 : (535462763/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2327286671/10000000000) := imul_nn (535462763/2500000000) (2327286671/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (320009257/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (163636477/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1245311303/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (778285799/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp95 rp96 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (244680954737496087/12800000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278563/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (291/1024) (19421/1048576) (by norm_num) hx4
  have hc4r : (4772672523/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9650847887/10000000000) := cos_encl2 _ (291/1024) (isub (4772672523/5000000000) (9650847887/10000000000) (imul_nn (1919454653/2000000000) (2399729917/2500000000) pt94.1 hd4.1 (by norm_num)) (imul_px (-51928219/10000000000) (51928219/10000000000) pt94.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (328179487/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981485901/10000000000) := sin_encl2 _ (291/1024) (iadd (328179487/1250000000) (2981485901/10000000000) (imul_nn (2803220453/10000000000) (87615667/312500000) pt94.2 hd4.1 (by norm_num)) (imul_px (-177784557/10000000000) (177784557/10000000000) pt94.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4772672523/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9650847887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (328179487/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981485901/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (80792693/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3412091373/10000000000) := imul_nn (80792693/250000000) (3412091373/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (222219349/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (263528719/2500000000) := imul_nn (222219349/2500000000) (263528719/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3551716977/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4066637281/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2134188699/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1305343237/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp98 rp99 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (568131583088907951/25600000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (876345/262144) (887495/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3445/1024) (5575/262144) (by norm_num) hx5
  have hc5r : (-9800087403/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703954361/10000000000) := cos_encl2 _ (3445/1024) (isub (-9800087403/10000000000) (-9703954361/10000000000) (imul_py (-390124947/400000000) (-9750918089/10000000000) pt97.1 hd5.1 (by norm_num)) (imul_nx (-2935233/625000000) (2935233/625000000) pt97.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1207858369/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2000379209/10000000000) := sin_encl2 _ (3445/1024) (iadd (-1207858369/5000000000) (-2000379209/10000000000) (imul_py (-552074417/2500000000) (-2207798279/10000000000) pt97.2 hd5.1 (by norm_num)) (imul_nx (-20741907/1000000000) (20741907/1000000000) pt97.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9800087403/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703954361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1207858369/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2000379209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1465455489/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-689950977/2500000000) := imul_px (-1465455489/5000000000) (-689950977/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-722468119/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-5689077/100000000) := imul_px (-722468119/10000000000) (-5689077/100000000) hp5 hs5 (by norm_num)
  have hS5 : (620805999/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1306833373/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (70586029/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1020889387/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp101 rp102 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (632491092637173713/25600000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6191415/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3011/512) (24887/1048576) (by norm_num) hx6
  have hc6r : (9106002661/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (185889211/200000000) := cos_encl2 _ (3011/512) (isub (9106002661/10000000000) (185889211/200000000) (imul_nn (9198935783/10000000000) (2300381857/2500000000) pt100.1 hd6.1 (by norm_num)) (imul_nx (-46466561/5000000000) (46466561/5000000000) pt100.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133986031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-231006461/625000000) := sin_encl2 _ (3011/512) (iadd (-4133986031/10000000000) (-231006461/625000000) (imul_py (-31324769/80000000) (-1957246641/5000000000) pt100.2 hd6.1 (by norm_num)) (imul_px (-109194953/5000000000) (109194953/5000000000) pt100.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9106002661/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (185889211/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133986031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-231006461/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (35092711/156250000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (606109359/2500000000) := imul_nn (35092711/156250000) (606109359/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-215668041/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-911618711/10000000000) := imul_px (-215668041/2000000000) (-911618711/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2866739503/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3731270809/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2667043/80000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1130160063/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp104 rp105 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (686906282616195787/25600000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1781893/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3533/2048) (27003/1048576) (by norm_num) hx7
  have hc7r : (-27989981/156250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1281926947/10000000000) := cos_encl2 _ (3533/2048) (isub (-27989981/156250000) (-1281926947/10000000000) (imul_py (-192112209/1250000000) (-1536388059/10000000000) pt103.1 hd7.1 (by norm_num)) (imul_px (-31807639/1250000000) (31807639/1250000000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838336761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960384899/5000000000) := sin_encl2 _ (3533/2048) (iadd (9838336761/10000000000) (4960384899/5000000000) (imul_nn (4938957527/5000000000) (1976238301/2000000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-39578293/10000000000) (39578293/10000000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27989981/156250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1281926947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838336761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4960384899/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-52031859/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-280304537/10000000000) := imul_px (-52031859/1250000000) (-280304537/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2151238371/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2305271727/10000000000) := imul_nn (2151238371/10000000000) (2305271727/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2450484631/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13480337/39062500) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1242309373/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (343543179/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (734042864212652053/25600000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3770589/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1827/512) (28893/1048576) (by norm_num) hx8
  have hc8r : (-4608572431/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8985576483/10000000000) := cos_encl2 _ (1827/512) (isub (-4608572431/5000000000) (-8985576483/10000000000) (imul_py (-2275772139/2500000000) (-9099632789/10000000000) pt106.1 hd8.1 (by norm_num)) (imul_nx (-57028153/5000000000) (57028153/5000000000) pt106.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-878025611/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886894343/10000000000) := sin_encl2 _ (1827/512) (iadd (-878025611/2000000000) (-3886894343/10000000000) (imul_py (-4139296891/10000000000) (-4137725507/10000000000) pt106.2 hd8.1 (by norm_num)) (imul_nx (-62707791/2500000000) (62707791/2500000000) pt106.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4608572431/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8985576483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-878025611/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886894343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-968833779/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1770135777/10000000000) := imul_px (-968833779/5000000000) (-1770135777/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-92291147/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-765708327/10000000000) := imul_px (-92291147/1000000000) (-765708327/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (512817073/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (336166099/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (390426819/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2669723463/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp110 rp111 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (193905068949838813/6400000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1353929/262144) (1369143/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10637/2048) (7607/262144) (by norm_num) hx9
  have hc9r : (437157951/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (977584247/2000000000) := cos_encl2 _ (10637/2048) (isub (437157951/1000000000) (977584247/2000000000) (imul_nn (2314387763/5000000000) (4630725219/10000000000) pt109.1 hd9.1 (by norm_num)) (imul_nx (-16074751/625000000) (16074751/625000000) pt109.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-449879009/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090636997/1250000000) := sin_encl2 _ (10637/2048) (iadd (-449879009/500000000) (-1090636997/1250000000) (imul_py (-8863203933/10000000000) (-8859472223/10000000000) pt109.2 hd9.1 (by norm_num)) (imul_px (-134376247/10000000000) (134376247/10000000000) pt109.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (437157951/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (977584247/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-449879009/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1090636997/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (785481713/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (117585193/1250000000) := imul_nn (785481713/10000000000) (117585193/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-865793167/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-12541743/80000000) := imul_px (-865793167/5000000000) (-12541743/80000000) hp9 hs9 (by norm_num)
  have hS9 : (649149393/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2621512039/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-84939529/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (275501397/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (81281253782656783/2560000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (87611/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (747/2048) (8005/262144) (by norm_num) hx10
  have hc10r : (9228859979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9451071561/10000000000) := cos_encl2 _ (747/2048) (isub (9228859979/10000000000) (9451071561/10000000000) (imul_nn (1167223489/1250000000) (2335535907/2500000000) pt112.1 hd10.1 (by norm_num)) (imul_px (-108927933/10000000000) (108927933/10000000000) pt112.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3280180097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1926199409/5000000000) := sin_encl2 _ (747/2048) (iadd (3280180097/10000000000) (1926199409/5000000000) (imul_nn (3565457883/10000000000) (445890129/1250000000) pt112.2 hd10.1 (by norm_num)) (imul_px (-142638893/5000000000) (142638893/5000000000) pt112.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228859979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9451071561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3280180097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1926199409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (763603107/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1680665849/10000000000) := imul_nn (763603107/5000000000) (1680665849/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (542809343/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (685064661/10000000000) := imul_nn (542809343/10000000000) (685064661/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (565101/2000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (134443059/312500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (74586057/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1787070249/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-134443059/1250000000) (-309039609/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (160698719/312500000) (6172285843/2500000000) hT hI10 (by norm_num)
  have e3 := icmul (763603107/500000000) (1680665849/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (4834719169/2500000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (10219430661/2500000000) := iadd (4834719169/2500000000) (10219430661/2500000000) (iadd (508351817/1250000000) (12035532077/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38961065039/10000000000) (11887287223/2000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-446767563/10000000000) (-81578499/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (542809343/1000000000) (685064661/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (31437497/9765625) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (6806888781/1250000000) := isub (31437497/9765625) (6806888781/1250000000) (isub (19521321769/5000000000) (29941601839/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-420166463/10000000000) (-334076359/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (1871207989/2500000000) (147882229/156250000) hT hi10 (by norm_num)
  have hY := iadd (7064665493/10000000000) (9130386297/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4211748387/2000000000) (11609560433/5000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-85633083/5000000000) (-118739543/10000000000) hM hi10 (by norm_num)
  have hYI := isub (10588740739/5000000000) (2923798379/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1910614099503/10000000000) (-1903023071289/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1765/256) (77711791993/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-160555193383/5000000000) (-58126173197/2000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (1871207989/5000000000) (1330940061/2500000000) hwi hi10 (by norm_num)
  have hZ := iadd (-79341992697/2500000000) (-285307105741/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10529370967/10000000000) (13060755487/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-65444710019/5000000000) (-3228058447/312500000) hw hi10 (by norm_num)
  have hZI := isub (113827241271/10000000000) (5758007021/400000000) g3 g4 (by norm_num)
  have hPR2 : (12128950437/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (8741957671/2500000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4289072751/2000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (22532977153/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12128950437/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4289072751/2000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (3/4) (25/32) (14147/1024) (745865/4194304) (12128950437/10000000000) (4289072751/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp89 rp90 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (4902976581684185529/512000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452897/1048576) (3472415/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6763/2048) (9759/1048576) (by norm_num) hx2
  have hc2r : (-154470583/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9855914527/10000000000) := cos_encl2 _ (6763/2048) (isub (-154470583/156250000) (-9855914527/10000000000) (imul_py (-4935614839/5000000000) (-9870802161/10000000000) pt115.1 hd2.1 (by norm_num)) (imul_nx (-7443817/5000000000) (7443817/5000000000) pt115.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-169150329/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-753846381/5000000000) := sin_encl2 _ (6763/2048) (iadd (-169150329/1000000000) (-753846381/5000000000) (imul_py (-799816333/5000000000) (-799781693/5000000000) pt115.2 hd2.1 (by norm_num)) (imul_nx (-2870957/312500000) (2870957/312500000) pt115.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154470583/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9855914527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-169150329/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-753846381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-734790263/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5734784807/10000000000) := imul_px (-734790263/1250000000) (-5734784807/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-201154829/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-438634767/5000000000) := imul_px (-201154829/2000000000) (-438634767/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (515209737/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4265215193/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-201154829/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-438634767/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp92 rp93 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (7771034023887283583/512000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2738281/1048576) (2768791/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2689/1024) (15255/1048576) (by norm_num) hx3
  have hc3r : (-8771624557/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-431361849/500000000) := cos_encl2 _ (2689/1024) (isub (-8771624557/10000000000) (-431361849/500000000) (imul_py (-8699891109/10000000000) (-2174742607/2500000000) pt116.1 hd3.1 (by norm_num)) (imul_px (-8966681/1250000000) (8966681/1250000000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (480361891/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5057277993/10000000000) := sin_encl2 _ (2689/1024) (iadd (480361891/1000000000) (5057277993/10000000000) (imul_nn (4930187551/10000000000) (616338669/1250000000) pt116.2 hd3.1 (by norm_num)) (imul_nx (-126568641/10000000000) (126568641/10000000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771624557/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-431361849/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (480361891/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5057277993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3848037107/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3656963441/10000000000) := imul_px (-3848037107/10000000000) (-3656963441/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2036185951/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2218584853/10000000000) := imul_nn (2036185951/10000000000) (2218584853/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (273640789/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (76031469/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (515205903/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1341315319/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp95 rp96 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (9805953163374949413/512000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317035/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (657/2048) (19349/1048576) (by norm_num) hx4
  have hc4r : (9430030407/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9548018243/10000000000) := cos_encl2 _ (657/2048) (isub (9430030407/10000000000) (9548018243/10000000000) (imul_nn (4744108251/5000000000) (2372458037/2500000000) pt117.1 hd4.1 (by norm_num)) (imul_px (-11637219/2000000000) (11637219/2000000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1488808277/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (665675679/2000000000) := sin_encl2 _ (657/2048) (iadd (1488808277/5000000000) (665675679/2000000000) (imul_nn (788182263/2500000000) (3153265897/10000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-87556249/5000000000) (87556249/5000000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9430030407/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9548018243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1488808277/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (665675679/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (638533273/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3375735589/10000000000) := imul_nn (638533273/2000000000) (3375735589/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1008112997/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1176759943/10000000000) := imul_nn (1008112997/10000000000) (1176759943/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1733153577/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3983987341/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2038524803/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1259037631/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp98 rp99 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (22768718147192013549/1024000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1774985/524288) (1797239/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6977/2048) (11127/524288) (by norm_num) hx5
  have hc5r : (-1941231701/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592755091/10000000000) := cos_encl2 _ (6977/2048) (isub (-1941231701/2000000000) (-9592755091/10000000000) (imul_py (-1930108699/2000000000) (-9648370101/10000000000) pt118.1 hd5.1 (by norm_num)) (imul_nx (-5561501/1000000000) (5561501/1000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-35316403/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-241509379/1000000000) := sin_encl2 _ (6977/2048) (iadd (-35316403/125000000) (-241509379/1000000000) (imul_py (-163781131/625000000) (-1309953967/5000000000) pt118.2 hd5.1 (by norm_num)) (imul_nx (-3200221/156250000) (3200221/156250000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1941231701/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592755091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-35316403/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-241509379/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1451409837/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-682044711/2500000000) := imul_px (-1451409837/5000000000) (-682044711/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-844965797/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-42928281/625000000) := imul_px (-844965797/10000000000) (-42928281/625000000) hp5 hs5 (by norm_num)
  have hS5 : (14087187/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1255808497/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (596779503/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (915611383/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp101 rp102 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (25348021211156080787/1024000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6191179/1048576) (6241205/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12141/2048) (25013/1048576) (by norm_num) hx6
  have hc6r : (9291020201/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1891900289/2000000000) := cos_encl2 _ (12141/2048) (isub (9291020201/10000000000) (1891900289/2000000000) (imul_nn (4686963471/5000000000) (586037169/625000000) pt119.1 hd6.1 (by norm_num)) (imul_nx (-82906741/10000000000) (82906741/10000000000) pt119.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-231201571/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3250892919/10000000000) := sin_encl2 _ (12141/2048) (iadd (-231201571/625000000) (-3250892919/10000000000) (imul_py (-434444181/1250000000) (-3474564607/10000000000) pt119.2 hd6.1 (by norm_num)) (imul_px (-27958961/1250000000) (27958961/1250000000) pt119.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9291020201/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1891900289/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-231201571/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3250892919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2291566819/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (154217997/625000000) := imul_nn (2291566819/10000000000) (154217997/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-964933883/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-160362117/2000000000) := imul_px (-964933883/10000000000) (-160362117/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2855054299/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3723296449/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (228625123/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1029412181/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp104 rp105 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835613/1048576) (1889699/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1819/1024) (27043/1048576) (by norm_num) hx7
  have hc7r : (-2293732259/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894054783/5000000000) := cos_encl2 _ (1819/1024) (isub (-2293732259/10000000000) (-894054783/5000000000) (imul_py (-1020630171/5000000000) (-2040581483/10000000000) pt120.1 hd7.1 (by norm_num)) (imul_px (-252471917/10000000000) (252471917/10000000000) pt120.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9733545969/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842090709/10000000000) := sin_encl2 _ (1819/1024) (iadd (9733545969/10000000000) (9842090709/10000000000) (imul_nn (611636907/625000000) (4894723083/5000000000) pt120.2 hd7.1 (by norm_num)) (imul_nx (-52644543/10000000000) (52644543/10000000000) pt120.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2293732259/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-894054783/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9733545969/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9842090709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-532990507/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-195492897/5000000000) := imul_px (-532990507/10000000000) (-195492897/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (532081237/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1143494603/5000000000) := imul_nn (532081237/2500000000) (1143494603/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (145128987/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (666462131/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2356950071/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3316401387/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770283/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1855/512) (28757/1048576) (by norm_num) hx8
  have hc8r : (-1123777531/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1746579153/2000000000) := cos_encl2 _ (1855/512) (isub (-1123777531/1250000000) (-1746579153/2000000000) (imul_py (-110790307/125000000) (-8859891453/10000000000) pt121.1 hd8.1 (by norm_num)) (imul_nx (-15874461/1250000000) (15874461/1250000000) pt121.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-487375801/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-87717441/200000000) := sin_encl2 _ (1855/512) (iadd (-487375801/1000000000) (-87717441/200000000) (imul_py (-4630685739/10000000000) (-4628944321/10000000000) pt121.2 hd8.1 (by norm_num)) (imul_nx (-243072271/10000000000) (243072271/10000000000) pt121.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1123777531/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1746579153/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-487375801/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-87717441/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1889962497/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-430089579/2500000000) := imul_px (-1889962497/10000000000) (-430089579/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-64036389/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-864005669/10000000000) := imul_px (-64036389/625000000) (-864005669/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (86420259/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1611952339/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1332367847/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1226197859/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp110 rp111 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (7771034023890565687/256000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476563/1048576) (5537581/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2689/512) (30509/1048576) (by norm_num) hx9
  have hc9r : (4885825323/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5387242149/10000000000) := cos_encl2 _ (2689/512) (isub (4885825323/10000000000) (5387242149/10000000000) (imul_nn (5135446413/10000000000) (5137621059/10000000000) pt122.1 hd9.1 (by norm_num)) (imul_nx (-24962109/1000000000) (24962109/1000000000) pt122.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-272775291/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8426213021/10000000000) := sin_encl2 _ (2689/512) (iadd (-272775291/312500000) (-8426213021/10000000000) (imul_py (-8579326889/10000000000) (-2143923861/2500000000) pt122.2 hd9.1 (by norm_num)) (imul_px (-149482423/10000000000) (149482423/10000000000) pt122.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885825323/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5387242149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-272775291/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8426213021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (877880967/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (518387983/5000000000) := imul_nn (877880967/10000000000) (518387983/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-41996533/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-757007419/5000000000) := imul_px (-41996533/250000000) (-757007419/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (654991131/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (529745661/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-347493473/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (11729761/125000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (3257467131057352717/102400000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (478455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (109/256) (31991/1048576) (by norm_num) hx10
  have hc10r : (2244228197/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (923317533/1000000000) := cos_encl2 _ (109/256) (isub (2244228197/2500000000) (923317533/1000000000) (imul_nn (1137865603/1250000000) (4553581647/5000000000) pt123.1 hd10.1 (by norm_num)) (imul_px (-31503009/2500000000) (31503009/2500000000) pt123.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3850551397/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4408174449/10000000000) := sin_encl2 _ (109/256) (iadd (3850551397/10000000000) (4408174449/10000000000) (imul_nn (4128401797/10000000000) (4130324049/10000000000) pt123.2 hd10.1 (by norm_num)) (imul_px (-347313/12500000) (347313/12500000) pt123.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244228197/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (923317533/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3850551397/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4408174449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (742756799/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (820958891/5000000000) := imul_nn (742756799/5000000000) (820958891/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (7964941/125000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (78389717/1000000000) := imul_nn (7964941/125000000) (78389717/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (139774793/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4290646087/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (289701807/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34445561/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-536330761/5000000000) (-611514719/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (15634199/39062500) (23839422931/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (742756799/500000000) (820958891/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (8892414701/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (2477942877/625000000) := iadd (8892414701/5000000000) (2477942877/625000000) (iadd (1464846711/5000000000) (5806977053/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7724195299/2000000000) (59390251599/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-430569513/10000000000) (-6337227/1000000000) hM hI10 (by norm_num)
  have f3 := icmul (7964941/12500000) (78389717/100000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (6169075413/2000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (6681108539/1250000000) := isub (6169075413/2000000000) (6681108539/1250000000) (isub (7736869753/2000000000) (7477602639/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-205239723/5000000000) (-324956099/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (2200781647/2500000000) (10850545399/10000000000) hT hi10 (by norm_num)
  have hY := iadd (4196323571/5000000000) (105255893/100000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10261504331/5000000000) (2840886553/1250000000) hT hr10 (by norm_num)
  have v2 := imul_py (-195974293/10000000000) (-139386467/10000000000) hM hi10 (by norm_num)
  have hYI := isub (20662395129/10000000000) (22923066717/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-29967289567/156250000) (-955150799751/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (69077148437/10000000000) (38930053711/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-157452241979/5000000000) (-141888950117/5000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (4401563293/10000000000) (6103431787/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-62100584133/2000000000) (-277674468447/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10261504331/10000000000) (12783989489/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-150344150299/10000000000) (-121723516257/10000000000) hw hi10 (by norm_num)
  have hZI := isub (32996255147/2500000000) (40782034947/2500000000) g3 g4 (by norm_num)
  have hPR2 : (9934510413/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (16568404279/5000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20483718877/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (44477071913/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9934510413/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (20483718877/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (3/4) (25/32) (7087/512) (745865/4194304) (9934510413/10000000000) (20483718877/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (25/32) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-7/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4881017/8388608) := rpow_mid 2 (by norm_num) rp125 rp126 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (122340477368665971/12800000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433733/1048576) (3472123/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (843/256) (19195/1048576) (by norm_num) hx2
  have hc2r : (-9913249871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616023987/625000000) := cos_encl2 _ (843/256) (isub (-9913249871/10000000000) (-616023987/625000000) (imul_py (-4942822503/5000000000) (-9883988657/10000000000) pt124.1 hd2.1 (by norm_num)) (imul_nx (-5520973/2000000000) (5520973/2000000000) pt124.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688950777/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265353851/2000000000) := sin_encl2 _ (843/256) (iadd (-1688950777/10000000000) (-265353851/2000000000) (imul_py (-1507986349/10000000000) (-1507733683/10000000000) pt124.2 hd2.1 (by norm_num)) (imul_nx (-45241107/2500000000) (45241107/2500000000) pt124.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9913249871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-616023987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688950777/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-265353851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1442037259/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-140304187/250000000) := imul_px (-1442037259/2500000000) (-140304187/250000000) hp2 hc2 (by norm_num)
  have hi2 : (-491368619/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-18886367/250000000) := imul_px (-491368619/5000000000) (-18886367/250000000) hp2 hs2 (by norm_num)
  have hS2 : (1057962741/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (109695813/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-491368619/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-18886367/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7111629/16777216) := rpow_mid 3 (by norm_num) rp128 rp129 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (193905068949756917/12800000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707691/1048576) (2768661/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1337/512) (30485/1048576) (by norm_num) hx3
  have hc3r : (-8773771977/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4238024251/5000000000) := cos_encl2 _ (1337/512) (isub (-8773771977/10000000000) (-4238024251/5000000000) (imul_py (-2156683281/2500000000) (-1724617471/2000000000) pt127.1 hd3.1 (by norm_num)) (imul_px (-147038853/10000000000) (147038853/10000000000) pt127.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2402337619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2654209281/5000000000) := sin_encl2 _ (1337/512) (iadd (2402337619/5000000000) (2654209281/5000000000) (imul_nn (5055478193/10000000000) (5057615607/10000000000) pt127.2 hd3.1 (by norm_num)) (imul_nx (-50160591/2000000000) (50160591/2000000000) pt127.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8773771977/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4238024251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2402337619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2654209281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-929770041/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-694324077/2000000000) := imul_px (-929770041/2500000000) (-694324077/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1967899133/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (45003299/200000000) := imul_nn (1967899133/10000000000) (45003299/200000000) hp3 hs3 (by norm_num)
  have hS3 : (1281927/25000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (183242427/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (197032379/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (149471027/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2840081/8388608) := rpow_mid 4 (by norm_num) rp131 rp132 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (244680954737496087/12800000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (355811/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (155/512) (38371/1048576) (by norm_num) hx4
  have hc4r : (9429761123/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1930869013/2000000000) := cos_encl2 _ (155/512) (isub (9429761123/10000000000) (1930869013/2000000000) (imul_nn (9538857631/10000000000) (9545248557/10000000000) pt130.1 hd4.1 (by norm_num)) (imul_px (-27274127/2500000000) (27274127/2500000000) pt130.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (526004781/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3330606923/10000000000) := sin_encl2 _ (155/512) (iadd (526004781/2000000000) (3330606923/10000000000) (imul_nn (2979317359/10000000000) (2981313469/10000000000) pt130.2 hd4.1 (by norm_num)) (imul_px (-174646727/5000000000) (174646727/5000000000) pt130.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9429761123/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1930869013/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (526004781/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3330606923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3057220493/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3268614053/10000000000) := imul_nn (3057220493/10000000000) (3268614053/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (852679391/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (112762373/1000000000) := imul_nn (852679391/10000000000) (112762373/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3569991293/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1046206547/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (918920643/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1311167/5000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1192861/4194304) := rpow_mid 5 (by norm_num) rp134 rp135 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (568131583088907951/25600000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505475/1048576) (3594941/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3467/1024) (44733/1048576) (by norm_num) hx5
  have hc5r : (-4903278421/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591478543/10000000000) := cos_encl2 _ (3467/1024) (isub (-4903278421/5000000000) (-9591478543/10000000000) (imul_py (-9703432601/10000000000) (-302956337/312500000) pt133.1 hd5.1 (by norm_num)) (imul_nx (-103124241/10000000000) (103124241/10000000000) pt133.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2831267039/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001156649/10000000000) := sin_encl2 _ (3467/1024) (iadd (-2831267039/10000000000) (-2001156649/10000000000) (imul_py (-2417311683/10000000000) (-483022401/2000000000) pt133.2 hd5.1 (by norm_num)) (imul_nx (-103488839/2500000000) (103488839/2500000000) pt133.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4903278421/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9591478543/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2831267039/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2001156649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-278898697/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1297006523/5000000000) := imul_px (-278898697/1000000000) (-1297006523/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-805212983/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-54121233/1000000000) := imul_px (-805212983/10000000000) (-54121233/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (781004323/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (795406571/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1032628303/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (208112167/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4137991/16777216) := rpow_mid 6 (by norm_num) rp137 rp138 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (632491092637173713/25600000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141483/1048576) (6240725/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3023/512) (49621/1048576) (by norm_num) hx6
  have hc6r : (4552660699/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4732901523/5000000000) := cos_encl2 _ (3023/512) (isub (4552660699/5000000000) (4732901523/5000000000) (imul_nn (9280360793/10000000000) (9290763651/10000000000) pt136.1 hd6.1 (by norm_num)) (imul_nx (-35007879/2000000000) (35007879/2000000000) pt136.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-165541589/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1627538989/5000000000) := sin_encl2 _ (3023/512) (iadd (-165541589/400000000) (-1627538989/5000000000) (imul_py (-924719917/2500000000) (-738947607/2000000000) pt136.2 hd6.1 (by norm_num)) (imul_px (-439660057/10000000000) (439660057/10000000000) pt136.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4552660699/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4732901523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-165541589/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1627538989/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (424695009/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2334678639/10000000000) := imul_nn (424695009/2000000000) (2334678639/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-204148771/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-189781243/2500000000) := imul_px (-204148771/2000000000) (-189781243/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (363059921/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3925491781/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (371389/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (660998349/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1834245/8388608) := rpow_mid 7 (by norm_num) rp140 rp141 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (686906282616195787/25600000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1889975/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1793/1024) (53943/1048576) (by norm_num) hx7
  have hc7r : (-2298181413/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10268681/80000000) := cos_encl2 _ (1793/1024) (isub (-2298181413/10000000000) (-10268681/80000000) (imul_py (-1792068943/10000000000) (-357939519/2000000000) pt139.1 hd7.1 (by norm_num)) (imul_px (-50611247/1000000000) (50611247/1000000000) pt139.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4866452281/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1241288173/1250000000) := sin_encl2 _ (1793/1024) (iadd (4866452281/5000000000) (1241288173/1250000000) (imul_nn (9825095853/10000000000) (9838114093/10000000000) pt139.2 hd7.1 (by norm_num)) (imul_nx (-92191291/10000000000) (92191291/10000000000) pt139.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2298181413/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-10268681/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4866452281/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1241288173/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-10050363/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-66027103/2500000000) := imul_px (-10050363/200000000) (-66027103/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (5006567/25000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (542837769/2500000000) := imul_nn (5006567/25000000) (542837769/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1200980609/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3661383369/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (125906953/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1746673887/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 8 (by norm_num) rp143 rp144 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (734042864212652053/25600000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3827933/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1841/512) (57565/1048576) (by norm_num) hx8
  have hc8r : (-1153416787/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4366077789/5000000000) := cos_encl2 _ (1841/512) (isub (-1153416787/1250000000) (-4366077789/5000000000) (imul_py (-8986515871/10000000000) (-8972974003/10000000000) pt142.1 hd8.1 (by norm_num)) (imul_nx (-9632737/400000000) (9632737/400000000) pt142.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-975995043/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886676751/10000000000) := sin_encl2 _ (1841/512) (iadd (-975995043/2000000000) (-3886676751/10000000000) (imul_py (-548328889/1250000000) (-2190010427/5000000000) pt142.2 hd8.1 (by norm_num)) (imul_nx (-493344103/10000000000) (493344103/10000000000) pt142.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1153416787/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4366077789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-975995043/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886676751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-454441051/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-805991473/5000000000) := imul_px (-454441051/2500000000) (-805991473/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-192268839/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-717492557/10000000000) := imul_px (-192268839/2000000000) (-717492557/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (292098507/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2049400423/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1053167053/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2775855217/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3014521/16777216) := rpow_mid 9 (by norm_num) rp146 rp147 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (193905068949838813/6400000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5415383/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1337/256) (60969/1048576) (by norm_num) hx9
  have hc9r : (273029447/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (539148253/1000000000) := cos_encl2 _ (1337/256) (isub (273029447/625000000) (539148253/1000000000) (imul_nn (2437924403/5000000000) (1221026219/2500000000) pt145.1 hd9.1 (by norm_num)) (imul_nx (-253688827/5000000000) (253688827/5000000000) pt145.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9010124191/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2106851303/2500000000) := sin_encl2 _ (1337/256) (iadd (-9010124191/10000000000) (-2106851303/2500000000) (imul_py (-545383751/625000000) (-8711389387/10000000000) pt145.2 hd9.1 (by norm_num)) (imul_px (-11359367/400000000) (11359367/400000000) pt145.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (273029447/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (539148253/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9010124191/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2106851303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (91604537/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (484369317/5000000000) := imul_nn (91604537/1250000000) (484369317/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-161893419/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-353436489/2500000000) := imul_px (-161893419/1000000000) (-353436489/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (131703331/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3018139057/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-565767137/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1362109261/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2776325/16777216) := rpow_mid 10 (by norm_num) rp149 rp150 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (81281253782656783/2560000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350811/1048576) (478629/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (405/1024) (63909/1048576) (by norm_num) hx10
  have hc10r : (4488025359/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462830317/10000000000) := cos_encl2 _ (405/1024) (isub (4488025359/5000000000) (9462830317/10000000000) (imul_nn (1842174137/2000000000) (184560207/200000000) pt148.1 hd10.1 (by norm_num)) (imul_px (-234819967/10000000000) (234819967/10000000000) pt148.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (410397541/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4415200691/10000000000) := sin_encl2 _ (405/1024) (iadd (410397541/1250000000) (4415200691/10000000000) (imul_nn (769122507/2000000000) (963192121/2500000000) pt148.2 hd10.1 (by norm_num)) (imul_px (-562432207/10000000000) (562432207/10000000000) pt148.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4488025359/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9462830317/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (410397541/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4415200691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1382244257/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1565926813/10000000000) := imul_nn (1382244257/10000000000) (1565926813/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (505585061/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (730635647/10000000000) := imul_nn (505585061/10000000000) (730635647/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2699277567/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (458406587/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-15045519/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (523186227/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1288553/8388608) := rpow_mid 11 (by norm_num) rp152 rp153 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (423228515648747101/12800000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1728649/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1753/1024) (66423/1048576) (by norm_num) hx11
  have hc11r : (-2033660403/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-776514207/10000000000) := cos_encl2 _ (1753/1024) (isub (-2033660403/10000000000) (-776514207/10000000000) (imul_py (-1406498271/10000000000) (-1403676339/10000000000) pt151.1 hd11.1 (by norm_num)) (imul_px (-156790533/2500000000) (156790533/2500000000) pt151.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9791634063/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994844983/5000000000) := sin_encl2 _ (1753/1024) (iadd (9791634063/10000000000) (4994844983/5000000000) (imul_nn (395229199/400000000) (4950297027/5000000000) pt151.2 hd11.1 (by norm_num)) (imul_nx (-11136989/1250000000) (11136989/1250000000) pt151.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2033660403/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-776514207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9791634063/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4994844983/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-156192733/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-55333411/5000000000) := imul_px (-156192733/5000000000) (-55333411/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1395478693/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1534491179/10000000000) := imul_nn (1395478693/10000000000) (1534491179/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2386892101/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (559174881/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1335296617/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3627236087/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-489278021/5000000000) (-111885567/2500000000) hM hS11 (by norm_num)
  have e2 := imul_nn (18412488507/10000000000) (25103732567/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-1718120063/5000000000) (-608667521/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (13997692339/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (3033911739/625000000) := iadd (13997692339/10000000000) (3033911739/625000000) (iadd (3486786493/2000000000) (24879961433/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (32913004361/10000000000) (15479970241/2500000000) hT hS11 (by norm_num)
  have f2 := imul_py (-158691579/2000000000) (-50073623/2000000000) hM hI11 (by norm_num)
  have f3 := icmul (15350265623/10000000000) (16879402969/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (16283969507/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (11840768309/2500000000) := isub (16283969507/10000000000) (11840768309/2500000000) (isub (8290843119/2500000000) (62713338859/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (25/32) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (9/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (20750029/10000000000) (68334321/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (3848468583/2000000000) (21240115207/10000000000) hT hi11 (by norm_num)
  have hY := iadd (1203943309/625000000) (2663556191/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-540497021/1250000000) (-61039669/400000000) hT hr11 (by norm_num)
  have v2 := imul_py (-167834973/5000000000) (-130826127/5000000000) hM hi11 (by norm_num)
  have hYI := isub (-2031161957/5000000000) (-1190321779/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-91/512) (-75/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-958865375519/5000000000) (-1902847290039/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (38781738281/5000000000) (86511230469/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (21058206233/10000000000) (59907121433/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (10823817889/10000000000) (3318768001/2500000000) hwi hi11 (by norm_num)
  have hZ := iadd (15941012061/5000000000) (73182193437/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-540497021/2000000000) (-171674069/2000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-294274092117/10000000000) (-2074517851/78125000) hw hi11 (by norm_num)
  have hZI := isub (262835799823/10000000000) (73353930443/2500000000) g3 g4 (by norm_num)
  have hPR2 : (179249903/500000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (39465451909/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (18870310697/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (51617081571/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (179249903/500000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (18870310697/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (25/32) (13/16) (7087/512) (1288553/8388608) (179249903/500000000) (18870310697/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp89 rp90 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (2456167034310866109/256000000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3471971/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (425/128) (9629/1048576) (by norm_num) hx2
  have hc2r : (-9857045211/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38374927/39062500) := cos_encl2 _ (425/128) (isub (-9857045211/10000000000) (-38374927/39062500) (imul_py (-123009009/125000000) (-9840305803/10000000000) pt154.1 hd2.1 (by norm_num)) (imul_nx (-16324491/10000000000) (16324491/10000000000) pt154.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1868066211/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-421814489/2500000000) := sin_encl2 _ (425/128) (iadd (-1868066211/10000000000) (-421814489/2500000000) (imul_py (-1777699561/10000000000) (-888812303/5000000000) pt154.2 hd2.1 (by norm_num)) (imul_nx (-1807333/200000000) (1807333/200000000) pt154.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9857045211/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-38374927/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1868066211/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-421814489/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-234441429/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2858102037/5000000000) := imul_px (-234441429/400000000) (-2858102037/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-555379557/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-196350349/2000000000) := imul_px (-555379557/5000000000) (-196350349/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (165558571/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2141897963/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-555379557/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-196350349/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp92 rp93 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (3892932644892145243/256000000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2768453/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5437/2048) (15291/1048576) (by norm_num) hx3
  have hc3r : (-1113315859/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8769150061/10000000000) := cos_encl2 _ (5437/2048) (isub (-1113315859/1250000000) (-8769150061/10000000000) (imul_py (-8838308341/10000000000) (-552335537/625000000) pt155.1 hd3.1 (by norm_num)) (imul_px (-68218531/10000000000) (68218531/10000000000) pt155.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548683227/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4806952263/10000000000) := sin_encl2 _ (5437/2048) (iadd (4548683227/10000000000) (4806952263/10000000000) (imul_nn (4677569043/10000000000) (4678066447/10000000000) pt155.2 hd3.1 (by norm_num)) (imul_nx (-16110727/1250000000) (16110727/1250000000) pt155.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1113315859/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8769150061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548683227/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4806952263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1953608803/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-232319899/625000000) := imul_px (-1953608803/5000000000) (-232319899/625000000) hp3 hc3 (by norm_num)
  have hi3 : (192812233/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (527192271/2500000000) := imul_nn (192812233/1000000000) (527192271/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (231746669/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (283338771/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (51085201/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1127017339/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp95 rp96 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (4912334068625027673/256000000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355507/1048576) (394061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (183/512) (19277/1048576) (by norm_num) hx4
  have hc4r : (581382369/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (589521089/625000000) := cos_encl2 _ (183/512) (isub (581382369/625000000) (589521089/625000000) (imul_nn (4683218067/5000000000) (4684009597/5000000000) pt156.1 hd4.1 (by norm_num)) (imul_px (-6431823/1000000000) (6431823/1000000000) pt156.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3325789373/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3670823539/10000000000) := sin_encl2 _ (183/512) (iadd (3325789373/10000000000) (3670823539/10000000000) (imul_nn (3498010849/10000000000) (3498602063/10000000000) pt156.2 hd4.1 (by norm_num)) (imul_px (-43055369/2500000000) (43055369/2500000000) pt156.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (581382369/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (589521089/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3325789373/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3670823539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3149359829/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1667418113/5000000000) := imul_nn (3149359829/10000000000) (1667418113/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1125991689/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (648916317/5000000000) := imul_nn (1125991689/10000000000) (648916317/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1690553249/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (487689221/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (388670981/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2424849973/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp98 rp99 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (11406086485413854529/512000000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1797235/524288) (1819533/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (883/256) (11149/524288) (by norm_num) hx5
  have hc5r : (-1199367567/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946400591/1000000000) := cos_encl2 _ (883/256) (isub (-1199367567/1250000000) (-946400591/1000000000) (imul_py (-74457427/78125000) (-952839579/1000000000) pt157.1 hd5.1 (by norm_num)) (imul_nx (-1609747/250000000) (1609747/250000000) pt157.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-646127551/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2824618237/10000000000) := sin_encl2 _ (883/256) (iadd (-646127551/2000000000) (-2824618237/10000000000) (imul_py (-302797031/1000000000) (-1513642841/5000000000) pt157.2 hd5.1 (by norm_num)) (imul_nx (-40533489/2000000000) (40533489/2000000000) pt157.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199367567/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-946400591/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-646127551/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2824618237/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2869557729/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1345781293/5000000000) := imul_px (-2869557729/10000000000) (-1345781293/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-966186451/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-803321219/10000000000) := imul_px (-966186451/10000000000) (-803321219/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (511548769/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (604975591/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (488584227/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (810764377/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp101 rp102 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (12698199358412606527/512000000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (780053/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12237/2048) (3115/131072) (by norm_num) hx6
  have hc6r : (9454395067/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (384048721/400000000) := cos_encl2 _ (12237/2048) (isub (9454395067/10000000000) (384048721/400000000) (imul_nn (297701907/312500000) (2382288017/2500000000) pt158.1 hd6.1 (by norm_num)) (imul_nx (-72065957/10000000000) (72065957/10000000000) pt158.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-325883453/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-701261709/2500000000) := sin_encl2 _ (12237/2048) (iadd (-325883453/1000000000) (-701261709/2500000000) (imul_py (-379046107/1250000000) (-303151251/1000000000) pt158.2 hd6.1 (by norm_num)) (imul_px (-113232837/5000000000) (113232837/5000000000) pt158.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9454395067/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (384048721/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-325883453/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-701261709/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2331862117/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2504454377/10000000000) := imul_nn (2331862117/10000000000) (2504454377/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-106257383/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-691845687/10000000000) := imul_px (-106257383/1250000000) (-691845687/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1421705443/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3714405559/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (12710939/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (929683067/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp104 rp105 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (13790665226348383973/512000000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (472333/262144) (485875/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3743/2048) (6771/262144) (by norm_num) hx7
  have hc7r : (-1395039537/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2289590757/10000000000) := cos_encl2 _ (3743/2048) (isub (-1395039537/5000000000) (-2289590757/10000000000) (imul_py (-1270129301/5000000000) (-2539411229/10000000000) pt159.1 hd7.1 (by norm_num)) (imul_px (-31227559/1250000000) (31227559/1250000000) pt159.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (480156739/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9737587409/10000000000) := sin_encl2 _ (3743/2048) (iadd (480156739/500000000) (9737587409/10000000000) (imul_nn (9668747921/10000000000) (2417993567/2500000000) pt159.2 hd7.1 (by norm_num)) (imul_nx (-65613141/10000000000) (65613141/10000000000) pt159.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1395039537/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2289590757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (480156739/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9737587409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-648325739/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-250319521/5000000000) := imul_px (-648325739/10000000000) (-250319521/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2099809401/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2262705959/10000000000) := imul_nn (2099809401/10000000000) (2262705959/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2195085147/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3213766517/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2226918791/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1596194513/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (14737002205878371387/512000000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1913739/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1883/512) (14453/524288) (by norm_num) hx8
  have hc8r : (-873767781/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8452775109/10000000000) := cos_encl2 _ (1883/512) (isub (-873767781/1000000000) (-8452775109/10000000000) (imul_py (-8596859723/10000000000) (-2148398299/2500000000) pt160.1 hd8.1 (by norm_num)) (imul_nx (-140818087/10000000000) (140818087/10000000000) pt160.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2672608899/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869299123/10000000000) := sin_encl2 _ (1883/512) (iadd (-2672608899/5000000000) (-4869299123/10000000000) (imul_py (-5108228941/10000000000) (-255314399/500000000) pt160.2 hd8.1 (by norm_num)) (imul_nx (-236988857/10000000000) (236988857/10000000000) pt160.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-873767781/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8452775109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2672608899/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869299123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1836871947/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1665175257/10000000000) := imul_px (-1836871947/10000000000) (-1665175257/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-561847257/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-959239577/10000000000) := imul_px (-561847257/5000000000) (-959239577/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (895533/25000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (77429563/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1103224277/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2233149449/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp110 rp111 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (3892932644893789427/128000000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2768453/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5437/1024) (15291/524288) (by norm_num) hx9
  have hc9r : (2689786371/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5864313429/10000000000) := cos_encl2 _ (5437/1024) (isub (2689786371/5000000000) (5864313429/10000000000) (imul_nn (2810373653/5000000000) (1124627773/2000000000) pt161.1 hd9.1 (by norm_num)) (imul_nx (-60293641/2500000000) (60293641/2500000000) pt161.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8433239091/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-324068857/400000000) := sin_encl2 _ (5437/1024) (iadd (-8433239091/10000000000) (-324068857/400000000) (imul_py (-8269238739/10000000000) (-8265721777/10000000000) pt161.2 hd9.1 (by norm_num)) (imul_px (-5125011/312500000) (5125011/312500000) pt161.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2689786371/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5864313429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8433239091/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-324068857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (483298543/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1128588441/10000000000) := imul_nn (483298543/5000000000) (1128588441/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-405744691/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-727855231/5000000000) := imul_px (-405744691/2500000000) (-727855231/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (662405143/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2677179701/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-519754487/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (777438987/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (1631842055404217057/51200000000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (29881/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (249/512) (1991/65536) (by norm_num) hx10
  have hc10r : (8694478033/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8982541953/10000000000) := cos_encl2 _ (249/512) (isub (8694478033/10000000000) (8982541953/10000000000) (imul_nn (70691761/80000000) (8840549861/10000000000) pt162.1 hd10.1 (by norm_num)) (imul_px (-35498023/2500000000) (35498023/2500000000) pt162.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4403094083/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (617800897/1250000000) := sin_encl2 _ (249/512) (iadd (4403094083/10000000000) (617800897/1250000000) (imul_nn (467167219/1000000000) (4673829069/10000000000) pt162.2 hd10.1 (by norm_num)) (imul_px (-268578107/10000000000) (268578107/10000000000) pt162.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8694478033/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8982541953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4403094083/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (617800897/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (359693963/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1597348131/10000000000) := imul_nn (359693963/2500000000) (1597348131/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (72863091/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (878898747/10000000000) := imul_nn (72863091/1000000000) (878898747/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1381793069/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (534315979/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (208876423/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (828168867/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp164 rp165 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (8496941899157707379/256000000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (116313/65536) (120487/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (925/512) (2087/65536) (by norm_num) hx11
  have hc11r : (-1323137663/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25322747/125000000) := cos_encl2 _ (925/512) (isub (-1323137663/5000000000) (-25322747/125000000) (imul_py (-1168319973/5000000000) (-116772757/500000000) pt163.1 hd11.1 (by norm_num)) (imul_px (-15481769/500000000) (15481769/500000000) pt163.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4821916679/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (391903383/400000000) := sin_encl2 _ (925/512) (iadd (4821916679/5000000000) (391903383/400000000) (imul_nn (4859121937/5000000000) (9723174059/10000000000) pt163.2 hd11.1 (by norm_num)) (imul_nx (-18602629/2500000000) (18602629/2500000000) pt163.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1323137663/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-25322747/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4821916679/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (391903383/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-87623567/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-972439/31250000) := imul_px (-87623567/2000000000) (-972439/31250000) hp11 hc11 (by norm_num)
  have hi11 : (1481362139/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (405522481/2500000000) := imul_nn (1481362139/10000000000) (405522481/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2325468303/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (495418419/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (845119281/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1639213829/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-495418419/5000000000) (-508696191/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (4679187769/2000000000) (45465772629/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-963859237/2000000000) (-10696829/31250000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (8792902911/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (20767045579/5000000000) := iadd (8792902911/5000000000) (20767045579/5000000000) (iadd (22405102007/10000000000) (22478538219/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (32188659889/10000000000) (10992870263/2000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-163921383/2000000000) (-73947937/2000000000) hM hI11 (by norm_num)
  have f3 := icmul (16294983529/10000000000) (4460747291/2500000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (1471541041/1000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (39488974701/10000000000) := isub (1471541041/1000000000) (39488974701/10000000000) (isub (16279199787/5000000000) (5578395823/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (6807073/1000000000) (109529459/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (10252356913/5000000000) (22495409191/10000000000) hT hi11 (by norm_num)
  have hY := iadd (5143196139/2500000000) (452098773/200000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1215178003/2000000000) (-861459399/2000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-405522481/10000000000) (-324047967/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-22468133/39062500) (-1950887257/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-385042573929/2000000000) (-1917594032287/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7087/1024) (19502105713/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (59671783141/10000000000) (84347009437/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (10252356913/10000000000) (1265366767/1000000000) hwi hi11 (by norm_num)
  have hZ := iadd (34962070027/5000000000) (97000677107/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1708844067/5000000000) (-2153648497/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-312286839741/10000000000) (-14203255987/500000000) hw hi11 (by norm_num)
  have hZI := isub (140323715803/5000000000) (77533297811/2500000000) g3 g4 (by norm_num)
  have hPR2 : (681306483/1000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (6396510499/2000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (18792414573/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (44714389599/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (681306483/1000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (18792414573/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (3/4) (25/32) (14201/1024) (2777639/16777216) (681306483/1000000000) (18792414573/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp89 rp90 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (4921691555559278907/512000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1745613/524288) (1755443/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3419/1024) (4915/524288) (by norm_num) hx2
  have hc2r : (-2456104513/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4893619563/5000000000) := cos_encl2 _ (3419/1024) (isub (-2456104513/2500000000) (-4893619563/5000000000) (imul_py (-9806044037/10000000000) (-9805613141/10000000000) pt166.1 hd2.1 (by norm_num)) (imul_nx (-3674803/2000000000) (3674803/2000000000) pt166.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256487813/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-466990133/2500000000) := sin_encl2 _ (3419/1024) (iadd (-256487813/1250000000) (-466990133/2500000000) (imul_py (-1959974581/10000000000) (-391977691/2000000000) pt166.2 hd2.1 (by norm_num)) (imul_nx (-91927923/10000000000) (91927923/10000000000) pt166.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2456104513/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4893619563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256487813/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-466990133/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1168327099/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5694825183/10000000000) := imul_px (-1168327099/2000000000) (-5694825183/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1220068857/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-271723939/2500000000) := imul_px (-1220068857/10000000000) (-271723939/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (831672901/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4305174817/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1220068857/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-271723939/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp92 rp93 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (7800696555681297389/512000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1414949/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5497/2048) (7717/524288) (by norm_num) hx3
  have hc3r : (-9036564983/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4452780333/5000000000) := cos_encl2 _ (5497/2048) (isub (-9036564983/10000000000) (-4452780333/5000000000) (imul_py (-1794309749/2000000000) (-1121322113/1250000000) pt167.1 hd3.1 (by norm_num)) (imul_px (-32508119/5000000000) (32508119/5000000000) pt167.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4284630407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274606759/5000000000) := sin_encl2 _ (5497/2048) (iadd (4284630407/10000000000) (2274606759/5000000000) (imul_nn (2208341359/5000000000) (4417161207/10000000000) pt167.2 hd3.1 (by norm_num)) (imul_nx (-132052311/10000000000) (132052311/10000000000) pt167.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9036564983/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4452780333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4284630407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274606759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3964264219/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-754988181/2000000000) := imul_px (-3964264219/10000000000) (-754988181/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1816194083/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (249462661/1250000000) := imul_nn (1816194083/10000000000) (249462661/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (97050143/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (66279239/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (298062613/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (227201383/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp95 rp96 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (9843383111125161279/512000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (196989/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (807/2048) (9603/524288) (by norm_num) hx4
  have hc4r : (1832354919/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2325991207/2500000000) := cos_encl2 _ (807/2048) (isub (1832354919/2000000000) (2325991207/2500000000) (imul_nn (1154011909/1250000000) (9233644151/10000000000) pt168.1 hd4.1 (by norm_num)) (imul_px (-70320677/10000000000) (70320677/10000000000) pt168.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (917369211/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (62630823/156250000) := sin_encl2 _ (807/2048) (iadd (917369211/2500000000) (62630823/156250000) (imul_nn (1919301377/5000000000) (1919623381/5000000000) pt168.2 hd4.1 (by norm_num)) (imul_px (-16912591/1000000000) (16912591/1000000000) pt168.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1832354919/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2325991207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (917369211/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (62630823/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1550922337/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1644724821/5000000000) := imul_nn (1550922337/5000000000) (1644724821/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (248470361/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (708587161/5000000000) := imul_nn (248470361/2000000000) (708587161/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2574957/7812500) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1909841777/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1838477031/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1162989927/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp98 rp99 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454871/131072) (460457/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7151/2048) (2793/131072) (by norm_num) hx5
  have hc5r : (-1183306343/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318139969/10000000000) := cos_encl2 _ (7151/2048) (isub (-1183306343/1250000000) (-9318139969/10000000000) (imul_py (-4696680833/5000000000) (-9391229047/10000000000) pt169.1 hd5.1 (by norm_num)) (imul_nx (-36544539/5000000000) (36544539/5000000000) pt169.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-726028259/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161451909/500000000) := sin_encl2 _ (7151/2048) (iadd (-726028259/2000000000) (-161451909/500000000) (imul_py (-34299791/100000000) (-27433603/80000000) pt169.2 hd5.1 (by norm_num)) (imul_nx (-40032439/2000000000) (40032439/2000000000) pt169.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1183306343/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318139969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-726028259/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-161451909/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1415565151/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2650078323/10000000000) := imul_px (-1415565151/5000000000) (-2650078323/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1085665927/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-918338221/10000000000) := imul_px (-1085665927/10000000000) (-918338221/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (232407329/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1169605231/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (23525347/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1407641633/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp101 rp102 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3145107/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6167/1024) (12397/524288) (by norm_num) hx6
  have hc6r : (9598380751/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430747067/2500000000) := cos_encl2 _ (6167/1024) (isub (9598380751/10000000000) (2430747067/2500000000) (imul_nn (4829666993/5000000000) (9662035033/10000000000) pt170.1 hd6.1 (by norm_num)) (imul_nx (-12190647/2000000000) (12190647/2000000000) pt170.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2806267773/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174310877/5000000000) := sin_encl2 _ (6167/1024) (iadd (-2806267773/10000000000) (-1174310877/5000000000) (imul_py (-64445127/250000000) (-2577084447/10000000000) pt170.2 hd6.1 (by norm_num)) (imul_px (-228462693/10000000000) (228462693/10000000000) pt170.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598380751/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2430747067/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2806267773/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1174310877/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (473475041/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2536217849/10000000000) := imul_nn (473475041/2000000000) (2536217849/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-366004063/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-579271551/10000000000) := imul_px (-366004063/5000000000) (-579271551/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2832189863/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (92645577/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10401489/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (414185041/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp104 rp105 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (485763/262144) (499325/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (481/256) (6781/262144) (by norm_num) hx7
  have hc7r : (-131162973/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2785073267/10000000000) := cos_encl2 _ (481/256) (isub (-131162973/400000000) (-2785073267/10000000000) (imul_py (-3032581091/10000000000) (-3031566501/10000000000) pt171.1 hd7.1 (by norm_num)) (imul_px (-123246617/5000000000) (123246617/5000000000) pt171.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1180931409/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1921505941/2000000000) := sin_encl2 _ (481/256) (iadd (1180931409/1250000000) (1921505941/2000000000) (imul_nn (9525896449/10000000000) (595567783/625000000) pt171.2 hd7.1 (by norm_num)) (imul_nx (-78445177/10000000000) (78445177/10000000000) pt171.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-131162973/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785073267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1180931409/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1921505941/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-7619527/100000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-304490313/5000000000) := imul_px (-7619527/100000000) (-304490313/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2065767841/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2232484681/10000000000) := imul_nn (2065767841/10000000000) (2232484681/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2070237163/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1548421227/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2086570819/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3060854763/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (123225/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7645/2048) (905/32768) (by norm_num) hx8
  have hc8r : (-4228014897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1628988583/2000000000) := cos_encl2 _ (7645/2048) (isub (-4228014897/5000000000) (-1628988583/2000000000) (imul_py (-8302069511/10000000000) (-4149451599/5000000000) pt172.1 hd8.1 (by norm_num)) (imul_nx (-153960283/10000000000) (153960283/10000000000) pt172.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-90685047/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-667892131/1250000000) := sin_encl2 _ (7645/2048) (iadd (-90685047/156250000) (-667892131/1250000000) (imul_py (-5574553063/10000000000) (-5572426993/10000000000) pt172.2 hd8.1 (by norm_num)) (imul_nx (-45857989/2000000000) (45857989/2000000000) pt172.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4228014897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1628988583/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-90685047/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-667892131/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-888831349/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-200566637/1250000000) := imul_px (-888831349/5000000000) (-200566637/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-244021733/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-526292223/5000000000) := imul_px (-244021733/2000000000) (-526292223/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (58514893/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (746154679/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (433231077/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2008270317/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp110 rp111 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (7800696555684592021/256000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5598013/1048576) (5658819/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10993/2048) (30403/1048576) (by norm_num) hx9
  have hc9r : (2930707523/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6323756747/10000000000) := cos_encl2 _ (10993/2048) (isub (2930707523/5000000000) (6323756747/10000000000) (imul_nn (6091305141/10000000000) (1523466663/2500000000) pt173.1 hd9.1 (by norm_num)) (imul_nx (-45978019/2000000000) (45978019/2000000000) pt173.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1621084173/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3874355057/5000000000) := sin_encl2 _ (10993/2048) (iadd (-1621084173/2000000000) (-3874355057/5000000000) (imul_py (-7928731881/10000000000) (-3962699549/5000000000) pt173.2 hd9.1 (by norm_num)) (imul_px (-22086123/1250000000) (22086123/1250000000) pt173.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930707523/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6323756747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1621084173/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3874355057/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (131646763/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (304252103/2500000000) := imul_nn (131646763/1250000000) (304252103/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1559890073/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-174035211/1250000000) := imul_px (-1559890073/10000000000) (-174035211/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (1345748569/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (270931777/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-693427919/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (615988629/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (3269901090559515511/102400000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (270705/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (35/64) (16015/524288) (by norm_num) hx10
  have hc10r : (4189353081/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4350191999/5000000000) := cos_encl2 _ (35/64) (isub (4189353081/5000000000) (4350191999/5000000000) (imul_nn (8537552617/10000000000) (8541537543/10000000000) pt174.1 hd10.1 (by norm_num)) (imul_px (-31769291/2000000000) (31769291/2000000000) pt174.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4936867927/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1092223367/2000000000) := sin_encl2 _ (35/64) (iadd (4936867927/10000000000) (1092223367/2000000000) (imul_nn (2598889671/5000000000) (260010271/500000000) pt174.2 hd10.1 (by norm_num)) (imul_px (-52182283/2000000000) (52182283/2000000000) pt174.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189353081/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4350191999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4936867927/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1092223367/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (346630357/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (773586263/5000000000) := imul_nn (346630357/2500000000) (773586263/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (408480321/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (485569943/5000000000) := imul_nn (408480321/5000000000) (485569943/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2732269997/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (532061287/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (123532723/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (317425703/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp164 rp165 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (17026255384498180117/512000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (498535/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1915/1024) (8295/262144) (by norm_num) hx11
  have hc11r : (-3251073061/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-528975469/2000000000) := cos_encl2 _ (1915/1024) (isub (-3251073061/10000000000) (-528975469/2000000000) (imul_py (-2948713321/10000000000) (-589447417/2000000000) pt175.1 hd11.1 (by norm_num)) (imul_px (-15117987/500000000) (15117987/500000000) pt175.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9457280027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2412168891/2500000000) := sin_encl2 _ (1915/1024) (iadd (9457280027/10000000000) (2412168891/2500000000) (imul_nn (9550585909/10000000000) (4777684841/5000000000) pt175.2 hd11.1 (by norm_num)) (imul_nx (-46652941/5000000000) (46652941/5000000000) pt175.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3251073061/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-528975469/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9457280027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2412168891/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-538248261/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-16250887/400000000) := imul_px (-538248261/10000000000) (-16250887/400000000) hp11 hc11 (by norm_num)
  have hi11 : (726353103/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1597436521/10000000000) := imul_nn (726353103/5000000000) (1597436521/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (274252717/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3850218121/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1576238929/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (796141259/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2407737/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1301081/8388608) := rpow_mid 12 (by norm_num) rp177 rp178 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (798271/262144) (815553/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (197/64) (8641/262144) (by norm_num) hx12
  have hc12r : (-5000386359/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4976768789/5000000000) := cos_encl2 _ (197/64) (isub (-5000386359/5000000000) (-4976768789/5000000000) (imul_py (-1995973209/2000000000) (-9974444251/10000000000) pt176.1 hd12.1 (by norm_num)) (imul_px (-20906673/10000000000) (20906673/10000000000) pt176.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (60988327/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1881279/19531250) := sin_encl2 _ (197/64) (iadd (60988327/2000000000) (1881279/19531250) (imul_nn (126781191/2000000000) (19820329/312500000) pt176.2 hd12.1 (by norm_num)) (imul_nx (-2056027/62500000) (2056027/62500000) pt176.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000386359/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4976768789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (60988327/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1881279/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-775564633/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-357113789/2500000000) := imul_px (-775564633/5000000000) (-357113789/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (21881439/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (14939553/1000000000) := imul_nn (21881439/5000000000) (14939553/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (64289247/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (484352593/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1620001807/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1666980283/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-302720371/5000000000) (-140632727/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (22466450841/10000000000) (46323819271/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-2326693899/1250000000) (-1071341367/625000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (3247458907/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (113444237/39062500) := iadd (3247458907/10000000000) (113444237/39062500) (iadd (21861010099/10000000000) (2886449159/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1114467281/1250000000) (16824630599/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-416745071/5000000000) (-70875079/2000000000) hM hI12 (by norm_num)
  have f3 := icmul (65644317/1250000000) (44818659/250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (7477367283/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (8489399201/2500000000) := isub (7477367283/10000000000) (8489399201/2500000000) (isub (9270113643/10000000000) (1724137567/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (62494913/2000000000) (387782317/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (606910771/10000000000) (2075780861/10000000000) hT hi12 (by norm_num)
  have hY := iadd (114923167/1250000000) (1231781589/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1077610703/500000000) (-19810050459/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-37348883/10000000000) (-9573129/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-21542640931/10000000000) (-2471587697/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1932533111573/10000000000) (-481225092411/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (8667602539/1250000000) (39078369141/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (13748169289/500000000) (2341881771/78125000) hw hr12 (by norm_num)
  have g2 := imul_nn (60691077/2000000000) (583813367/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (55053368233/2000000000) (150464246711/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-12123120409/10000000000) (-9905025229/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-5774236169/2000000000) (-8423918003/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-1849601203/5000000000) (592692363/312500000) g3 g4 (by norm_num)
  have hPR2 : (3927252603/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (30671813209/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3467605833/2000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (11215156671/2500000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3927252603/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3467605833/2000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (3/4) (25/32) (3557/256) (1301081/8388608) (3927252603/10000000000) (3467605833/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

end RB2_H_c106
end EM

#print axioms EM.RB2_H_c106.tile0
#print axioms EM.RB2_H_c106.tile1
#print axioms EM.RB2_H_c106.tile2
#print axioms EM.RB2_H_c106.tile3
#print axioms EM.RB2_H_c106.tile4
#print axioms EM.RB2_H_c106.tile5
#print axioms EM.RB2_H_c106.tile6
#print axioms EM.RB2_H_c106.tile7
#print axioms EM.RB2_H_c106.tile8
#print axioms EM.RB2_H_c106.tile9
