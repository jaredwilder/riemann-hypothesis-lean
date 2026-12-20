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
namespace RB2_H_c107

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

theorem pt0 : ((-4911902569/5000000000) ≤ Real.cos (6819/2048) ∧ Real.cos (6819/2048) ≤ (-9823805137/10000000000)) ∧ ((-934458749/5000000000) ≤ Real.sin (6819/2048) ∧ Real.sin (6819/2048) ≤ (-1868917497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 26 32 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4881017/8388608) :=
  rpow_hi 2 (by norm_num) (25/32) 25 32 (4881017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1113235503/1250000000) ≤ Real.cos (5467/2048) ∧ Real.cos (5467/2048) ≤ (-8905884023/10000000000)) ∧ ((181924071/400000000) ≤ Real.sin (5467/2048) ∧ Real.sin (5467/2048) ≤ (284256361/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 26 32 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (7111629/16777216) :=
  rpow_hi 3 (by norm_num) (25/32) 25 32 (7111629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4650747451/5000000000) ≤ Real.cos (385/1024) ∧ Real.cos (385/1024) ≤ (9301494903/10000000000)) ∧ ((3671810531/10000000000) ≤ Real.sin (385/1024) ∧ Real.sin (385/1024) ≤ (917952633/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 26 32 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2840081/8388608) :=
  rpow_hi 4 (by norm_num) (25/32) 25 32 (2840081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9464879151/10000000000) ≤ Real.cos (7107/2048) ∧ Real.cos (7107/2048) ≤ (-189297583/200000000)) ∧ ((-806848137/2500000000) ≤ Real.sin (7107/2048) ∧ Real.sin (7107/2048) ≤ (-3227392547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 26 32 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1192861/4194304) :=
  rpow_hi 5 (by norm_num) (25/32) 25 32 (1192861/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9598969621/10000000000) ≤ Real.cos (6143/1024) ∧ Real.cos (6143/1024) ≤ (4799484811/5000000000)) ∧ ((-350441289/1250000000) ≤ Real.sin (6143/1024) ∧ Real.sin (6143/1024) ≤ (-2803530311/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 26 32 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4137991/16777216) :=
  rpow_hi 6 (by norm_num) (25/32) 25 32 (4137991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-13948401/50000000) ≤ Real.cos (949/512) ∧ Real.cos (949/512) ≤ (-2789680199/10000000000)) ∧ ((384120157/400000000) ≤ Real.sin (949/512) ∧ Real.sin (949/512) ≤ (4801501963/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 26 32 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1834245/8388608) :=
  rpow_hi 7 (by norm_num) (25/32) 25 32 (1834245/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8453985341/10000000000) ≤ Real.cos (1897/512) ∧ Real.cos (1897/512) ≤ (-422699267/500000000)) ∧ ((-5341360489/10000000000) ≤ Real.sin (1897/512) ∧ Real.sin (1897/512) ≤ (-667670061/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 26 32 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 8 (by norm_num) (25/32) 25 32 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5862954047/10000000000) ≤ Real.cos (5467/1024) ∧ Real.cos (5467/1024) ≤ (91608657/156250000)) ∧ ((-8100973389/10000000000) ≤ Real.sin (5467/1024) ∧ Real.sin (5467/1024) ≤ (-2025243347/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (13/16) 26 32 (2814475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (3014521/16777216) :=
  rpow_hi 9 (by norm_num) (25/32) 25 32 (3014521/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8695027811/10000000000) ≤ Real.cos (529/1024) ∧ Real.cos (529/1024) ≤ (2173756953/2500000000)) ∧ ((4939280449/10000000000) ≤ Real.sin (529/1024) ∧ Real.sin (529/1024) ≤ (98785609/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (13/16) 26 32 (2583565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2776325/16777216) :=
  rpow_hi 10 (by norm_num) (25/32) 25 32 (2776325/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2644008201/10000000000) ≤ Real.cos (3765/2048) ∧ Real.cos (3765/2048) ≤ (-13220041/50000000)) ∧ ((602758051/625000000) ≤ Real.sin (3765/2048) ∧ Real.sin (3765/2048) ≤ (9644128817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (13/16) 26 32 (1195523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1288553/8388608) :=
  rpow_hi 11 (by norm_num) (25/32) 25 32 (1288553/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1990756057/2000000000) ≤ Real.cos (6237/2048) ∧ Real.cos (6237/2048) ≤ (-2488445071/2500000000)) ∧ ((960342673/10000000000) ≤ Real.sin (6237/2048) ∧ Real.sin (6237/2048) ≤ (480171337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2227843/16777216) ≤ (((12:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (13/16) 26 32 (2227843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1203871/8388608) :=
  rpow_hi 12 (by norm_num) (25/32) 25 32 (1203871/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4942822503/5000000000) ≤ Real.cos (843/256) ∧ Real.cos (843/256) ≤ (-1977129001/2000000000)) ∧ ((-1507986349/10000000000) ≤ Real.sin (843/256) ∧ Real.sin (843/256) ≤ (-376996587/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 14 16 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 13 16 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-2156683281/2500000000) ≤ Real.cos (1337/512) ∧ Real.cos (1337/512) ≤ (-8626733123/10000000000)) ∧ ((2528807803/5000000000) ≤ Real.sin (1337/512) ∧ Real.sin (1337/512) ≤ (5057615607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 14 16 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 13 16 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2386312139/2500000000) ≤ Real.cos (155/512) ∧ Real.cos (155/512) ≤ (9545248557/10000000000)) ∧ ((745328367/2500000000) ≤ Real.sin (155/512) ∧ Real.sin (155/512) ≤ (2981313469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 14 16 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 13 16 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9703432601/10000000000) ≤ Real.cos (3467/1024) ∧ Real.cos (3467/1024) ≤ (-48517163/50000000)) ∧ ((-2417311683/10000000000) ≤ Real.sin (3467/1024) ∧ Real.sin (3467/1024) ≤ (-1208655841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 14 16 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 13 16 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((185815273/200000000) ≤ Real.cos (3023/512) ∧ Real.cos (3023/512) ≤ (9290763651/10000000000)) ∧ ((-924719917/2500000000) ≤ Real.sin (3023/512) ∧ Real.sin (3023/512) ≤ (-3698879667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 14 16 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 13 16 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-1792068943/10000000000) ≤ Real.cos (1793/1024) ∧ Real.cos (1793/1024) ≤ (-896034471/5000000000)) ∧ ((2459528523/2500000000) ≤ Real.sin (1793/1024) ∧ Real.sin (1793/1024) ≤ (9838114093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 14 16 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 13 16 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-8986515871/10000000000) ≤ Real.cos (1841/512) ∧ Real.cos (1841/512) ≤ (-898651587/1000000000)) ∧ ((-548328889/1250000000) ≤ Real.sin (1841/512) ∧ Real.sin (1841/512) ≤ (-4386631111/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 14 16 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((8:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 8 (by norm_num) (13/16) 13 16 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((39072839/80000000) ≤ Real.cos (1337/256) ∧ Real.cos (1337/256) ≤ (1221026219/2500000000)) ∧ ((-545383751/625000000) ≤ Real.sin (1337/256) ∧ Real.sin (1337/256) ≤ (-1745228003/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 14 16 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((9:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (175905/1048576) :=
  rpow_hi 9 (by norm_num) (13/16) 13 16 (175905/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((9228010349/10000000000) ≤ Real.cos (405/1024) ∧ Real.cos (405/1024) ≤ (184560207/200000000)) ∧ ((3852768483/10000000000) ≤ Real.sin (405/1024) ∧ Real.sin (405/1024) ≤ (963192121/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (7/8) 14 16 (2237275/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((10:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1291785/8388608) :=
  rpow_hi 10 (by norm_num) (13/16) 13 16 (1291785/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-1406498271/10000000000) ≤ Real.cos (1753/1024) ∧ Real.cos (1753/1024) ≤ (-140649827/1000000000)) ∧ ((9900594053/10000000000) ≤ Real.sin (1753/1024) ∧ Real.sin (1753/1024) ≤ (4950297027/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2058263/16777216) ≤ (((11:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (7/8) 14 16 (2058263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((11:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2391051/16777216) :=
  rpow_hi 11 (by norm_num) (13/16) 13 16 (2391051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (9348151/16777216) ≤ (((2:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (27/32) 27 32 (9348151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 26 32 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (6639703/16777216) ≤ (((3:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (27/32) 27 32 (6639703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 26 32 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (5208727/16777216) ≤ (((4:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (27/32) 27 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 26 32 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (2157415/8388608) ≤ (((5:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (27/32) 27 32 (2157415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 26 32 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (1849799/8388608) ≤ (((6:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (27/32) 27 32 (1849799/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 26 32 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (3248389/16777216) ≤ (((7:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (27/32) 27 32 (3248389/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 26 32 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (2902267/16777216) ≤ (((8:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (27/32) 27 32 (2902267/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((8:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 8 (by norm_num) (13/16) 26 32 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (1313855/8388608) ≤ (((9:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (27/32) 27 32 (1313855/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((9:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (175905/1048576) :=
  rpow_hi 9 (by norm_num) (13/16) 26 32 (175905/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (1202097/8388608) ≤ (((10:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (27/32) 27 32 (1202097/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((10:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1291785/8388608) :=
  rpow_hi 10 (by norm_num) (13/16) 26 32 (1291785/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 28 32 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((2:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (2337039/4194304) :=
  rpow_hi 2 (by norm_num) (27/32) 27 32 (2337039/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 28 32 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((3:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (1659927/4194304) :=
  rpow_hi 3 (by norm_num) (27/32) 27 32 (1659927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 28 32 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((4:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 4 (by norm_num) (27/32) 27 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 28 32 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((5:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (4314835/16777216) :=
  rpow_hi 5 (by norm_num) (27/32) 27 32 (4314835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 28 32 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((6:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (3699603/16777216) :=
  rpow_hi 6 (by norm_num) (27/32) 27 32 (3699603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 28 32 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((7:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (1624197/8388608) :=
  rpow_hi 7 (by norm_num) (27/32) 27 32 (1624197/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 28 32 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((8:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (11337/65536) :=
  rpow_hi 8 (by norm_num) (27/32) 27 32 (11337/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-2442258997/2500000000) ≤ Real.cos (6875/2048) ∧ Real.cos (6875/2048) ≤ (-9769035987/10000000000)) ∧ ((-267100633/1250000000) ≤ Real.sin (6875/2048) ∧ Real.sin (6875/2048) ≤ (-2136805063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (25/32) 25 32 (9762029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 24 32 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-9095060703/10000000000) ≤ Real.cos (1389/512) ∧ Real.cos (1389/512) ≤ (-4547530351/5000000000)) ∧ ((5196133/12500000) ≤ Real.sin (1389/512) ∧ Real.sin (1389/512) ≤ (4156906401/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (25/32) 25 32 (888953/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 24 32 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((908688721/1000000000) ≤ Real.cos (441/1024) ∧ Real.cos (441/1024) ≤ (9086887211/10000000000)) ∧ ((834948641/2000000000) ≤ Real.sin (441/1024) ∧ Real.sin (441/1024) ≤ (2087371603/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (25/32) 25 32 (5680157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 24 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((-1154903007/1250000000) ≤ Real.cos (3619/1024) ∧ Real.cos (3619/1024) ≤ (-1847844811/2000000000)) ∧ ((-1912899557/5000000000) ≤ Real.sin (3619/1024) ∧ Real.sin (3619/1024) ≤ (-3825799113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (25/32) 25 32 (4771439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 24 32 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((1954649479/2000000000) ≤ Real.cos (12431/2048) ∧ Real.cos (12431/2048) ≤ (2443311849/2500000000)) ∧ ((-1058729823/5000000000) ≤ Real.sin (12431/2048) ∧ Real.sin (12431/2048) ≤ (-423491929/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (25/32) 25 32 (2068993/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 24 32 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-704300889/2000000000) ≤ Real.cos (1977/1024) ∧ Real.cos (1977/1024) ≤ (-880376111/2500000000)) ∧ ((9359434087/10000000000) ≤ Real.sin (1977/1024) ∧ Real.sin (1977/1024) ≤ (1169929261/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (25/32) 25 32 (3668485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 24 32 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((-319398063/400000000) ≤ Real.cos (7757/2048) ∧ Real.cos (7757/2048) ≤ (-3992475787/5000000000)) ∧ ((-3010006161/5000000000) ≤ Real.sin (7757/2048) ∧ Real.sin (7757/2048) ≤ (-6020012321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (25/32) 25 32 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 24 32 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((1308805167/2000000000) ≤ Real.cos (1389/256) ∧ Real.cos (1389/256) ≤ (1636006459/2500000000)) ∧ ((-756146321/1000000000) ≤ Real.sin (1389/256) ∧ Real.sin (1389/256) ≤ (-7561463209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (25/32) 25 32 (753629/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 24 32 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((1641686861/2000000000) ≤ Real.cos (1245/2048) ∧ Real.cos (1245/2048) ≤ (4104217153/5000000000)) ∧ ((285576637/500000000) ≤ Real.sin (1245/2048) ∧ Real.sin (1245/2048) ≤ (5711532741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (25/32) 25 32 (10845/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 24 32 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((-886086027/2500000000) ≤ Real.cos (3959/2048) ∧ Real.cos (3959/2048) ≤ (-3544344107/10000000000)) ∧ ((467540439/500000000) ≤ Real.sin (3959/2048) ∧ Real.sin (3959/2048) ≤ (9350808781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (25/32) 25 32 (2577101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((11:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (2777639/16777216) :=
  rpow_hi 11 (by norm_num) (3/4) 24 32 (2777639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-9999980753/10000000000) ≤ Real.cos (3219/1024) ∧ Real.cos (3219/1024) ≤ (-624998797/625000000)) ∧ ((-19620327/10000000000) ≤ Real.sin (3219/1024) ∧ Real.sin (3219/1024) ≤ (-9810163/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (2407737/16777216) ≤ (((12:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (25/32) 25 32 (2407737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((12:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1301081/8388608) :=
  rpow_hi 12 (by norm_num) (3/4) 24 32 (1301081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-879918047/2000000000) ≤ Real.cos (4359/1024) ∧ Real.cos (4359/1024) ≤ (-2199795117/5000000000)) ∧ ((-4490089247/5000000000) ≤ Real.sin (4359/1024) ∧ Real.sin (4359/1024) ≤ (-8980178493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (282723/2097152) ≤ (((13:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (25/32) 25 32 (282723/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((13:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1225273/8388608) :=
  rpow_hi 13 (by norm_num) (3/4) 24 32 (1225273/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((-486441973/500000000) ≤ Real.cos (27/8) ∧ Real.cos (27/8) ≤ (-9728839459/10000000000)) ∧ ((-3700701/16000000) ≤ Real.sin (27/8) ∧ Real.sin (27/8) ≤ (-578234531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-9211024873/10000000000) ≤ Real.cos (5615/2048) ∧ Real.cos (5615/2048) ≤ (-1151378109/1250000000)) ∧ ((389320187/1000000000) ≤ Real.sin (5615/2048) ∧ Real.sin (5615/2048) ≤ (3893201871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((1785589033/2000000000) ≤ Real.cos (957/2048) ∧ Real.cos (957/2048) ≤ (4463972583/5000000000)) ∧ ((4504641507/10000000000) ≤ Real.sin (957/2048) ∧ Real.sin (957/2048) ≤ (1126160377/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-453420797/500000000) ≤ Real.cos (7325/2048) ∧ Real.cos (7325/2048) ≤ (-9068415939/10000000000)) ∧ ((-2107358083/5000000000) ≤ Real.sin (7325/2048) ∧ Real.sin (7325/2048) ≤ (-842943233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((9862539721/10000000000) ≤ Real.cos (783/128) ∧ Real.cos (783/128) ≤ (4931269861/5000000000)) ∧ ((-413091261/2500000000) ≤ Real.sin (783/128) ∧ Real.sin (783/128) ≤ (-1652365043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-999130203/2500000000) ≤ Real.cos (4059/2048) ∧ Real.cos (4059/2048) ≤ (-3996520811/10000000000)) ∧ ((4583334523/5000000000) ≤ Real.sin (4059/2048) ∧ Real.sin (4059/2048) ≤ (9166669047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-1528791763/2000000000) ≤ Real.cos (7869/2048) ∧ Real.cos (7869/2048) ≤ (-3821979407/5000000000)) ∧ ((-161186797/250000000) ≤ Real.sin (7869/2048) ∧ Real.sin (7869/2048) ≤ (-6447471879/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((3484297919/5000000000) ≤ Real.cos (5615/1024) ∧ Real.cos (5615/1024) ≤ (6968595839/10000000000)) ∧ ((-7172075853/10000000000) ≤ Real.sin (5615/1024) ∧ Real.sin (5615/1024) ≤ (-1793018963/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((490486809/625000000) ≤ Real.cos (1369/2048) ∧ Real.cos (1369/2048) ≤ (1569557789/2000000000)) ∧ ((6197758359/10000000000) ≤ Real.sin (1369/2048) ∧ Real.sin (1369/2048) ≤ (154943959/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-516295577/1250000000) ≤ Real.cos (4089/2048) ∧ Real.cos (4089/2048) ≤ (-826072923/2000000000)) ∧ ((1821428979/2000000000) ≤ Real.sin (4089/2048) ∧ Real.sin (4089/2048) ≤ (142299139/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-9977300373/10000000000) ≤ Real.cos (1643/512) ∧ Real.cos (1643/512) ≤ (-2494325093/2500000000)) ∧ ((-134681443/2000000000) ≤ Real.sin (1643/512) ∧ Real.sin (1643/512) ≤ (-336703607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-946238523/2500000000) ≤ Real.cos (1107/256) ∧ Real.cos (1107/256) ≤ (-3784954091/10000000000)) ∧ ((-2314007921/2500000000) ≤ Real.sin (1107/256) ∧ Real.sin (1107/256) ≤ (-9256031683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((93880387/156250000) ≤ Real.cos (10971/2048) ∧ Real.cos (10971/2048) ≤ (6008344769/10000000000)) ∧ ((-7993734619/10000000000) ≤ Real.sin (10971/2048) ∧ Real.sin (10971/2048) ≤ (-3996867309/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (2134553/16777216) ≤ (((14:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (25/32) 25 32 (2134553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((14:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1159029/8388608) :=
  rpow_hi 14 (by norm_num) (3/4) 24 32 (1159029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((-4874395997/5000000000) ≤ Real.cos (3447/1024) ∧ Real.cos (3447/1024) ≤ (-9748791993/10000000000)) ∧ ((-2227342513/10000000000) ≤ Real.sin (3447/1024) ∧ Real.sin (3447/1024) ≤ (-139208907/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-2288743733/2500000000) ≤ Real.cos (2793/1024) ∧ Real.cos (2793/1024) ≤ (-9154974931/10000000000)) ∧ ((4023236757/10000000000) ≤ Real.sin (2793/1024) ∧ Real.sin (2793/1024) ≤ (2011618379/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((9009985789/10000000000) ≤ Real.cos (919/2048) ∧ Real.cos (919/2048) ≤ (900998579/1000000000)) ∧ ((4338220381/10000000000) ≤ Real.sin (919/2048) ∧ Real.sin (919/2048) ≤ (2169110191/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-1831373341/2000000000) ≤ Real.cos (7281/2048) ∧ Real.cos (7281/2048) ≤ (-572304169/625000000)) ∧ ((-251183077/625000000) ≤ Real.sin (7281/2048) ∧ Real.sin (7281/2048) ≤ (-4018929231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((1227523329/1250000000) ≤ Real.cos (12479/2048) ∧ Real.cos (12479/2048) ≤ (9820186633/10000000000)) ∧ ((-94391929/500000000) ≤ Real.sin (12479/2048) ∧ Real.sin (12479/2048) ≤ (-1887838579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((-1878992863/5000000000) ≤ Real.cos (2003/1024) ∧ Real.cos (2003/1024) ≤ (-150319429/400000000)) ∧ ((231675343/250000000) ≤ Real.sin (2003/1024) ∧ Real.sin (2003/1024) ≤ (9267013721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-977172183/1250000000) ≤ Real.cos (7813/2048) ∧ Real.cos (7813/2048) ≤ (-7817377463/10000000000)) ∧ ((-1559018313/2500000000) ≤ Real.sin (7813/2048) ∧ Real.sin (7813/2048) ≤ (-6236073251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((105611179/156250000) ≤ Real.cos (11171/2048) ∧ Real.cos (11171/2048) ≤ (6759115457/10000000000)) ∧ ((-7369827559/10000000000) ≤ Real.sin (11171/2048) ∧ Real.sin (11171/2048) ≤ (-3684913779/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((2007947959/2500000000) ≤ Real.cos (1307/2048) ∧ Real.cos (1307/2048) ≤ (8031791837/10000000000)) ∧ ((1489343813/2500000000) ≤ Real.sin (1307/2048) ∧ Real.sin (1307/2048) ≤ (5957375253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-3839287893/10000000000) ≤ Real.cos (503/256) ∧ Real.cos (503/256) ≤ (-959821973/2500000000)) ∧ ((1154203381/1250000000) ≤ Real.sin (503/256) ∧ Real.sin (503/256) ≤ (9233627049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-4996994087/5000000000) ≤ Real.cos (6505/2048) ∧ Real.cos (6505/2048) ≤ (-9993988173/10000000000)) ∧ ((-86674821/2500000000) ≤ Real.sin (6505/2048) ∧ Real.sin (6505/2048) ≤ (-346699283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-2047297927/5000000000) ≤ Real.cos (8787/2048) ∧ Real.cos (8787/2048) ≤ (-4094595853/10000000000)) ∧ ((-1140410321/1250000000) ≤ Real.sin (8787/2048) ∧ Real.sin (8787/2048) ≤ (-9123282567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp158 : (2087567/16777216) ≤ (((13:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (13/16) 26 32 (2087567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((13:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2261789/16777216) :=
  rpow_hi 13 (by norm_num) (25/32) 25 32 (2261789/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt160 : ((5727663477/10000000000) ≤ Real.cos (2725/512) ∧ Real.cos (2725/512) ≤ (2863831739/5000000000)) ∧ ((-8197186779/10000000000) ≤ Real.sin (2725/512) ∧ Real.sin (2725/512) ≤ (-4098593389/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp161 : (982789/8388608) ≤ (((14:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (13/16) 26 32 (982789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((14:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1067279/8388608) :=
  rpow_hi 14 (by norm_num) (25/32) 25 32 (1067279/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt163 : ((9999998893/10000000000) ≤ Real.cos (12867/2048) ∧ Real.cos (12867/2048) ≤ (4999999447/5000000000)) ∧ ((-940927/2000000000) ≤ Real.sin (12867/2048) ∧ Real.sin (12867/2048) ≤ (-2352317/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp164 : (929213/8388608) ≤ (((15:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (13/16) 26 32 (929213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((15:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2022549/16777216) :=
  rpow_hi 15 (by norm_num) (25/32) 25 32 (2022549/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt166 : ((-4842125711/5000000000) ≤ Real.cos (3475/1024) ∧ Real.cos (3475/1024) ≤ (-9684251421/10000000000)) ∧ ((-2493045209/10000000000) ≤ Real.sin (3475/1024) ∧ Real.sin (3475/1024) ≤ (-311630651/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-4659672509/5000000000) ≤ Real.cos (2837/1024) ∧ Real.cos (2837/1024) ≤ (-9319345017/10000000000)) ∧ ((3626266459/10000000000) ≤ Real.sin (2837/1024) ∧ Real.sin (2837/1024) ≤ (181313323/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((547314447/625000000) ≤ Real.cos (129/256) ∧ Real.cos (129/256) ≤ (8757031153/10000000000)) ∧ ((482849929/1000000000) ≤ Real.sin (129/256) ∧ Real.sin (129/256) ≤ (4828499291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((-8881245509/10000000000) ≤ Real.cos (1853/512) ∧ Real.cos (1853/512) ≤ (-2220311377/2500000000)) ∧ ((-4596028527/10000000000) ≤ Real.sin (1853/512) ∧ Real.sin (1853/512) ≤ (-2298014263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((1985826529/2000000000) ≤ Real.cos (789/128) ∧ Real.cos (789/128) ≤ (4964566323/5000000000)) ∧ ((-37137899/312500000) ≤ Real.sin (789/128) ∧ Real.sin (789/128) ≤ (-1188412767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((-4461034367/10000000000) ≤ Real.cos (1041/512) ∧ Real.cos (1041/512) ≤ (-2230517183/5000000000)) ∧ ((8949814097/10000000000) ≤ Real.sin (1041/512) ∧ Real.sin (1041/512) ≤ (4474907049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-7280110791/10000000000) ≤ Real.cos (7981/2048) ∧ Real.cos (7981/2048) ≤ (-728011079/1000000000)) ∧ ((-6855653643/10000000000) ≤ Real.sin (7981/2048) ∧ Real.sin (7981/2048) ≤ (-3427826821/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((737333767/1000000000) ≤ Real.cos (11349/2048) ∧ Real.cos (11349/2048) ≤ (7373337671/10000000000)) ∧ ((-6755286197/10000000000) ≤ Real.sin (11349/2048) ∧ Real.sin (11349/2048) ≤ (-1688821549/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((1864595743/2500000000) ≤ Real.cos (1493/2048) ∧ Real.cos (1493/2048) ≤ (7458382973/10000000000)) ∧ ((6661270407/10000000000) ≤ Real.sin (1493/2048) ∧ Real.sin (1493/2048) ≤ (832658801/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((-4695437821/10000000000) ≤ Real.cos (2109/1024) ∧ Real.cos (2109/1024) ≤ (-234771891/500000000)) ∧ ((4414545947/5000000000) ≤ Real.sin (2109/1024) ∧ Real.sin (2109/1024) ≤ (1765818379/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((-9911921967/10000000000) ≤ Real.cos (3353/1024) ∧ Real.cos (3353/1024) ≤ (-4955960983/5000000000)) ∧ ((-662156123/5000000000) ≤ Real.sin (3353/1024) ∧ Real.sin (3353/1024) ≤ (-264862449/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((-3148504977/10000000000) ≤ Real.cos (8995/2048) ∧ Real.cos (8995/2048) ≤ (-196781561/625000000)) ∧ ((-9491412773/10000000000) ≤ Real.sin (8995/2048) ∧ Real.sin (8995/2048) ≤ (-2372853193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((261908687/400000000) ≤ Real.cos (11113/2048) ∧ Real.cos (11113/2048) ≤ (818464647/1250000000)) ∧ ((-7558266983/10000000000) ≤ Real.sin (11113/2048) ∧ Real.sin (11113/2048) ≤ (-3779133491/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((9943400449/10000000000) ≤ Real.cos (109/1024) ∧ Real.cos (109/1024) ≤ (198868009/200000000)) ∧ ((1062444113/10000000000) ≤ Real.sin (109/1024) ∧ Real.sin (109/1024) ≤ (531222057/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp180 : (126409/1048576) ≤ (((15:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (25/32) 25 32 (126409/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((15:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1100581/8388608) :=
  rpow_hi 15 (by norm_num) (3/4) 24 32 (1100581/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt182 : ((-9637633101/10000000000) ≤ Real.cos (6987/2048) ∧ Real.cos (6987/2048) ≤ (-96376331/100000000)) ∧ ((-166724279/625000000) ≤ Real.sin (6987/2048) ∧ Real.sin (6987/2048) ≤ (-2667588463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((-4710784477/5000000000) ≤ Real.cos (2867/1024) ∧ Real.cos (2867/1024) ≤ (-9421568953/10000000000)) ∧ ((670344343/2000000000) ≤ Real.sin (2867/1024) ∧ Real.sin (2867/1024) ≤ (837930429/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((8574374357/10000000000) ≤ Real.cos (1107/2048) ∧ Real.cos (1107/2048) ≤ (4287187179/5000000000)) ∧ ((2572941137/5000000000) ≤ Real.sin (1107/2048) ∧ Real.sin (1107/2048) ≤ (205835291/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((-8680475739/10000000000) ≤ Real.cos (3749/1024) ∧ Real.cos (3749/1024) ≤ (-4340237869/5000000000)) ∧ ((-992962053/2000000000) ≤ Real.sin (3749/1024) ∧ Real.sin (3749/1024) ≤ (-620601283/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((4987131949/5000000000) ≤ Real.cos (12721/2048) ∧ Real.cos (12721/2048) ≤ (9974263899/10000000000)) ∧ ((-716979551/10000000000) ≤ Real.sin (12721/2048) ∧ Real.sin (12721/2048) ≤ (-14339591/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt187 : ((-4913824371/10000000000) ≤ Real.cos (4269/2048) ∧ Real.cos (4269/2048) ≤ (-491382437/1000000000)) ∧ ((1741887827/2000000000) ≤ Real.sin (4269/2048) ∧ Real.sin (4269/2048) ≤ (272169973/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((-3445478897/5000000000) ≤ Real.cos (4047/1024) ∧ Real.cos (4047/1024) ≤ (-6890957793/10000000000)) ∧ ((-7246702747/10000000000) ≤ Real.sin (4047/1024) ∧ Real.sin (4047/1024) ≤ (-3623351373/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt189 : ((1938298077/2500000000) ≤ Real.cos (2867/512) ∧ Real.cos (2867/512) ≤ (7753192309/10000000000)) ∧ ((-1578923863/2500000000) ≤ Real.sin (2867/512) ∧ Real.sin (2867/512) ≤ (-6315695451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((7038175669/10000000000) ≤ Real.cos (809/1024) ∧ Real.cos (809/1024) ≤ (703817567/1000000000)) ∧ ((3551903829/5000000000) ≤ Real.sin (809/1024) ∧ Real.sin (809/1024) ≤ (7103807659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt191 : ((-655755689/1250000000) ≤ Real.cos (1087/512) ∧ Real.cos (1087/512) ≤ (-5246045511/10000000000)) ∧ ((1064182539/1250000000) ≤ Real.sin (1087/512) ∧ Real.sin (1087/512) ≤ (8513460313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt192 : ((-2451031331/2500000000) ≤ Real.cos (855/256) ∧ Real.cos (855/256) ≤ (-9804125323/10000000000)) ∧ ((-1969549859/10000000000) ≤ Real.sin (855/256) ∧ Real.sin (855/256) ≤ (-984774929/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt193 : ((-2502285659/10000000000) ≤ Real.cos (9133/2048) ∧ Real.cos (9133/2048) ≤ (-1251142829/5000000000)) ∧ ((-2420466981/2500000000) ≤ Real.sin (9133/2048) ∧ Real.sin (9133/2048) ≤ (-9681867923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt194 : ((882385447/1250000000) ≤ Real.cos (1407/256) ∧ Real.cos (1407/256) ≤ (7059083577/10000000000)) ∧ ((-708303177/1000000000) ≤ Real.sin (1407/256) ∧ Real.sin (1407/256) ≤ (-7083031769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt195 : ((2460616953/2500000000) ≤ Real.cos (91/512) ∧ Real.cos (91/512) ≤ (9842467813/10000000000)) ∧ ((1768000949/10000000000) ≤ Real.sin (91/512) ∧ Real.sin (91/512) ≤ (35360019/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt196 : ((4708287421/10000000000) ≤ Real.cos (2213/2048) ∧ Real.cos (2213/2048) ≤ (2354143711/5000000000)) ∧ ((8822246287/10000000000) ≤ Real.sin (2213/2048) ∧ Real.sin (2213/2048) ≤ (551390393/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp197 : (961547/8388608) ≤ (((16:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (25/32) 25 32 (961547/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((16:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1048577/8388608) :=
  rpow_hi 16 (by norm_num) (3/4) 24 32 (1048577/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (25/32) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-7/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4881017/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (2456167034310866109/256000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1755297/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6819/2048) (9633/524288) (by norm_num) hx2
  have hc2r : (-4929071837/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957561683/2000000000) := cos_encl2 _ (6819/2048) (isub (-4929071837/5000000000) (-1957561683/2000000000) (imul_py (-4911902569/5000000000) (-9822146951/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4292317/1250000000) (4292317/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1024707539/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688104457/10000000000) := sin_encl2 _ (6819/2048) (iadd (-1024707539/5000000000) (-1688104457/10000000000) (imul_py (-934458749/5000000000) (-1868602037/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-9024879/500000000) (9024879/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4929071837/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957561683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1024707539/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688104457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5736084803/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-278656053/500000000) := imul_px (-5736084803/10000000000) (-278656053/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-596238961/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-480598419/5000000000) := imul_px (-596238961/5000000000) (-480598419/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (4263915197/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (221343947/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-596238961/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-480598419/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7111629/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (3892932644892145243/256000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (173041/65536) (176847/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5467/2048) (1903/65536) (by norm_num) hx3
  have hc3r : (-9037949419/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4385032009/5000000000) := cos_encl2 _ (5467/2048) (isub (-9037949419/10000000000) (-4385032009/5000000000) (imul_py (-1113235503/1250000000) (-8902129413/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-26413079/2000000000) (26413079/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2143789981/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2403353083/5000000000) := sin_encl2 _ (5467/2048) (iadd (2143789981/5000000000) (2403353083/5000000000) (imul_nn (142068261/312500000) (284256361/625000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-25860439/1000000000) (25860439/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9037949419/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4385032009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2143789981/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2403353083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-766212263/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-143681731/400000000) := imul_px (-766212263/2000000000) (-143681731/400000000) hp3 hc3 (by norm_num)
  have hi3 : (1756107223/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2037496029/10000000000) := imul_nn (1756107223/10000000000) (2037496029/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (216426941/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (166967133/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (563629301/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1076299191/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2840081/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (4912334068625027673/256000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (177863/524288) (216377/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (385/1024) (19257/524288) (by norm_num) hx4
  have hc4r : (4580177881/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1179544977/1250000000) := cos_encl2 _ (385/1024) (isub (4580177881/5000000000) (1179544977/1250000000) (imul_nn (371808827/400000000) (9301494903/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-134864913/10000000000) (134864913/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (51995181/156250000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4013452697/10000000000) := sin_encl2 _ (385/1024) (iadd (51995181/156250000) (4013452697/10000000000) (imul_nn (3669333749/10000000000) (917952633/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-68328433/2000000000) (68328433/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4580177881/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1179544977/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (51995181/156250000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4013452697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (371234581/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1597406043/5000000000) := imul_nn (371234581/1250000000) (1597406043/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (215774011/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1358810753/10000000000) := imul_nn (215774011/2000000000) (1358810753/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (340273053/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4029647751/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (410624839/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (304388743/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1192861/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (11406086485413854529/512000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594095/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7107/2048) (44689/1048576) (by norm_num) hx5
  have hc5r : (-9602426593/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318735903/10000000000) := cos_encl2 _ (7107/2048) (isub (-9602426593/10000000000) (-9318735903/10000000000) (imul_py (-9464879151/10000000000) (-1891256669/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-68773721/5000000000) (68773721/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3630773881/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2821080163/10000000000) := sin_encl2 _ (7107/2048) (iadd (-3630773881/10000000000) (-2821080163/10000000000) (imul_py (-806848137/2500000000) (-403057687/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-403381333/10000000000) (403381333/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9602426593/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318735903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3630773881/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2821080163/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2730932281/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-504049973/2000000000) := imul_px (-2730932281/10000000000) (-504049973/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-258148227/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-381480223/5000000000) := imul_px (-258148227/2500000000) (-381480223/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (671798249/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (754698943/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (38119153/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (836074749/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4137991/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (12698199358412606527/512000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120359/524288) (3170073/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6143/1024) (24857/524288) (by norm_num) hx6
  have hc6r : (4727631631/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (97318877/100000000) := cos_encl2 _ (6143/1024) (isub (4727631631/5000000000) (97318877/100000000) (imul_nn (479409067/500000000) (4799484811/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-66459039/5000000000) (66459039/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-130345069/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234528301/1000000000) := sin_encl2 _ (6143/1024) (iadd (-130345069/400000000) (-234528301/1000000000) (imul_py (-350441289/1250000000) (-2800379423/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-455096413/10000000000) (455096413/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727631631/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (97318877/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-130345069/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-234528301/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (137817867/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (480061337/2000000000) := imul_nn (137817867/625000000) (480061337/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-100464881/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-109389877/2000000000) := imul_px (-100464881/1250000000) (-109389877/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2876884121/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3909704571/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-969063/50000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1125200113/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1834245/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (13790665226348383973/512000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (944845/524288) (998707/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (949/512) (26931/524288) (by norm_num) hx7
  have hc7r : (-10259237/31250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-458544841/2000000000) := cos_encl2 _ (949/512) (isub (-10259237/31250000) (-458544841/2000000000) (imul_py (-13948401/50000000) (-557199969/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-12331891/250000000) (12331891/250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1889407593/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218287611/1250000000) := sin_encl2 _ (949/512) (iadd (1889407593/2000000000) (1218287611/1250000000) (imul_nn (9590334927/10000000000) (4801501963/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-71648481/5000000000) (71648481/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-10259237/31250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-458544841/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1889407593/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1218287611/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-44865499/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-471747247/10000000000) := imul_px (-44865499/625000000) (-471747247/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (485951837/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2131116829/10000000000) := imul_nn (485951837/2500000000) (2131116829/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2159036137/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (859489331/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (437498687/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1628158471/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (14737002205878371387/512000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1913665/524288) (1971391/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1897/512) (28863/524288) (by norm_num) hx8
  have hc8r : (-874803687/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8147123059/10000000000) := cos_encl2 _ (1897/512) (isub (-874803687/1000000000) (-8147123059/10000000000) (imul_py (-8453985341/10000000000) (-2110293647/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-294051529/10000000000) (294051529/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-580676763/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4867859313/10000000000) := sin_encl2 _ (1897/512) (iadd (-580676763/1000000000) (-4867859313/10000000000) (imul_py (-5341360489/10000000000) (-2666633227/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-465407141/10000000000) (465407141/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-874803687/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8147123059/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-580676763/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4867859313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1723343683/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-375996033/2500000000) := imul_px (-1723343683/10000000000) (-375996033/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-571960113/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-179724379/2000000000) := imul_px (-571960113/5000000000) (-179724379/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (217846227/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (241746649/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (303037261/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2357695047/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3014521/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (3892932644893789427/128000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (176847/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (5467/1024) (1903/32768) (by norm_num) hx9
  have hc9r : (5382603419/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6333417683/10000000000) := cos_encl2 _ (5467/1024) (isub (5382603419/10000000000) (6333417683/10000000000) (imul_nn (2926533527/5000000000) (91608657/156250000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-94092727/2000000000) (94092727/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-52759151/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-387341077/500000000) := sin_encl2 _ (5467/1024) (iadd (-52759151/62500000) (-387341077/500000000) (imul_py (-8100973389/10000000000) (-8087312311/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-340490771/10000000000) (340490771/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5382603419/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6333417683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-52759151/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-387341077/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (902962849/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (284496257/2500000000) := imul_nn (902962849/10000000000) (284496257/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-758378833/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-129957411/1000000000) := imul_px (-758378833/5000000000) (-129957411/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (1338655303/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (153597911/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-113835393/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1058120937/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2776325/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (1631842055404217057/51200000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (238961/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (529/1024) (31887/524288) (by norm_num) hx10
  have hc10r : (8378541051/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8995433001/10000000000) := cos_encl2 _ (529/1024) (isub (8378541051/10000000000) (8995433001/10000000000) (imul_nn (27121707/31250000) (2173756953/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-300405189/10000000000) (300405189/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1100329211/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5468108789/10000000000) := sin_encl2 _ (529/1024) (iadd (1100329211/2500000000) (5468108789/10000000000) (imul_nn (4930145183/10000000000) (98785609/200000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-528828339/10000000000) (528828339/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8378541051/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8995433001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1100329211/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5468108789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (258046453/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (744290517/5000000000) := imul_nn (258046453/2000000000) (744290517/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (67776967/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (904872843/10000000000) := imul_nn (67776967/1000000000) (904872843/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (164305473/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2280269627/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-116456737/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (98149689/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1288553/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (8496941899157707379/256000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861271/1048576) (1994089/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3765/2048) (66409/1048576) (by norm_num) hx11
  have hc11r : (-1627397773/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2027918279/10000000000) := cos_encl2 _ (3765/2048) (isub (-1627397773/5000000000) (-2027918279/10000000000) (imul_py (-2644008201/10000000000) (-329838203/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-122157469/2000000000) (122157469/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9457335651/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9811580619/10000000000) := sin_encl2 _ (3765/2048) (iadd (9457335651/10000000000) (9811580619/10000000000) (imul_nn (9624787453/10000000000) (9644128817/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-83725901/5000000000) (83725901/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1627397773/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2027918279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9457335651/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9811580619/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-499960967/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-36126717/1250000000) := imul_px (-499960967/10000000000) (-36126717/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (168479417/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (6028529/40000000) := imul_nn (168479417/1250000000) (6028529/40000000) hp11 hs11 (by norm_num)
  have hS11 : (2128926601/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2135762759/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (557460931/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (347012603/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2227843/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1203871/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (17610533427040915481/512000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1631153/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6237/2048) (34481/524288) (by norm_num) hx12
  have hc12r : (-10016939419/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934547213/5000000000) := cos_encl2 _ (6237/2048) (isub (-10016939419/10000000000) (-4934547213/5000000000) (imul_py (-1990756057/2000000000) (-248306339/250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-31579567/5000000000) (31579567/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (303632633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1614975811/10000000000) := sin_encl2 _ (6237/2048) (iadd (303632633/10000000000) (1614975811/10000000000) (imul_nn (95826577/1000000000) (480171337/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-654633137/10000000000) (654633137/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10016939419/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4934547213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (303632633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1614975811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1437557087/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-655257491/5000000000) := imul_px (-1437557087/10000000000) (-655257491/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (40319313/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (231769389/10000000000) := imul_nn (40319313/10000000000) (231769389/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (345684757/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (370126317/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (46209647/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3701895419/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-129544211/2000000000) (-129631783/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (3198122737/2000000000) (3214756349/625000000) hT hI12 (by norm_num)
  have e3 := icmul (-4312671261/2500000000) (-1965772473/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-953896207/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (35580290017/10000000000) := iadd (-953896207/5000000000) (35580290017/10000000000) (iadd (1534289263/1000000000) (51306469801/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4784898189/5000000000) (1645674137/400000000) hT hS12 (by norm_num)
  have f2 := imul_py (-809789623/10000000000) (-5415193/250000000) hM hI12 (by norm_num)
  have f3 := icmul (120957939/2500000000) (695308167/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (700517143/1000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (10366952823/2500000000) := isub (700517143/1000000000) (10366952823/2500000000) (isub (4893202049/5000000000) (5243955381/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (25/32) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (9/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (245721559/10000000000) (314465613/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (27904587/500000000) (3220327019/10000000000) hT hi12 (by norm_num)
  have hY := iadd (803813299/10000000000) (441849079/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-19974181869/10000000000) (-9069941091/5000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-25349777/5000000000) (-7559871/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-9983310999/5000000000) (-4522295657/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-91/512) (-75/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1932357330323/10000000000) (-1917418251037/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (77860107421/10000000000) (86840820313/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (125640267237/5000000000) (277787397483/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (78481651/2500000000) (2012704387/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (125797230539/5000000000) (27980010187/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-12483863669/10000000000) (-10203683727/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-22393063889/5000000000) (-7730898661/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-297060313/625000000) (34582444051/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-1928004973/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (37121439631/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8008378021/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (51691278153/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_zero
  have hdI : (8008378021/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (25/32) (13/16) (3557/256) (1203871/8388608) (0) (8008378021/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (122340477368665971/12800000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433733/1048576) (3472123/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (843/256) (19195/1048576) (by norm_num) hx2
  have hc2r : (-9913249871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616023987/625000000) := cos_encl2 _ (843/256) (isub (-9913249871/10000000000) (-616023987/625000000) (imul_py (-4942822503/5000000000) (-9883988657/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_nx (-5520973/2000000000) (5520973/2000000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688950777/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265353851/2000000000) := sin_encl2 _ (843/256) (iadd (-1688950777/10000000000) (-265353851/2000000000) (imul_py (-1507986349/10000000000) (-1507733683/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_nx (-45241107/2500000000) (45241107/2500000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9913249871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-616023987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688950777/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-265353851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5644549649/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-671778709/1250000000) := imul_px (-5644549649/10000000000) (-671778709/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-7513119/78125000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-723425837/10000000000) := imul_px (-7513119/78125000) (-723425837/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4355450351/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (578221291/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-7513119/78125000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-723425837/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (193905068949756917/12800000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707691/1048576) (2768661/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1337/512) (30485/1048576) (by norm_num) hx3
  have hc3r : (-8773771977/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4238024251/5000000000) := cos_encl2 _ (1337/512) (isub (-8773771977/10000000000) (-4238024251/5000000000) (imul_py (-2156683281/2500000000) (-1724617471/2000000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-147038853/10000000000) (147038853/10000000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2402337619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2654209281/5000000000) := sin_encl2 _ (1337/512) (iadd (2402337619/5000000000) (2654209281/5000000000) (imul_nn (5055478193/10000000000) (5057615607/10000000000) pt36.2 hd3.1 (by norm_num)) (imul_nx (-50160591/2000000000) (50160591/2000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8773771977/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4238024251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2402337619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2654209281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3593564597/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3241247313/10000000000) := imul_px (-3593564597/10000000000) (-3241247313/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1837311419/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2174223933/10000000000) := imul_nn (1837311419/10000000000) (2174223933/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (380942877/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (276904603/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (875632187/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (90674881/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (244680954737496087/12800000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (355811/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (155/512) (38371/1048576) (by norm_num) hx4
  have hc4r : (9429761123/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1930869013/2000000000) := cos_encl2 _ (155/512) (isub (9429761123/10000000000) (1930869013/2000000000) (imul_nn (9538857631/10000000000) (9545248557/10000000000) pt39.1 hd4.1 (by norm_num)) (imul_px (-27274127/2500000000) (27274127/2500000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (526004781/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3330606923/10000000000) := sin_encl2 _ (155/512) (iadd (526004781/2000000000) (3330606923/10000000000) (imul_nn (2979317359/10000000000) (2981313469/10000000000) pt39.2 hd4.1 (by norm_num)) (imul_px (-174646727/5000000000) (174646727/5000000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9429761123/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1930869013/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (526004781/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3330606923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2803483541/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (125201427/400000000) := imul_nn (2803483541/10000000000) (125201427/400000000) hp4 hc4 (by norm_num)
  have hi4 : (390955223/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (107981623/1000000000) := imul_nn (390955223/5000000000) (107981623/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (713073859/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (451455869/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1657542633/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1265307163/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (568131583088907951/25600000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505475/1048576) (3594941/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3467/1024) (44733/1048576) (by norm_num) hx5
  have hc5r : (-4903278421/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591478543/10000000000) := cos_encl2 _ (3467/1024) (isub (-4903278421/5000000000) (-9591478543/10000000000) (imul_py (-9703432601/10000000000) (-302956337/312500000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-103124241/10000000000) (103124241/10000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2831267039/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001156649/10000000000) := sin_encl2 _ (3467/1024) (iadd (-2831267039/10000000000) (-2001156649/10000000000) (imul_py (-2417311683/10000000000) (-483022401/2000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-103488839/2500000000) (103488839/2500000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4903278421/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9591478543/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2831267039/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2001156649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-663045961/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2345776063/10000000000) := imul_px (-663045961/2500000000) (-2345776063/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-765716329/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-48942041/1000000000) := imul_px (-765716329/10000000000) (-48942041/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (913185451/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2168782627/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6967393/78125000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (510298479/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp46 rp47 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (632491092637173713/25600000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141483/1048576) (6240725/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3023/512) (49621/1048576) (by norm_num) hx6
  have hc6r : (4552660699/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4732901523/5000000000) := cos_encl2 _ (3023/512) (isub (4552660699/5000000000) (4732901523/5000000000) (imul_nn (9280360793/10000000000) (9290763651/10000000000) pt45.1 hd6.1 (by norm_num)) (imul_nx (-35007879/2000000000) (35007879/2000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-165541589/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1627538989/5000000000) := sin_encl2 _ (3023/512) (iadd (-165541589/400000000) (-1627538989/5000000000) (imul_py (-924719917/2500000000) (-738947607/2000000000) pt45.2 hd6.1 (by norm_num)) (imul_px (-439660057/10000000000) (439660057/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4552660699/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4732901523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-165541589/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1627538989/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (29664197/156250000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (137971669/625000000) := imul_nn (29664197/156250000) (137971669/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-241290139/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-67870131/1000000000) := imul_px (-241290139/2500000000) (-67870131/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (2811694059/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4376329331/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-18333563/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (681246303/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (686906282616195787/25600000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1889975/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1793/1024) (53943/1048576) (by norm_num) hx7
  have hc7r : (-2298181413/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10268681/80000000) := cos_encl2 _ (1793/1024) (isub (-2298181413/10000000000) (-10268681/80000000) (imul_py (-1792068943/10000000000) (-357939519/2000000000) pt48.1 hd7.1 (by norm_num)) (imul_px (-50611247/1000000000) (50611247/1000000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4866452281/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1241288173/1250000000) := sin_encl2 _ (1793/1024) (iadd (4866452281/5000000000) (1241288173/1250000000) (imul_nn (9825095853/10000000000) (9838114093/10000000000) pt48.2 hd7.1 (by norm_num)) (imul_nx (-92191291/10000000000) (92191291/10000000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2298181413/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-10268681/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4866452281/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1241288173/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-472870799/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-116932051/5000000000) := imul_px (-472870799/10000000000) (-116932051/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (443324121/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (510811659/2500000000) := imul_nn (443324121/2500000000) (510811659/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (116941163/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4142465229/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (212495279/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1702869621/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (734042864212652053/25600000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3827933/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1841/512) (57565/1048576) (by norm_num) hx8
  have hc8r : (-1153416787/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4366077789/5000000000) := cos_encl2 _ (1841/512) (isub (-1153416787/1250000000) (-4366077789/5000000000) (imul_py (-8986515871/10000000000) (-8972974003/10000000000) pt51.1 hd8.1 (by norm_num)) (imul_nx (-9632737/400000000) (9632737/400000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-975995043/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886676751/10000000000) := sin_encl2 _ (1841/512) (iadd (-975995043/2000000000) (-3886676751/10000000000) (imul_py (-548328889/1250000000) (-2190010427/5000000000) pt51.2 hd8.1 (by norm_num)) (imul_nx (-493344103/10000000000) (493344103/10000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1153416787/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4366077789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-975995043/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886676751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1703397221/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-707762103/5000000000) := imul_px (-1703397221/10000000000) (-707762103/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-900859983/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-6300489/100000000) := imul_px (-900859983/10000000000) (-6300489/100000000) hp8 hs8 (by norm_num)
  have hS8 : (635426039/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2726941023/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (799102249/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1387845171/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp55 rp56 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (193905068949838813/6400000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5415383/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1337/256) (60969/1048576) (by norm_num) hx9
  have hc9r : (273029447/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (539148253/1000000000) := cos_encl2 _ (1337/256) (isub (273029447/625000000) (539148253/1000000000) (imul_nn (2437924403/5000000000) (1221026219/2500000000) pt54.1 hd9.1 (by norm_num)) (imul_nx (-253688827/5000000000) (253688827/5000000000) pt54.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9010124191/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2106851303/2500000000) := sin_encl2 _ (1337/256) (iadd (-9010124191/10000000000) (-2106851303/2500000000) (imul_py (-545383751/625000000) (-8711389387/10000000000) pt54.2 hd9.1 (by norm_num)) (imul_px (-11359367/400000000) (11359367/400000000) pt54.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (273029447/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (539148253/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9010124191/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2106851303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (638802761/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (904453979/10000000000) := imul_nn (638802761/10000000000) (904453979/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1511503121/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1232341827/10000000000) := imul_px (-1511503121/10000000000) (-1232341827/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (796393/6250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1815697501/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-89050109/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (308669703/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291785/8388608) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (81281253782656783/2560000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350811/1048576) (478629/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (405/1024) (63909/1048576) (by norm_num) hx10
  have hc10r : (4488025359/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462830317/10000000000) := cos_encl2 _ (405/1024) (isub (4488025359/5000000000) (9462830317/10000000000) (imul_nn (1842174137/2000000000) (184560207/200000000) pt57.1 hd10.1 (by norm_num)) (imul_px (-234819967/10000000000) (234819967/10000000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (410397541/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4415200691/10000000000) := sin_encl2 _ (405/1024) (iadd (410397541/1250000000) (4415200691/10000000000) (imul_nn (769122507/2000000000) (963192121/2500000000) pt57.2 hd10.1 (by norm_num)) (imul_px (-562432207/10000000000) (562432207/10000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4488025359/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9462830317/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (410397541/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4415200691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (23939483/200000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1457207473/10000000000) := imul_nn (23939483/200000000) (1457207473/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (218909301/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (339954497/5000000000) := imul_nn (218909301/5000000000) (339954497/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (49424059/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (203544099/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-27458227/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2223257509/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2058263/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2391051/16777216) := rpow_mid 11 (by norm_num) rp61 rp62 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (423228515648747101/12800000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1728649/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1753/1024) (66423/1048576) (by norm_num) hx11
  have hc11r : (-2033660403/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-776514207/10000000000) := cos_encl2 _ (1753/1024) (isub (-2033660403/10000000000) (-776514207/10000000000) (imul_py (-1406498271/10000000000) (-1403676339/10000000000) pt60.1 hd11.1 (by norm_num)) (imul_px (-156790533/2500000000) (156790533/2500000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9791634063/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994844983/5000000000) := sin_encl2 _ (1753/1024) (iadd (9791634063/10000000000) (4994844983/5000000000) (imul_nn (395229199/400000000) (4950297027/5000000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-11136989/1250000000) (11136989/1250000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2033660403/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-776514207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9791634063/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4994844983/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-36229087/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-95264343/10000000000) := imul_px (-36229087/1250000000) (-95264343/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (150157199/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1423708093/10000000000) := imul_nn (150157199/1250000000) (1423708093/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1090685127/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1248334533/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (463337661/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1823482801/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-9362509/100000000) (-272671281/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (3194495983/2500000000) (50480557073/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-398519957/1250000000) (-1047907773/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (33803021/39062500) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (49159978019/10000000000) := iadd (33803021/39062500) (49159978019/10000000000) (iadd (1480216629/1250000000) (1568996431/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1879940673/625000000) (8639596519/1250000000) hT hS11 (by norm_num)
  have f2 := imul_py (-683806051/10000000000) (-23166883/2000000000) hM hI11 (by norm_num)
  have f3 := icmul (1651729189/1250000000) (15660789023/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (90838101/62500000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (56586744691/10000000000) := isub (90838101/62500000) (56586744691/10000000000) (isub (30194885183/10000000000) (69800578203/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (5954021/5000000000) (54343631/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (8282108007/5000000000) (19706678233/10000000000) hT hi11 (by norm_num)
  have hY := iadd (2072015507/1250000000) (2470127733/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2005902653/5000000000) (-1313605979/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-66736317/2500000000) (-150157199/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-3861648107/10000000000) (-1046660711/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-59924813509/312500000) (-1902398071289/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8825/1024) (103813476563/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (9061535119/5000000000) (27789072411/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (10352635009/10000000000) (591200347/400000000) hwi hi11 (by norm_num)
  have hZ := iadd (28475705247/10000000000) (70358153497/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-150442699/500000000) (-821003737/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-136504707143/5000000000) (-114263506307/5000000000) hw hi11 (by norm_num)
  have hZI := isub (112759079317/5000000000) (272188410549/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-1011212517/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (20702466153/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16765897413/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (60579602159/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_zero
  have hdI : (16765897413/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (13/16) (7/8) (7087/512) (2391051/16777216) (0) (16765897413/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (27/32)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-5/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9348151/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp63 rp64 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (2456167034310866109/256000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1755297/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6819/2048) (9633/524288) (by norm_num) hx2
  have hc2r : (-4929071837/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957561683/2000000000) := cos_encl2 _ (6819/2048) (isub (-4929071837/5000000000) (-1957561683/2000000000) (imul_py (-4911902569/5000000000) (-9822146951/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4292317/1250000000) (4292317/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1024707539/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688104457/10000000000) := sin_encl2 _ (6819/2048) (iadd (-1024707539/5000000000) (-1688104457/10000000000) (imul_py (-934458749/5000000000) (-1868602037/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-9024879/500000000) (9024879/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4929071837/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957561683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1024707539/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688104457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2806586243/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1363425121/2500000000) := imul_px (-2806586243/5000000000) (-1363425121/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1166925611/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-940600357/10000000000) := imul_px (-1166925611/10000000000) (-940600357/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2193413757/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1136574879/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1166925611/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-940600357/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6639703/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp65 rp66 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (3892932644892145243/256000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (173041/65536) (176847/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5467/2048) (1903/65536) (by norm_num) hx3
  have hc3r : (-9037949419/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4385032009/5000000000) := cos_encl2 _ (5467/2048) (isub (-9037949419/10000000000) (-4385032009/5000000000) (imul_py (-1113235503/1250000000) (-8902129413/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-26413079/2000000000) (26413079/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2143789981/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2403353083/5000000000) := sin_encl2 _ (5467/2048) (iadd (2143789981/5000000000) (2403353083/5000000000) (imul_nn (142068261/312500000) (284256361/625000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-25860439/1000000000) (25860439/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9037949419/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4385032009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2143789981/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2403353083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1850883243/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1735407721/5000000000) := imul_px (-1850883243/5000000000) (-1735407721/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1696840377/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (984366197/5000000000) := imul_nn (1696840377/10000000000) (984366197/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (171265257/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (537742037/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (264957383/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1028132037/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5208727/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp67 rp68 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (4912334068625027673/256000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (177863/524288) (216377/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (385/1024) (19257/524288) (by norm_num) hx4
  have hc4r : (4580177881/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1179544977/1250000000) := cos_encl2 _ (385/1024) (isub (4580177881/5000000000) (1179544977/1250000000) (imul_nn (371808827/400000000) (9301494903/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-134864913/10000000000) (134864913/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (51995181/156250000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4013452697/10000000000) := sin_encl2 _ (385/1024) (iadd (51995181/156250000) (4013452697/10000000000) (imul_nn (3669333749/10000000000) (917952633/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-68328433/2000000000) (68328433/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4580177881/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1179544977/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (51995181/156250000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4013452697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1421981823/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3059362667/10000000000) := imul_nn (1421981823/5000000000) (3059362667/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1033129513/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1301201691/10000000000) := imul_nn (1033129513/10000000000) (1301201691/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1764512337/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4134846741/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1563044279/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (72791679/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2157415/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (11406086485413854529/512000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594095/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7107/2048) (44689/1048576) (by norm_num) hx5
  have hc5r : (-9602426593/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318735903/10000000000) := cos_encl2 _ (7107/2048) (isub (-9602426593/10000000000) (-9318735903/10000000000) (imul_py (-9464879151/10000000000) (-1891256669/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-68773721/5000000000) (68773721/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3630773881/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2821080163/10000000000) := sin_encl2 _ (7107/2048) (iadd (-3630773881/10000000000) (-2821080163/10000000000) (imul_py (-806848137/2500000000) (-403057687/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-403381333/10000000000) (403381333/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9602426593/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318735903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3630773881/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2821080163/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1298488403/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-239662893/1000000000) := imul_px (-1298488403/5000000000) (-239662893/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-490971499/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-29021457/400000000) := imul_px (-490971499/5000000000) (-29021457/400000000) hp5 hs5 (by norm_num)
  have hS5 : (233011967/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1738217811/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (581101281/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1603797303/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1849799/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (12698199358412606527/512000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120359/524288) (3170073/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6143/1024) (24857/524288) (by norm_num) hx6
  have hc6r : (4727631631/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (97318877/100000000) := cos_encl2 _ (6143/1024) (isub (4727631631/5000000000) (97318877/100000000) (imul_nn (479409067/500000000) (4799484811/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-66459039/5000000000) (66459039/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-130345069/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234528301/1000000000) := sin_encl2 _ (6143/1024) (iadd (-130345069/400000000) (-234528301/1000000000) (imul_py (-350441289/1250000000) (-2800379423/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-455096413/10000000000) (455096413/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727631631/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (97318877/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-130345069/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-234528301/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2085010591/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2269601059/10000000000) := imul_nn (2085010591/10000000000) (2269601059/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-759953557/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-517165919/10000000000) := imul_px (-759953557/10000000000) (-517165919/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3017058459/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (400781887/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-44713069/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (135828923/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3248389/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp73 rp74 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (13790665226348383973/512000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (944845/524288) (998707/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (949/512) (26931/524288) (by norm_num) hx7
  have hc7r : (-10259237/31250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-458544841/2000000000) := cos_encl2 _ (949/512) (isub (-10259237/31250000) (-458544841/2000000000) (imul_py (-13948401/50000000) (-557199969/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-12331891/250000000) (12331891/250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1889407593/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218287611/1250000000) := sin_encl2 _ (949/512) (iadd (1889407593/2000000000) (1218287611/1250000000) (imul_nn (9590334927/10000000000) (4801501963/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-71648481/5000000000) (71648481/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-10259237/31250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-458544841/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1889407593/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1218287611/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-84437087/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-443915133/10000000000) := imul_px (-84437087/1250000000) (-443915133/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (228640841/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (15667079/78125000) := imul_nn (228640841/1250000000) (15667079/78125000) hp7 hs7 (by norm_num)
  have hS7 : (2341561763/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3563903737/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (412568613/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (386502187/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2902267/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp75 rp76 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (14737002205878371387/512000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1913665/524288) (1971391/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1897/512) (28863/524288) (by norm_num) hx8
  have hc8r : (-874803687/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8147123059/10000000000) := cos_encl2 _ (1897/512) (isub (-874803687/1000000000) (-8147123059/10000000000) (imul_py (-8453985341/10000000000) (-2110293647/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-294051529/10000000000) (294051529/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-580676763/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4867859313/10000000000) := sin_encl2 _ (1897/512) (iadd (-580676763/1000000000) (-4867859313/10000000000) (imul_py (-5341360489/10000000000) (-2666633227/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-465407141/10000000000) (465407141/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-874803687/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8147123059/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-580676763/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4867859313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1614917289/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1409359359/10000000000) := imul_px (-1614917289/10000000000) (-1409359359/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-66996813/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-105260517/1250000000) := imul_px (-66996813/625000000) (-105260517/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (363322237/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1077272189/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (144581361/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28124167/125000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1313855/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (3892932644893789427/128000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (176847/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (5467/1024) (1903/32768) (by norm_num) hx9
  have hc9r : (5382603419/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6333417683/10000000000) := cos_encl2 _ (5467/1024) (isub (5382603419/10000000000) (6333417683/10000000000) (imul_nn (2926533527/5000000000) (91608657/156250000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-94092727/2000000000) (94092727/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-52759151/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-387341077/500000000) := sin_encl2 _ (5467/1024) (iadd (-52759151/62500000) (-387341077/500000000) (imul_py (-8100973389/10000000000) (-8087312311/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-340490771/10000000000) (340490771/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5382603419/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6333417683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-52759151/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-387341077/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (52690211/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (66404333/625000000) := imul_nn (52690211/625000000) (66404333/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-1416106943/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-75833501/625000000) := imul_px (-1416106943/10000000000) (-75833501/625000000) hp9 hs9 (by norm_num)
  have hS9 : (31393757/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1608506853/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-837781499/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32393667/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1202097/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291785/8388608) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (1631842055404217057/51200000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (238961/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (529/1024) (31887/524288) (by norm_num) hx10
  have hc10r : (8378541051/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8995433001/10000000000) := cos_encl2 _ (529/1024) (isub (8378541051/10000000000) (8995433001/10000000000) (imul_nn (27121707/31250000) (2173756953/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-300405189/10000000000) (300405189/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1100329211/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5468108789/10000000000) := sin_encl2 _ (529/1024) (iadd (1100329211/2500000000) (5468108789/10000000000) (imul_nn (4930145183/10000000000) (98785609/200000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-528828339/10000000000) (528828339/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8378541051/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8995433001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1100329211/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5468108789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (600327197/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (277046333/2000000000) := imul_nn (600327197/5000000000) (277046333/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (315356837/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (842049231/10000000000) := imul_nn (315356837/5000000000) (842049231/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (692585561/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4602245371/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-8282713/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (75145863/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-53932563/625000000) (-17314639/400000000) hM hS10 (by norm_num)
  have e2 := imul_px (-1438555183/5000000000) (5220582709/2000000000) hT hI10 (by norm_num)
  have e3 := icmul (600327197/500000000) (277046333/200000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (4133256283/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (1976118211/500000000) := iadd (4133256283/5000000000) (1976118211/500000000) (iadd (-1870015687/5000000000) (2567004757/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7669302923/2000000000) (3996627633/625000000) hT hS10 (by norm_num)
  have f2 := imul_nx (-352246233/10000000000) (19412609/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (315356837/500000000) (842049231/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (29887197087/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (57991151621/10000000000) := isub (29887197087/10000000000) (57991151621/10000000000) (isub (38307689397/10000000000) (64298288361/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (27/32) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-129865469/5000000000) (-187602249/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (8730210561/10000000000) (2339975871/2000000000) hT hi10 (by norm_num)
  have hY := iadd (8470479623/10000000000) (5756138553/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8309607119/5000000000) (9623572329/5000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-157884231/10000000000) (-98549011/10000000000) hM hi10 (by norm_num)
  have hYI := isub (16717763249/10000000000) (19405028889/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-81/512) (-65/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1932162017823/10000000000) (-1917222938537/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21627807617/2500000000) (11940612793/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-2676492009/100000000) (-230192214543/10000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (5456381601/10000000000) (8043667057/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-262192819299/10000000000) (-111074273743/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10387008899/10000000000) (13232411953/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-10168597133/625000000) (-15115234043/1250000000) hw hi10 (by norm_num)
  have hZI := isub (131308881243/10000000000) (175929966081/10000000000) g3 g4 (by norm_num)
  have hPR2 : (81358463/2500000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (16717943257/5000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (21278923319/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (6387294131/1250000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (81358463/2500000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (21278923319/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (13/16) (27/32) (3557/256) (1291785/8388608) (81358463/2500000000) (21278923319/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (27/32) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-5/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2337039/4194304) := rpow_mid 2 (by norm_num) rp81 rp82 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (2456167034310866109/256000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1755297/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6819/2048) (9633/524288) (by norm_num) hx2
  have hc2r : (-4929071837/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957561683/2000000000) := cos_encl2 _ (6819/2048) (isub (-4929071837/5000000000) (-1957561683/2000000000) (imul_py (-4911902569/5000000000) (-9822146951/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4292317/1250000000) (4292317/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1024707539/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688104457/10000000000) := sin_encl2 _ (6819/2048) (iadd (-1024707539/5000000000) (-1688104457/10000000000) (imul_py (-934458749/5000000000) (-1868602037/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-9024879/500000000) (9024879/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4929071837/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957561683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1024707539/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688104457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-686611719/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1067367739/2000000000) := imul_px (-686611719/1250000000) (-1067367739/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1141920797/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-920445191/10000000000) := imul_px (-1141920797/10000000000) (-920445191/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (563388281/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (932632261/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1141920797/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-920445191/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1659927/4194304) := rpow_mid 3 (by norm_num) rp83 rp84 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (3892932644892145243/256000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (173041/65536) (176847/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5467/2048) (1903/65536) (by norm_num) hx3
  have hc3r : (-9037949419/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4385032009/5000000000) := cos_encl2 _ (5467/2048) (isub (-9037949419/10000000000) (-4385032009/5000000000) (imul_py (-1113235503/1250000000) (-8902129413/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-26413079/2000000000) (26413079/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2143789981/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2403353083/5000000000) := sin_encl2 _ (5467/2048) (iadd (2143789981/5000000000) (2403353083/5000000000) (imul_nn (142068261/312500000) (284256361/625000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-25860439/1000000000) (25860439/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9037949419/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4385032009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2143789981/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2403353083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-223552231/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3353679067/10000000000) := imul_px (-223552231/625000000) (-3353679067/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1639573797/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (118893107/625000000) := imul_nn (1639573797/10000000000) (118893107/625000000) hp3 hs3 (by norm_num)
  have hS3 : (116283819/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (654741119/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (497653/10000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (981844521/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 4 (by norm_num) rp85 rp86 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (4912334068625027673/256000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (177863/524288) (216377/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (385/1024) (19257/524288) (by norm_num) hx4
  have hc4r : (4580177881/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1179544977/1250000000) := cos_encl2 _ (385/1024) (isub (4580177881/5000000000) (1179544977/1250000000) (imul_nn (371808827/400000000) (9301494903/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-134864913/10000000000) (134864913/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (51995181/156250000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4013452697/10000000000) := sin_encl2 _ (385/1024) (iadd (51995181/156250000) (4013452697/10000000000) (imul_nn (3669333749/10000000000) (917952633/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-68328433/2000000000) (68328433/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4580177881/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1179544977/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (51995181/156250000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4013452697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2723388883/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2929655871/10000000000) := imul_nn (2723388883/10000000000) (2929655871/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (494664099/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1246035069/10000000000) := imul_nn (494664099/5000000000) (1246035069/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (730731887/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4239138109/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (743490599/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (222787959/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4314835/16777216) := rpow_mid 5 (by norm_num) rp87 rp88 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (11406086485413854529/512000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594095/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7107/2048) (44689/1048576) (by norm_num) hx5
  have hc5r : (-9602426593/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318735903/10000000000) := cos_encl2 _ (7107/2048) (isub (-9602426593/10000000000) (-9318735903/10000000000) (imul_py (-9464879151/10000000000) (-1891256669/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-68773721/5000000000) (68773721/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3630773881/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2821080163/10000000000) := sin_encl2 _ (7107/2048) (iadd (-3630773881/10000000000) (-2821080163/10000000000) (imul_py (-806848137/2500000000) (-403057687/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-403381333/10000000000) (403381333/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9602426593/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318735903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3630773881/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2821080163/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2469592473/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-569767933/2500000000) := imul_px (-2469592473/10000000000) (-569767933/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-933777703/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-689948091/10000000000) := imul_px (-933777703/10000000000) (-689948091/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (592033481/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1960066377/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (110640699/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1537931499/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3699603/16777216) := rpow_mid 6 (by norm_num) rp89 rp90 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (12698199358412606527/512000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120359/524288) (3170073/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6143/1024) (24857/524288) (by norm_num) hx6
  have hc6r : (4727631631/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (97318877/100000000) := cos_encl2 _ (6143/1024) (isub (4727631631/5000000000) (97318877/100000000) (imul_nn (479409067/500000000) (4799484811/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-66459039/5000000000) (66459039/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-130345069/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234528301/1000000000) := sin_encl2 _ (6143/1024) (iadd (-130345069/400000000) (-234528301/1000000000) (imul_py (-350441289/1250000000) (-2800379423/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-455096413/10000000000) (455096413/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727631631/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (97318877/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-130345069/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-234528301/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1971473373/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2146012839/10000000000) := imul_nn (1971473373/10000000000) (2146012839/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-718571259/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-489004153/10000000000) := imul_px (-718571259/10000000000) (-489004153/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (631108067/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (256629951/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-41341941/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (524463673/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1624197/8388608) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (13790665226348383973/512000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (944845/524288) (998707/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (949/512) (26931/524288) (by norm_num) hx7
  have hc7r : (-10259237/31250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-458544841/2000000000) := cos_encl2 _ (949/512) (isub (-10259237/31250000) (-458544841/2000000000) (imul_py (-13948401/50000000) (-557199969/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-12331891/250000000) (12331891/250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1889407593/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218287611/1250000000) := sin_encl2 _ (949/512) (iadd (1889407593/2000000000) (1218287611/1250000000) (imul_nn (9590334927/10000000000) (4801501963/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-71648481/5000000000) (71648481/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-10259237/31250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-458544841/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1889407593/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1218287611/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-635643843/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-417725227/10000000000) := imul_px (-635643843/10000000000) (-417725227/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (215151591/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1887072643/10000000000) := imul_nn (215151591/1250000000) (1887072643/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (629974123/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3688353989/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (388961241/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2935999989/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 8 (by norm_num) rp93 rp94 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (14737002205878371387/512000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1913665/524288) (1971391/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1897/512) (28863/524288) (by norm_num) hx8
  have hc8r : (-874803687/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8147123059/10000000000) := cos_encl2 _ (1897/512) (isub (-874803687/1000000000) (-8147123059/10000000000) (imul_py (-8453985341/10000000000) (-2110293647/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-294051529/10000000000) (294051529/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-580676763/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4867859313/10000000000) := sin_encl2 _ (1897/512) (iadd (-580676763/1000000000) (-4867859313/10000000000) (imul_py (-5341360489/10000000000) (-2666633227/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-465407141/10000000000) (465407141/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-874803687/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8147123059/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-580676763/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4867859313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-756656601/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-264137527/2000000000) := imul_px (-756656601/5000000000) (-264137527/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1004506297/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-789103289/10000000000) := imul_px (-1004506297/10000000000) (-789103289/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (100658329/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1183833177/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (551338667/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (21468967/100000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-92486967/2500000000) (-125822911/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (7631517837/10000000000) (29830123289/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-756656601/625000000) (-264137527/250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-4844935647/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9569399649/5000000000) := iadd (-4844935647/10000000000) (9569399649/5000000000) (iadd (7261569969/10000000000) (14852150189/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13932921437/10000000000) (16448807073/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-33545261/1000000000) (-68917333/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (-1004506297/1250000000) (-789103289/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (10157332541/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (10317279283/2500000000) := isub (10157332541/5000000000) (10317279283/2500000000) (isub (1400183877/1000000000) (8308266689/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (27/32) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (11/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (82542977/5000000000) (59113797/2500000000) hM hr8 (by norm_num)
  have u2 := imul_px (-2791428827/2000000000) (-10922607439/10000000000) hT hi8 (by norm_num)
  have hY := iadd (-13792058181/10000000000) (-10686152251/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21026777577/10000000000) (-9140344989/5000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (98637911/10000000000) (156954109/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-10591865843/5000000000) (-18379327889/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/256) (-27/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1931947174073/10000000000) (-1917008094787/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (19032470703/2000000000) (10671/1024) hT h2s (by norm_num)
  have g1 := imul_nx (126588444349/5000000000) (29236411641/1000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-10467858101/10000000000) (-3754646307/5000000000) hwi hi8 (by norm_num)
  have hZ := iadd (242709030597/10000000000) (71213705949/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-15770083183/10000000000) (-314199359/250000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (151271739263/10000000000) (194065310183/10000000000) hw hi8 (by norm_num)
  have hZI := isub (-104917696683/5000000000) (-163839713623/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1513179773/5000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (29002066137/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13659271839/5000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (12538579823/2500000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1513179773/5000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13659271839/5000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (27/32) (7/8) (3557/256) (11337/65536) (1513179773/5000000000) (13659271839/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (1232762260624206399/128000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1764805/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6875/2048) (4805/524288) (by norm_num) hx2
  have hc2r : (-9788619401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1949808461/2000000000) := cos_encl2 _ (6875/2048) (isub (-9788619401/10000000000) (-1949808461/2000000000) (imul_py (-2442258997/2500000000) (-4884312859/5000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-19583413/10000000000) (19583413/10000000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-89053457/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023591981/5000000000) := sin_encl2 _ (6875/2048) (iadd (-89053457/400000000) (-1023591981/5000000000) (imul_py (-267100633/1250000000) (-2136715323/10000000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-89531361/10000000000) (89531361/10000000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9788619401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1949808461/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-89053457/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1023591981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1455087371/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2836299947/5000000000) := imul_px (-1455087371/2500000000) (-2836299947/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-264757583/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-297794777/2500000000) := imul_px (-264757583/2000000000) (-297794777/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1044912629/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2163700053/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-264757583/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-297794777/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (1953881955394576073/128000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (714985/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1389/512) (3817/262144) (by norm_num) hx3
  have hc3r : (-1144448521/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033569097/10000000000) := cos_encl2 _ (1389/512) (isub (-1144448521/1250000000) (-9033569097/10000000000) (imul_py (-9095060703/10000000000) (-4547048281/5000000000) pt98.1 hd3.1 (by norm_num)) (imul_px (-12105493/2000000000) (12105493/2000000000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1006008823/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4289336847/10000000000) := sin_encl2 _ (1389/512) (iadd (1006008823/2500000000) (4289336847/10000000000) (imul_nn (2078232869/5000000000) (4156906401/10000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-66215223/5000000000) (66215223/5000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1144448521/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033569097/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1006008823/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4289336847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2008239339/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-478650233/1250000000) := imul_px (-2008239339/5000000000) (-478650233/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (426432877/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (940847801/5000000000) := imul_nn (426432877/2500000000) (940847801/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (81585919/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (249099121/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (381943593/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (345258247/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (2465524521250066803/128000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (235393/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (441/1024) (9601/524288) (by norm_num) hx4
  have hc4r : (900891379/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832667401/2000000000) := cos_encl2 _ (441/1024) (isub (900891379/1000000000) (1832667401/2000000000) (imul_nn (70979403/78125000) (9086887211/10000000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-38224897/5000000000) (38224897/5000000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2003820003/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4341146413/10000000000) := sin_encl2 _ (441/1024) (iadd (2003820003/5000000000) (4341146413/10000000000) (imul_nn (4174043213/10000000000) (2087371603/5000000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-166403207/10000000000) (166403207/10000000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (900891379/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832667401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2003820003/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4341146413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (762522887/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1619865089/5000000000) := imul_nn (762522887/2500000000) (1619865089/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (135684159/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (767413827/5000000000) := imul_nn (135684159/1000000000) (767413827/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1606631693/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (186896421/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1738785183/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (556336037/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (5724770654524775019/256000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841733/524288) (1864123/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3619/1024) (11195/524288) (by norm_num) hx5
  have hc5r : (-9320915457/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-572214149/625000000) := cos_encl2 _ (3619/1024) (isub (-9320915457/10000000000) (-572214149/625000000) (imul_py (-1154903007/1250000000) (-1847423557/2000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-81691401/10000000000) (81691401/10000000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2011541061/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-113363873/312500000) := sin_encl2 _ (3619/1024) (iadd (-2011541061/5000000000) (-113363873/312500000) (imul_py (-1912899557/5000000000) (-119528967/312500000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-3082547/156250000) (3082547/156250000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9320915457/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-572214149/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2011541061/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-113363873/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2787605081/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-81368831/312500000) := imul_px (-2787605081/10000000000) (-81368831/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-601591347/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1031701669/10000000000) := imul_px (-601591347/5000000000) (-1031701669/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (85131661/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (283531457/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (535602489/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1193642479/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (6373288432040869397/256000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6389549/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12431/2048) (24877/1048576) (by norm_num) hx6
  have hc6r : (4860130573/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4911741593/5000000000) := cos_encl2 _ (12431/2048) (isub (4860130573/5000000000) (4911741593/5000000000) (imul_nn (1221312117/1250000000) (2443311849/2500000000) pt107.1 hd6.1 (by norm_num)) (imul_nx (-5023579/1000000000) (5023579/1000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2349325601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1884997779/10000000000) := sin_encl2 _ (12431/2048) (iadd (-2349325601/10000000000) (-1884997779/10000000000) (imul_py (-1058729823/5000000000) (-1058431867/5000000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-46373191/2000000000) (46373191/2000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860130573/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4911741593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2349325601/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1884997779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1198718087/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (320303963/1250000000) := imul_nn (1198718087/5000000000) (320303963/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-612815871/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-464921857/10000000000) := imul_px (-612815871/10000000000) (-464921857/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2823094479/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (924139383/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-38606691/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (364360311/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (6921602400186426103/256000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1997291/1048576) (2051605/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1977/1024) (27157/1048576) (by norm_num) hx7
  have hc7r : (-1881951903/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65558481/200000000) := cos_encl2 _ (1977/1024) (isub (-1881951903/5000000000) (-65558481/200000000) (imul_py (-704300889/2000000000) (-3520323411/10000000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-242399361/10000000000) (242399361/10000000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4632545967/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4725318649/5000000000) := sin_encl2 _ (1977/1024) (iadd (4632545967/5000000000) (4725318649/5000000000) (imul_nn (1169536893/1250000000) (1169929261/1250000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-9120321/1000000000) (9120321/1000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1881951903/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-65558481/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4632545967/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4725318649/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-874611669/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-716746759/10000000000) := imul_px (-874611669/10000000000) (-716746759/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2025893377/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (219602787/1000000000) := imul_nn (2025893377/10000000000) (219602787/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (194848281/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2979810773/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (389735999/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (731187123/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (7396573563751850857/256000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (4000395/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7757/2048) (28811/1048576) (by norm_num) hx8
  have hc8r : (-1630071861/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7816529733/10000000000) := cos_encl2 _ (7757/2048) (isub (-1630071861/2000000000) (-7816529733/10000000000) (imul_py (-319398063/400000000) (-7981937463/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-16540773/1000000000) (16540773/1000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6239409333/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22649777/39062500) := sin_encl2 _ (7757/2048) (iadd (-6239409333/10000000000) (-22649777/39062500) (imul_py (-3010006161/5000000000) (-6017739923/10000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-219397011/10000000000) (219397011/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1630071861/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7816529733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6239409333/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-22649777/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-856701671/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-384959133/2500000000) := imul_px (-856701671/5000000000) (-384959133/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-655837639/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1142258847/10000000000) := imul_px (-655837639/5000000000) (-1142258847/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (58769867/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1439974241/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (637004717/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (356497929/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp117 rp118 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (1953881955395401297/64000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658809/1048576) (5719879/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1389/256) (30535/1048576) (by norm_num) hx9
  have hc9r : (632105799/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1691054753/2500000000) := cos_encl2 _ (1389/256) (isub (632105799/1000000000) (1691054753/2500000000) (imul_nn (3270625583/5000000000) (1636006459/2500000000) pt116.1 hd9.1 (by norm_num)) (imul_nx (-27524147/1250000000) (27524147/1250000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7752028157/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-36838461/50000000) := sin_encl2 _ (1389/256) (iadd (-7752028157/10000000000) (-36838461/50000000) (imul_py (-756146321/1000000000) (-7558257147/10000000000) pt116.2 hd9.1 (by norm_num)) (imul_px (-190564947/10000000000) (190564947/10000000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (632105799/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1691054753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7752028157/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-36838461/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (28394059/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (650887737/5000000000) := imul_nn (28394059/250000000) (650887737/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-745939783/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1323820711/10000000000) := imul_px (-745939783/5000000000) (-1323820711/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (342710457/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (548349943/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-854874849/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (229334467/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp120 rp121 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (819029517577649227/25600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (334711/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1245/2048) (15991/524288) (by norm_num) hx10
  have hc10r : (8030412151/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1047829801/1250000000) := cos_encl2 _ (1245/2048) (isub (8030412151/10000000000) (1047829801/1250000000) (imul_nn (8204616253/10000000000) (4104217153/5000000000) pt119.1 hd10.1 (by norm_num)) (imul_px (-87102051/5000000000) (87102051/5000000000) pt119.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729257731/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (596189337/1000000000) := sin_encl2 _ (1245/2048) (iadd (2729257731/5000000000) (596189337/1000000000) (imul_nn (5708876091/10000000000) (5711532741/10000000000) pt119.2 hd10.1 (by norm_num)) (imul_px (-250360629/10000000000) (250360629/10000000000) pt119.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8030412151/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1047829801/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729257731/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (596189337/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1328885189/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1490668439/10000000000) := imul_nn (1328885189/10000000000) (1490668439/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (451641847/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1060192013/10000000000) := imul_nn (451641847/5000000000) (1060192013/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2699727017/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2116209077/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (9681769/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1518860947/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (4264656742670236369/128000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (996815/524288) (1030193/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3959/2048) (16689/524288) (by norm_num) hx11
  have hc11r : (-768399327/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3244895909/10000000000) := cos_encl2 _ (3959/2048) (isub (-768399327/2000000000) (-3244895909/10000000000) (imul_py (-886086027/2500000000) (-885637109/2500000000) pt122.1 hd11.1 (by norm_num)) (imul_px (-297652527/10000000000) (297652527/10000000000) pt122.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1846649747/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4731815713/5000000000) := sin_encl2 _ (3959/2048) (iadd (1846649747/2000000000) (4731815713/5000000000) (imul_nn (467303569/500000000) (9350808781/10000000000) pt122.2 hd11.1 (by norm_num)) (imul_nx (-22564529/2000000000) (22564529/2000000000) pt122.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-768399327/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3244895909/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1846649747/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4731815713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-318040839/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-498439341/10000000000) := imul_px (-318040839/5000000000) (-498439341/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1418293389/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1566800579/10000000000) := imul_nn (1418293389/10000000000) (1566800579/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2063645339/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3733978813/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (733351117/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1542830763/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2407737/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1301081/8388608) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (8838812953292583091/256000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3261787/1048576) (3330725/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3219/1024) (34469/1048576) (by norm_num) hx12
  have hc12r : (-10000625717/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999393289/1000000000) := cos_encl2 _ (3219/1024) (isub (-10000625717/10000000000) (-999393289/1000000000) (imul_py (-9999980753/10000000000) (-4997288927/5000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-161241/2500000000) (161241/2500000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-69668339/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309111643/10000000000) := sin_encl2 _ (3219/1024) (iadd (-69668339/2000000000) (309111643/10000000000) (imul_py (-19620327/10000000000) (-784389/400000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-41090171/1250000000) (41090171/1250000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10000625717/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-999393289/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-69668339/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (309111643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-775553233/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1434252381/10000000000) := imul_px (-775553233/5000000000) (-1434252381/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-17289/3200000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (47943507/10000000000) := imul_px (-17289/3200000) (47943507/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (512538873/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (71866451/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1412674109/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3133605033/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282723/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1225273/8388608) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (9123524864487350643/256000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4499265/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4359/1024) (35649/1048576) (by norm_num) hx13
  have hc13r : (-2352447087/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-40917437/100000000) := cos_encl2 _ (4359/1024) (isub (-2352447087/5000000000) (-40917437/100000000) (imul_py (-879918047/2000000000) (-4397047639/10000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-305303939/10000000000) (305303939/10000000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9129753721/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-353016539/400000000) := sin_encl2 _ (4359/1024) (iadd (-9129753721/10000000000) (-353016539/400000000) (imul_py (-4490089247/5000000000) (-4487494351/5000000000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-149575227/10000000000) (149575227/10000000000) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2352447087/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-40917437/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9129753721/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-353016539/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-137443061/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-110323911/2000000000) := imul_px (-137443061/2000000000) (-110323911/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1333527653/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1189778983/10000000000) := imul_px (-1333527653/10000000000) (-1189778983/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-10917277/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1748106877/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9893307/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (38876521/200000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-2731417/62500000) (10917277/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (549851453/5000000000) (27059805023/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-1786759793/2000000000) (-1434210843/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-8271122779/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (4983104979/2500000000) := iadd (-8271122779/10000000000) (4983104979/2500000000) (iadd (331338093/5000000000) (27103474131/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-243165287/1000000000) (24335218293/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-485956513/10000000000) (-17313287/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-17335859489/10000000000) (-15467126779/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3263196799/2500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (8431406859/2000000000) := isub (3263196799/2500000000) (8431406859/2000000000) (isub (-2414339583/10000000000) (12410587403/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (120666777/10000000000) (171803827/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-9281951511/5000000000) (-16531421259/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-3688647249/2000000000) (-2044952179/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4783327233/5000000000) (-1532899029/2000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (32533019/1250000000) (166690957/5000000000) hM hi13 (by norm_num)
  have hYI := isub (-495001819/500000000) (-7924759297/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-242483407259/1250000000) (-483055152893/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (3557/512) (78305053711/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (106585067391/10000000000) (66655323471/5000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-208843909/200000000) (-8265710629/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (96142871941/10000000000) (125044936313/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5381243137/10000000000) (-958061893/2500000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (28736443427/1250000000) (258686663179/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-66016976579/2500000000) (-58430948747/2500000000) g3 g4 (by norm_num)
  have hPR2 : (262493199/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (1872225509/625000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7661211927/5000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (4560882303/1000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (262493199/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7661211927/5000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (3/4) (25/32) (14255/1024) (1225273/8388608) (262493199/5000000000) (7661211927/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (988081305886874457/102400000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3529167/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (27/8) (9777/1048576) (by norm_num) hx2
  have hc2r : (-4875202733/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2426712637/2500000000) := cos_encl2 _ (27/8) (isub (-4875202733/5000000000) (-2426712637/2500000000) (imul_py (-486441973/500000000) (-4864208277/5000000000) pt131.1 hd2.1 (by norm_num)) (imul_nx (-10783003/5000000000) (10783003/5000000000) pt131.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403650543/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-555531291/2500000000) := sin_encl2 _ (27/8) (iadd (-2403650543/10000000000) (-555531291/2500000000) (imul_py (-3700701/16000000) (-1156418791/5000000000) pt131.2 hd2.1 (by norm_num)) (imul_nx (-45356209/5000000000) (45356209/5000000000) pt131.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4875202733/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2426712637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403650543/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-555531291/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-724703417/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2824025051/5000000000) := imul_px (-724703417/1250000000) (-2824025051/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1429219549/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1292970793/10000000000) := imul_px (-1429219549/10000000000) (-1292970793/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (525296583/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2175974949/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1429219549/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1292970793/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (1566071817495062239/102400000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1429801/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5615/2048) (7639/524288) (by norm_num) hx3
  have hc3r : (-579234359/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-572082643/625000000) := cos_encl2 _ (5615/2048) (isub (-579234359/625000000) (-572082643/625000000) (imul_py (-9211024873/10000000000) (-9210047159/10000000000) pt132.1 hd3.1 (by norm_num)) (imul_px (-56724871/10000000000) (56724871/10000000000) pt132.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758581813/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (100685217/250000000) := sin_encl2 _ (5615/2048) (iadd (3758581813/10000000000) (100685217/250000000) (imul_nn (1946394311/5000000000) (3893201871/10000000000) pt132.2 hd3.1 (by norm_num)) (imul_nx (-134206809/10000000000) (134206809/10000000000) pt132.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-579234359/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-572082643/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758581813/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (100685217/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-63526297/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-484995443/1250000000) := imul_px (-63526297/156250000) (-484995443/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (796604771/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1766789943/10000000000) := imul_nn (796604771/5000000000) (1766789943/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17086207/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (235993177/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (163989993/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9476383/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (1976162611775074629/102400000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (509257/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (957/2048) (19273/1048576) (by norm_num) hx4
  have hc4r : (2210910261/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9010741221/10000000000) := cos_encl2 _ (957/2048) (isub (2210910261/2500000000) (9010741221/10000000000) (imul_nn (8926437099/10000000000) (4463972583/5000000000) pt133.1 hd4.1 (by norm_num)) (imul_px (-16559211/2000000000) (16559211/2000000000) pt133.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4339783497/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (933747723/2000000000) := sin_encl2 _ (957/2048) (iadd (4339783497/10000000000) (933747723/2000000000) (imul_nn (1125970151/2500000000) (1126160377/2500000000) pt133.2 hd4.1 (by norm_num)) (imul_px (-164097107/10000000000) (164097107/10000000000) pt133.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2210910261/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9010741221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4339783497/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (933747723/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2994136189/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3185779399/10000000000) := imul_nn (2994136189/10000000000) (3185779399/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (367323333/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (330129807/2000000000) := imul_nn (367323333/2500000000) (330129807/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (626165169/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3657765753/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (65331333/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (424893637/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (4588507488346959117/204800000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (931991/262144) (943209/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7325/2048) (5609/262144) (by norm_num) hx5
  have hc5r : (-2289649173/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8976159353/10000000000) := cos_encl2 _ (7325/2048) (isub (-2289649173/2500000000) (-8976159353/10000000000) (imul_py (-453420797/500000000) (-1813268021/2000000000) pt134.1 hd5.1 (by norm_num)) (imul_nx (-5636297/625000000) (5636297/625000000) pt134.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-440874977/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2009858889/5000000000) := sin_encl2 _ (7325/2048) (iadd (-440874977/1000000000) (-2009858889/5000000000) (imul_py (-2107358083/5000000000) (-2106875691/5000000000) pt134.2 hd5.1 (by norm_num)) (imul_nx (-48508401/2500000000) (48508401/2500000000) pt134.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2289649173/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8976159353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-440874977/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2009858889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2739060427/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2552819061/10000000000) := imul_px (-2739060427/10000000000) (-2552819061/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-82407767/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1143207441/10000000000) := imul_px (-82407767/625000000) (-1143207441/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (195882709/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (276236673/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (314759053/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (122657593/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (5108306246766521971/204800000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389333/1048576) (6439339/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (783/128) (25003/1048576) (by norm_num) hx6
  have hc6r : (2455083941/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9901939903/10000000000) := cos_encl2 _ (783/128) (isub (2455083941/2500000000) (9901939903/10000000000) (imul_nn (1971947189/2000000000) (4931269861/5000000000) pt135.1 hd6.1 (by norm_num)) (imul_nx (-39400181/10000000000) (39400181/10000000000) pt135.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-471883633/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416725811/10000000000) := sin_encl2 _ (783/128) (iadd (-471883633/2500000000) (-1416725811/10000000000) (imul_py (-413091261/2500000000) (-1651895299/10000000000) pt135.2 hd6.1 (by norm_num)) (imul_px (-14698093/625000000) (14698093/625000000) pt135.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2455083941/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9901939903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-471883633/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1416725811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (151382431/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (645724237/2500000000) := imul_nn (151382431/625000000) (645724237/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-246179397/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-349425767/10000000000) := imul_px (-246179397/5000000000) (-349425767/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1406942157/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (92196091/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-177599741/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (631834977/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (5547789834954034529/204800000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2051091/1048576) (2105325/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4059/2048) (27117/1048576) (by norm_num) hx7
  have hc7r : (-4233578083/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1879063571/5000000000) := cos_encl2 _ (4059/2048) (isub (-4233578083/10000000000) (-1879063571/5000000000) (imul_py (-999130203/2500000000) (-3995184413/10000000000) pt136.1 hd7.1 (by norm_num)) (imul_px (-237057271/10000000000) (237057271/10000000000) pt136.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906025063/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9270022219/10000000000) := sin_encl2 _ (4059/2048) (iadd (906025063/1000000000) (9270022219/10000000000) (imul_nn (4581801901/5000000000) (9166669047/10000000000) pt136.2 hd7.1 (by norm_num)) (imul_nx (-25838293/2500000000) (25838293/2500000000) pt136.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4233578083/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1879063571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906025063/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9270022219/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-19674981/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-164349473/2000000000) := imul_px (-19674981/200000000) (-164349473/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (990551517/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2154058663/10000000000) := imul_nn (990551517/5000000000) (2154058663/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (57191727/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (114643851/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1803503293/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (69647341/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (5928487835326546751/204800000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4000089/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7869/2048) (28839/1048576) (by norm_num) hx8
  have hc8r : (-3910641861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7463742901/10000000000) := cos_encl2 _ (7869/2048) (isub (-3910641861/5000000000) (-7463742901/10000000000) (imul_py (-1528791763/2000000000) (-238783369/312500000) pt137.1 hd8.1 (by norm_num)) (imul_nx (-177324907/10000000000) (177324907/10000000000) pt137.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-832212973/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-623480149/1000000000) := sin_encl2 _ (7869/2048) (iadd (-832212973/1250000000) (-623480149/1000000000) (imul_py (-161186797/250000000) (-3222516697/5000000000) pt137.2 hd8.1 (by norm_num)) (imul_nx (-6569747/312500000) (6569747/312500000) pt137.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3910641861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7463742901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-832212973/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-623480149/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-411055917/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1470338421/10000000000) := imul_px (-411055917/2500000000) (-1470338421/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-349902731/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-15353001/125000000) := imul_px (-349902731/2500000000) (-15353001/125000000) hp8 hs8 (by norm_num)
  have hS8 : (46477899/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (697878927/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (403892369/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (38941339/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp117 rp118 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (1566071817495723671/51200000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1429801/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5615/1024) (7639/262144) (by norm_num) hx9
  have hc9r : (6756639407/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3588796759/5000000000) := cos_encl2 _ (5615/1024) (isub (6756639407/10000000000) (3588796759/5000000000) (imul_nn (3482818543/5000000000) (6968595839/10000000000) pt138.1 hd9.1 (by norm_num)) (imul_nx (-208997679/10000000000) (208997679/10000000000) pt138.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1843786007/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6965962531/10000000000) := sin_encl2 _ (5615/1024) (iadd (-1843786007/2500000000) (-6965962531/10000000000) (imul_py (-7172075853/10000000000) (-3584515353/5000000000) pt138.2 hd9.1 (by norm_num)) (imul_px (-8122727/400000000) (8122727/400000000) pt138.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6756639407/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3588796759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1843786007/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6965962531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1214027261/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1381329491/10000000000) := imul_nn (1214027261/10000000000) (1381329491/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1419348131/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1251638263/10000000000) := imul_px (-1419348131/10000000000) (-1251638263/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1399938857/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (555417469/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-507727881/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (306015297/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp120 rp121 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (656467010012335661/20480000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (334531/524288) (366397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1369/2048) (15933/524288) (by norm_num) hx10
  have hc10r : (306232661/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4018068747/5000000000) := cos_encl2 _ (1369/2048) (isub (306232661/400000000) (4018068747/5000000000) (imul_nn (3922082537/5000000000) (1569557789/2000000000) pt139.1 hd10.1 (by norm_num)) (imul_px (-188348549/10000000000) (188348549/10000000000) pt139.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5956403797/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1287250197/2000000000) := sin_encl2 _ (1369/2048) (iadd (5956403797/10000000000) (1287250197/2000000000) (imul_nn (3097448211/5000000000) (154943959/250000000) pt139.2 hd10.1 (by norm_num)) (imul_px (-1907941/80000000) (1907941/80000000) pt139.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (306232661/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4018068747/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5956403797/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1287250197/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (633448259/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1429050849/10000000000) := imul_nn (633448259/5000000000) (1429050849/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (246418759/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (572273057/5000000000) := imul_nn (246418759/2500000000) (572273057/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (21334683/80000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2103069097/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-14890363/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1450561411/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (3418199711372742167/102400000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1030187/524288) (1063381/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4089/2048) (16597/524288) (by norm_num) hx11
  have hc11r : (-4418662811/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3839996861/10000000000) := cos_encl2 _ (4089/2048) (isub (-4418662811/10000000000) (-3839996861/10000000000) (imul_py (-516295577/1250000000) (-258018441/625000000) pt140.1 hd11.1 (by norm_num)) (imul_px (-57659639/2000000000) (57659639/2000000000) pt140.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4485914877/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4618948407/5000000000) := sin_encl2 _ (4089/2048) (iadd (4485914877/5000000000) (4618948407/5000000000) (imul_nn (1137822709/1250000000) (142299139/156250000) pt140.2 hd11.1 (by norm_num)) (imul_nx (-65375959/5000000000) (65375959/5000000000) pt140.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4418662811/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3839996861/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4485914877/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4618948407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-731554637/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-294925563/5000000000) := imul_px (-731554637/10000000000) (-294925563/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (689068777/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (764713957/5000000000) := imul_nn (689068777/5000000000) (764713957/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (967640369/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (904071767/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (337089207/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (119199573/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2407737/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1301081/8388608) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (7084468858542916613/204800000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1699619/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1643/512) (17187/524288) (by norm_num) hx12
  have hc12r : (-499968787/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1989972807/2000000000) := cos_encl2 _ (1643/512) (isub (-499968787/500000000) (-1989972807/2000000000) (imul_py (-9977300373/10000000000) (-4985969701/5000000000) pt141.1 hd12.1 (by norm_num)) (imul_nx (-22075367/10000000000) (22075367/10000000000) pt141.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-200095819/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-345973501/10000000000) := sin_encl2 _ (1643/512) (iadd (-200095819/2000000000) (-345973501/10000000000) (imul_py (-134681443/2000000000) (-673045381/10000000000) pt141.2 hd12.1 (by norm_num)) (imul_nx (-8176797/250000000) (8176797/250000000) pt141.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-499968787/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1989972807/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-200095819/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-345973501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-775456297/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1427927957/10000000000) := imul_px (-775456297/5000000000) (-1427927957/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-620701/40000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-9930291/2000000000) := imul_px (-620701/40000000) (-9930291/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (24023009/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2188359111/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (596590789/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (293033787/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282723/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1225273/8388608) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (7312670618120167749/204800000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2249367/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (1107/256) (17769/524288) (by norm_num) hx13
  have hc13r : (-4098656537/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-173453893/500000000) := cos_encl2 _ (1107/256) (isub (-4098656537/10000000000) (-173453893/500000000) (imul_py (-946238523/2500000000) (-756556061/2000000000) pt142.1 hd13.1 (by norm_num)) (imul_nx (-62740489/2000000000) (62740489/2000000000) pt142.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9384310129/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4561218643/5000000000) := sin_encl2 _ (1107/256) (iadd (-9384310129/10000000000) (-4561218643/5000000000) (imul_py (-2314007921/2500000000) (-9250715731/10000000000) pt142.2 hd13.1 (by norm_num)) (imul_nx (-25655689/2000000000) (25655689/2000000000) pt142.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4098656537/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-173453893/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9384310129/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4561218643/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-598665857/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-46767621/1000000000) := imul_px (-598665857/10000000000) (-46767621/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-34267729/250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-307455401/2500000000) := imul_px (-34267729/250000000) (-307455401/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-214297713/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1720682901/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-88763791/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (850258133/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2134553/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1159029/8388608) := rpow_mid 14 (by norm_num) rp144 rp145 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (94049405584130329/2560000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2826829/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10971/2048) (18253/524288) (by norm_num) hx14
  have hc14r : (5726402943/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143322659/5000000000) := cos_encl2 _ (10971/2048) (isub (5726402943/10000000000) (3143322659/5000000000) (imul_nn (1501175873/2500000000) (6008344769/10000000000) pt143.1 hd14.1 (by norm_num)) (imul_nx (-278300549/10000000000) (278300549/10000000000) pt143.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8202914149/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3889855297/5000000000) := sin_encl2 _ (10971/2048) (iadd (-8202914149/10000000000) (-3889855297/5000000000) (imul_py (-7993734619/10000000000) (-1997222531/2500000000) pt143.2 hd14.1 (by norm_num)) (imul_px (-20917953/1000000000) (20917953/1000000000) pt143.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5726402943/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3143322659/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8202914149/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3889855297/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (145713217/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (868607073/10000000000) := imul_nn (145713217/2000000000) (868607073/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-566686117/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-39592277/400000000) := imul_px (-566686117/5000000000) (-39592277/400000000) hp14 hs14 (by norm_num)
  have hS14 : (128567093/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1294644987/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-163862477/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (710709341/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-323661247/5000000000) (-56248103/5000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-9141733971/5000000000) (4956225981/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (1019992519/1000000000) (6080249511/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-4365432623/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (10980227389/5000000000) := iadd (-4365432623/5000000000) (10980227389/5000000000) (iadd (-4732697609/2500000000) (2449988939/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (447442361/625000000) (4514189381/1250000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-22209667/1250000000) (163862477/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (-3966802819/2500000000) (-277145939/200000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (5172162443/2500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (2607920183/500000000) := isub (5172162443/2500000000) (2607920183/500000000) (isub (3415676411/5000000000) (567049881/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-217151769/10000000000) (-159373831/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-39518609/25000000) (-551160067/400000000) hT hi14 (by norm_num)
  have hY := iadd (-16024595369/10000000000) (-6969187753/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5071147237/5000000000) (12114693571/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (27065033/1250000000) (283343059/10000000000) hM hi14 (by norm_num)
  have hYI := isub (1971790283/2000000000) (11898173307/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-243401913643/1250000000) (-1939554758071/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (69604492187/10000000000) (78453369141/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-84568249509/5000000000) (-141309381673/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-355667481/400000000) (-6889500837/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-178028186043/10000000000) (-14819888251/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5071147237/10000000000) (3407257567/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (38395694619/2000000000) (220691976501/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-13476301829/625000000) (-185163957961/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-2821369077/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (14545308129/5000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (67280529/50000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (46126761537/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_zero
  have hdI : (67280529/50000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (3/4) (25/32) (7141/512) (1159029/8388608) (0) (67280529/50000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (25/32) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-7/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4881017/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (1232762260624206399/128000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1774533/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3447/1024) (9669/524288) (by norm_num) hx2
  have hc2r : (-2447467247/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706057153/10000000000) := cos_encl2 _ (3447/1024) (isub (-2447467247/2500000000) (-9706057153/10000000000) (imul_py (-4874395997/5000000000) (-9747134147/10000000000) pt146.1 hd2.1 (by norm_num)) (imul_nx (-20538497/5000000000) (20538497/5000000000) pt146.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-601782809/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023587507/5000000000) := sin_encl2 _ (3447/1024) (iadd (-601782809/2500000000) (-1023587507/5000000000) (imul_py (-2227342513/10000000000) (-2226963737/10000000000) pt146.2 hd2.1 (by norm_num)) (imul_nx (-179788723/10000000000) (179788723/10000000000) pt146.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447467247/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706057153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-601782809/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1023587507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5696358319/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-345410773/625000000) := imul_px (-5696358319/10000000000) (-345410773/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-280123913/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-14570619/125000000) := imul_px (-280123913/2000000000) (-14570619/125000000) hp2 hs2 (by norm_num)
  have hS2 : (4303641681/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (279589227/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-280123913/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-14570619/125000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7111629/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (1953881955394576073/128000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (722665/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2793/1024) (7657/262144) (by norm_num) hx3
  have hc3r : (-4636245103/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1806710853/2000000000) := cos_encl2 _ (2793/1024) (isub (-4636245103/5000000000) (-1806710853/2000000000) (imul_py (-2288743733/2500000000) (-9151069539/10000000000) pt147.1 hd3.1 (by norm_num)) (imul_px (-58757637/5000000000) (58757637/5000000000) pt147.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (187705579/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (171625827/400000000) := sin_encl2 _ (2793/1024) (iadd (187705579/500000000) (171625827/400000000) (imul_nn (4021520497/10000000000) (2011618379/5000000000) pt147.2 hd3.1 (by norm_num)) (imul_nx (-267408917/10000000000) (267408917/10000000000) pt147.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4636245103/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1806710853/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (187705579/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (171625827/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-39304799/100000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-462495453/1250000000) := imul_px (-39304799/100000000) (-462495453/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (307521843/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1818745149/10000000000) := imul_nn (307521843/2000000000) (1818745149/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (373161781/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (96683001/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2739793/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (653095629/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2840081/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (2465524521250066803/128000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216005/524288) (254523/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (919/2048) (19259/524288) (by norm_num) hx4
  have hc4r : (8844548363/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9169344361/10000000000) := cos_encl2 _ (919/2048) (isub (8844548363/10000000000) (9169344361/10000000000) (imul_nn (4501953467/5000000000) (900998579/1000000000) pt148.1 hd4.1 (by norm_num)) (imul_px (-159358571/10000000000) (159358571/10000000000) pt148.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (400432401/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4669189843/10000000000) := sin_encl2 _ (919/2048) (iadd (400432401/1000000000) (4669189843/10000000000) (imul_nn (4335293471/10000000000) (2169110191/5000000000) pt148.2 hd4.1 (by norm_num)) (imul_px (-330969461/10000000000) (330969461/10000000000) pt148.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8844548363/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9169344361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (400432401/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4669189843/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (286748881/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (194025641/625000000) := imul_nn (286748881/1000000000) (194025641/625000000) hp4 hc4 (by norm_num)
  have hi4 : (324560221/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1580819769/10000000000) := imul_nn (324560221/2500000000) (1580819769/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3240650591/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (484734283/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (717615267/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1116957699/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1192861/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (5724770654524775019/256000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3683275/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7281/2048) (44597/1048576) (by norm_num) hx5
  have hc5r : (-9327795839/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89776557/100000000) := cos_encl2 _ (7281/2048) (isub (-9327795839/10000000000) (-89776557/100000000) (imul_py (-1831373341/2000000000) (-4574292417/5000000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-85464567/5000000000) (85464567/5000000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2204190027/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1812921757/5000000000) := sin_encl2 _ (7281/2048) (iadd (-2204190027/5000000000) (-1812921757/5000000000) (imul_py (-251183077/625000000) (-31369487/78125000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-194725411/5000000000) (194725411/5000000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9327795839/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-89776557/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2204190027/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1812921757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2652827233/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2428004807/10000000000) := imul_px (-2652827233/10000000000) (-2428004807/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-626872139/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-980608499/10000000000) := imul_px (-626872139/5000000000) (-980608499/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (293911679/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1449869457/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (11342891/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1253306899/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4137991/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (6373288432040869397/256000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339617/1048576) (6438879/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12479/2048) (49631/1048576) (by norm_num) hx6
  have hc6r : (9719831731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (198190829/200000000) := cos_encl2 _ (12479/2048) (isub (9719831731/10000000000) (198190829/200000000) (imul_nn (2452296637/2500000000) (9820186633/10000000000) pt150.1 hd6.1 (by norm_num)) (imul_nx (-89354817/10000000000) (89354817/10000000000) pt150.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-588161447/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-355229177/2500000000) := sin_encl2 _ (12479/2048) (iadd (-588161447/2500000000) (-355229177/2500000000) (imul_py (-94391929/500000000) (-471430979/2500000000) pt150.2 hd6.1 (by norm_num)) (imul_px (-58100901/1250000000) (58100901/1250000000) pt150.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9719831731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (198190829/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-588161447/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-355229177/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (453357311/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (97764953/400000000) := imul_nn (453357311/2000000000) (97764953/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-580264753/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-331375581/10000000000) := imul_px (-580264753/10000000000) (-331375581/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2854609913/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1946996641/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-398778497/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (460965659/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1834245/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (6921602400186426103/256000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1997243/1048576) (2104901/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2003/1024) (53829/1048576) (by norm_num) hx7
  have hc7r : (-2116855489/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3277308731/10000000000) := cos_encl2 _ (2003/1024) (isub (-2116855489/5000000000) (-3277308731/10000000000) (imul_py (-1878992863/5000000000) (-3753033983/10000000000) pt151.1 hd7.1 (by norm_num)) (imul_px (-118931313/2500000000) (118931313/2500000000) pt151.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4530942753/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9459931177/10000000000) := sin_encl2 _ (2003/1024) (iadd (4530942753/5000000000) (9459931177/10000000000) (imul_nn (4627401481/5000000000) (9267013721/10000000000) pt151.2 hd7.1 (by norm_num)) (imul_nx (-12057341/625000000) (12057341/625000000) pt151.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2116855489/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3277308731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4530942753/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9459931177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-925739193/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-674333777/10000000000) := imul_px (-925739193/10000000000) (-674333777/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1864558997/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2068499501/10000000000) := imul_nn (1864558997/10000000000) (2068499501/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (6027721/31250000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (643931901/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2931561/20000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2990430819/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (7396573563751850857/256000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942745/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7813/2048) (57511/1048576) (by norm_num) hx8
  have hc8r : (-81594059/100000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1865897759/2500000000) := cos_encl2 _ (7813/2048) (isub (-81594059/100000000) (-1865897759/2500000000) (imul_py (-977172183/1250000000) (-487851217/625000000) pt152.1 hd8.1 (by norm_num)) (imul_nx (-85507109/2500000000) (85507109/2500000000) pt152.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3332415553/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-289896791/500000000) := sin_encl2 _ (7813/2048) (iadd (-3332415553/5000000000) (-289896791/500000000) (imul_py (-1559018313/2500000000) (-3113346837/5000000000) pt152.2 hd8.1 (by norm_num)) (imul_nx (-214378927/5000000000) (214378927/5000000000) pt152.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-81594059/100000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1865897759/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3332415553/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-289896791/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-16073847/100000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-275560401/2000000000) := imul_px (-16073847/100000000) (-275560401/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1312956811/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1070316897/10000000000) := imul_px (-1312956811/10000000000) (-1070316897/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (16074301/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (736743/4000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (152823689/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (960056961/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3014521/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (1953881955395401297/64000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1414697/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11171/2048) (15191/262144) (by norm_num) hx9
  have hc9r : (6320691957/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3593095041/5000000000) := cos_encl2 _ (11171/2048) (isub (6320691957/10000000000) (3593095041/5000000000) (imul_nn (3373883291/5000000000) (6759115457/10000000000) pt153.1 hd9.1 (by norm_num)) (imul_nx (-3416597/80000000) (3416597/80000000) pt153.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1940377997/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6965768841/10000000000) := sin_encl2 _ (11171/2048) (iadd (-1940377997/2500000000) (-6965768841/10000000000) (imul_py (-7369827559/10000000000) (-735745327/1000000000) pt153.2 hd9.1 (by norm_num)) (imul_px (-391684429/10000000000) (391684429/10000000000) pt153.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6320691957/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3593095041/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1940377997/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6965768841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (8482661/80000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (645605353/5000000000) := imul_nn (8482661/80000000) (645605353/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-174323029/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1168548003/10000000000) := imul_px (-174323029/1250000000) (-1168548003/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (276363729/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1566534103/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1241760543/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (751565919/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2776325/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (819029517577649227/25600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (366455/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1307/2048) (31863/524288) (by norm_num) hx10
  have hc10r : (3827453327/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (524615279/625000000) := cos_encl2 _ (1307/2048) (isub (3827453327/5000000000) (524615279/625000000) (imul_nn (8016959281/10000000000) (8031791837/10000000000) pt154.1 hd10.1 (by norm_num)) (imul_px (-362052627/10000000000) (362052627/10000000000) pt154.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5458250677/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3222749081/5000000000) := sin_encl2 _ (1307/2048) (iadd (5458250677/10000000000) (3222749081/5000000000) (imul_nn (2973186793/5000000000) (5957375253/10000000000) pt154.2 hd10.1 (by norm_num)) (imul_px (-488122909/10000000000) (488122909/10000000000) pt154.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3827453327/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (524615279/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5458250677/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3222749081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (589399007/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (17362863/125000000) := imul_nn (589399007/5000000000) (17362863/125000000) hp10 hc10 (by norm_num)
  have hi10 : (33621181/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (53330653/500000000) := imul_nn (33621181/400000000) (53330653/500000000) hp10 hs10 (by norm_num)
  have hS10 : (2560616659/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2261048623/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-200615509/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1818178979/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1288553/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (4264656742670236369/128000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1993893/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (503/256) (66395/1048576) (by norm_num) hx11
  have hc11r : (-4423953829/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-649385097/2000000000) := cos_encl2 _ (503/256) (isub (-4423953829/10000000000) (-649385097/2000000000) (imul_py (-3839287893/10000000000) (-3831591421/10000000000) pt155.1 hd11.1 (by norm_num)) (imul_px (-36541621/625000000) (36541621/625000000) pt155.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4486008047/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9476727711/10000000000) := sin_encl2 _ (503/256) (iadd (4486008047/5000000000) (9476727711/10000000000) (imul_nn (2303779189/2500000000) (9233627049/10000000000) pt155.2 hd11.1 (by norm_num)) (imul_nx (-121550331/5000000000) (121550331/5000000000) pt155.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4423953829/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-649385097/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4486008047/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9476727711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-339776217/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-115685883/2500000000) := imul_px (-339776217/5000000000) (-115685883/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (39958401/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (90981021/625000000) := imul_nn (39958401/312500000) (90981021/625000000) hp11 hs11 (by norm_num)
  have hS11 : (75242569/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2029676857/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (438718907/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (654775063/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2227843/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1203871/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (8838812953292583091/256000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3261787/1048576) (3399333/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6505/2048) (68773/1048576) (by norm_num) hx12
  have hc12r : (-2504181789/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9949753819/10000000000) := cos_encl2 _ (6505/2048) (isub (-2504181789/2500000000) (-9949753819/10000000000) (imul_py (-4996994087/5000000000) (-9972492801/10000000000) pt156.1 hd12.1 (by norm_num)) (imul_nx (-11369491/5000000000) (11369491/5000000000) pt156.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-15658991/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309522549/10000000000) := sin_encl2 _ (6505/2048) (iadd (-15658991/156250000) (309522549/10000000000) (imul_py (-86674821/2500000000) (-345953591/10000000000) pt156.2 hd12.1 (by norm_num)) (imul_nx (-32773807/500000000) (32773807/500000000) pt156.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2504181789/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9949753819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-15658991/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (309522549/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-44922707/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-660612863/5000000000) := imul_px (-44922707/312500000) (-660612863/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-17978101/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (11105097/2500000000) := imul_px (-17978101/1250000000) (11105097/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (443537601/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (684531997/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (366806503/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3318295703/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2087567/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2261789/16777216) := rpow_mid 13 (by norm_num) rp158 rp159 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (9123524864487350643/256000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4569921/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8787/2048) (70977/1048576) (by norm_num) hx13
  have hc13r : (-4712141199/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-866917553/2500000000) := cos_encl2 _ (8787/2048) (isub (-4712141199/10000000000) (-866917553/2500000000) (imul_py (-2047297927/5000000000) (-4085215557/10000000000) pt157.1 hd13.1 (by norm_num)) (imul_nx (-123509069/2000000000) (123509069/2000000000) pt157.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-940044143/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8825223209/10000000000) := sin_encl2 _ (8787/2048) (iadd (-940044143/1000000000) (-8825223209/10000000000) (imul_py (-1140410321/1250000000) (-9102382071/10000000000) pt157.2 hd13.1 (by norm_num)) (imul_nx (-138579431/5000000000) (138579431/5000000000) pt157.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4712141199/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-866917553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-940044143/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8825223209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-79407313/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-21573883/500000000) := imul_px (-79407313/1250000000) (-21573883/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-316825733/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-549055479/5000000000) := imul_px (-316825733/2500000000) (-549055479/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-191720903/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (288331291/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-266844963/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (444036949/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (982789/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1067279/8388608) := rpow_mid 14 (by norm_num) rp161 rp162 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (117339086517976703/3200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5507681/1048576) (5653919/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2725/512) (73119/1048576) (by norm_num) hx14
  have hc14r : (514213419/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6299267349/10000000000) := cos_encl2 _ (2725/512) (isub (514213419/1000000000) (6299267349/10000000000) (imul_nn (5713738061/10000000000) (2863831739/5000000000) pt160.1 hd14.1 (by norm_num)) (imul_nx (-571603871/10000000000) (571603871/10000000000) pt160.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4298293281/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7595564/9765625) := sin_encl2 _ (2725/512) (iadd (-4298293281/5000000000) (-7595564/9765625) (imul_py (-8197186779/10000000000) (-8177257319/10000000000) pt160.2 hd14.1 (by norm_num)) (imul_px (-399399783/10000000000) (399399783/10000000000) pt160.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (514213419/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6299267349/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4298293281/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7595564/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (602439989/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (160290617/2000000000) := imul_nn (602439989/10000000000) (160290617/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-136717503/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-455617477/5000000000) := imul_px (-136717503/1250000000) (-455617477/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (205359543/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3108103413/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-32548599/200000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1308949791/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (929213/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2022549/16777216) := rpow_mid 15 (by norm_num) rp164 rp165 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (9632534565317220947/256000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6512871/1048576) (6662937/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12867/2048) (75033/1048576) (by norm_num) hx15
  have hc15r : (311689381/312500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250041943/1250000000) := cos_encl2 _ (12867/2048) (isub (311689381/312500000) (1250041943/1250000000) (imul_nn (4987198421/5000000000) (4999999447/5000000000) pt163.1 hd15.1 (by norm_num)) (imul_nx (-6733/200000000) (6733/200000000) pt163.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-360137503/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (355438891/5000000000) := sin_encl2 _ (12867/2048) (iadd (-360137503/5000000000) (355438891/5000000000) (imul_py (-940927/2000000000) (-4692589/10000000000) pt163.2 hd15.1 (by norm_num)) (imul_px (-715570371/10000000000) (715570371/10000000000) pt163.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (311689381/312500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1250041943/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-360137503/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (355438891/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1104834841/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (602786799/5000000000) := imul_nn (1104834841/10000000000) (602786799/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-4341577/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (85698673/10000000000) := imul_px (-4341577/500000000) (85698673/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1515553927/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (4313677011/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-171426149/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (87165529/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-943616847/10000000000) (-284166361/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-373582193/156250000) (19451532581/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (3314504523/2000000000) (1808360397/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-1035044323/1250000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (3725097019/1000000000) := iadd (-1035044323/1250000000) (3725097019/1000000000) (iadd (-24852877199/10000000000) (958368311/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (21057911399/10000000000) (60163999093/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-38134919/1250000000) (374994701/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-13024731/100000000) (257096019/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (19397436603/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (12354310309/2000000000) := isub (19397436603/10000000000) (12354310309/2000000000) (isub (10341458349/5000000000) (12093815689/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (25/32) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (9/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-10548769/400000000) (-51789133/2500000000) hM hr15 (by norm_num)
  have u2 := imul_px (-605531277/5000000000) (1195262157/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-1474781779/10000000000) (1580969/16000000) u1 u2 (by norm_num)
  have v1 := imul_nn (959447639/625000000) (8407227601/5000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (-3749317/2000000000) (23743/12500000) hM hi15 (by norm_num)
  have hYI := isub (958260489/625000000) (16833201787/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-91/512) (-75/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-973519763947/5000000000) (-966022415161/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (78156738281/10000000000) (87170410157/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-23472994491/1000000000) (-213459044291/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-47307131/625000000) (5836241/78125000) hwi hi15 (by norm_num)
  have hZ := iadd (-117743429503/5000000000) (-212712005443/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (8635028751/10000000000) (5254517251/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (-8342935191/5000000000) (3381288813/2000000000) hw hi15 (by norm_num)
  have hZI := isub (-4135707657/5000000000) (6798726221/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-403306709/400000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (36806627717/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10934883401/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (27128275219/5000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_zero
  have hdI : (10934883401/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (25/32) (13/16) (7141/512) (2022549/16777216) (0) (10934883401/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (2474882008185959487/256000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1784041/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3475/1024) (4841/524288) (by norm_num) hx2
  have hc2r : (-2426817723/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-77286553/80000000) := cos_encl2 _ (3475/1024) (isub (-2426817723/2500000000) (-77286553/80000000) (imul_py (-4842125711/5000000000) (-1936767719/2000000000) pt166.1 hd2.1 (by norm_num)) (imul_nx (-2301947/1000000000) (2301947/1000000000) pt166.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-5164929/20000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201759821/5000000000) := sin_encl2 _ (3475/1024) (iadd (-5164929/20000000) (-1201759821/5000000000) (imul_py (-2493045209/10000000000) (-2492938933/10000000000) pt166.2 hd2.1 (by norm_num)) (imul_nx (-89419291/10000000000) (89419291/10000000000) pt166.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2426817723/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-77286553/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-5164929/20000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1201759821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2885989679/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2810633077/5000000000) := imul_px (-2885989679/5000000000) (-2810633077/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-95971437/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-349629349/2500000000) := imul_px (-95971437/625000000) (-349629349/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (2114010321/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2189366923/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-95971437/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-349629349/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (3922595176686159049/256000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2889643/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2837/1024) (15445/1048576) (by norm_num) hx3
  have hc3r : (-937275811/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9264920971/10000000000) := cos_encl2 _ (2837/1024) (isub (-937275811/1000000000) (-9264920971/10000000000) (imul_py (-4659672509/5000000000) (-9318334063/10000000000) pt167.1 hd3.1 (by norm_num)) (imul_px (-13353273/2500000000) (13353273/2500000000) pt167.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488603793/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3763535751/10000000000) := sin_encl2 _ (2837/1024) (iadd (3488603793/10000000000) (3763535751/10000000000) (imul_nn (906468271/2500000000) (181313323/500000000) pt167.2 hd3.1 (by norm_num)) (imul_nx (-137269291/10000000000) (137269291/10000000000) pt167.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-937275811/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9264920971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488603793/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3763535751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-822349857/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-981817161/2500000000) := imul_px (-822349857/2000000000) (-981817161/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1478769687/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1651031133/10000000000) := imul_nn (1478769687/10000000000) (1651031133/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (116271357/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (225732601/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-11354661/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (252513737/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (4949764016375239539/256000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (547729/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (129/256) (19345/1048576) (by norm_num) hx4
  have hc4r : (4333230361/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4423055657/5000000000) := cos_encl2 _ (129/256) (isub (4333230361/5000000000) (4423055657/5000000000) (imul_nn (8755540883/10000000000) (8757031153/10000000000) pt168.1 hd4.1 (by norm_num)) (imul_px (-89080161/10000000000) (89080161/10000000000) pt168.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4666120601/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4990056267/10000000000) := sin_encl2 _ (129/256) (iadd (4666120601/10000000000) (4990056267/10000000000) (imul_nn (4827677577/10000000000) (4828499291/10000000000) pt168.2 hd4.1 (by norm_num)) (imul_px (-10097311/625000000) (10097311/625000000) pt168.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4333230361/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4423055657/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4666120601/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4990056267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (733537339/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1563786957/5000000000) := imul_nn (733537339/2500000000) (1563786957/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1579779243/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (882126013/5000000000) := imul_nn (1579779243/10000000000) (882126013/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3050420713/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (894759779/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (761502969/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2016765763/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (11492996132685245547/512000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3817427/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1853/512) (22483/1048576) (by norm_num) hx5
  have hc5r : (-897979107/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34299447/39062500) := cos_encl2 _ (1853/512) (isub (-897979107/1000000000) (-34299447/39062500) (imul_py (-8881245509/10000000000) (-8879203993/10000000000) pt169.1 hd5.1 (by norm_num)) (imul_nx (-98545561/10000000000) (98545561/10000000000) pt169.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-957291079/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404545177/10000000000) := sin_encl2 _ (1853/512) (iadd (-957291079/2000000000) (-4404545177/10000000000) (imul_py (-4596028527/10000000000) (-918994409/2000000000) pt169.2 hd5.1 (by norm_num)) (imul_nx (-47606717/2500000000) (47606717/2500000000) pt169.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-897979107/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-34299447/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-957291079/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404545177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2685585051/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1248609307/5000000000) := imul_px (-2685585051/10000000000) (-1248609307/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-178935581/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-50106093/400000000) := imul_px (-178935581/1250000000) (-50106093/400000000) hp5 hs5 (by norm_num)
  have hS5 : (182417831/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (540910251/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9152129/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (382056719/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (12794954369750871061/512000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3219279/524288) (3244209/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (789/128) (12465/524288) (by norm_num) hx6
  have hc6r : (9898071763/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (124467341/125000000) := cos_encl2 _ (789/128) (isub (9898071763/10000000000) (124467341/125000000) (imul_nn (9926326397/10000000000) (4964566323/5000000000) pt170.1 hd6.1 (by norm_num)) (imul_nx (-14127317/5000000000) (14127317/5000000000) pt170.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1424478897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-952010759/10000000000) := sin_encl2 _ (789/128) (iadd (-1424478897/10000000000) (-952010759/10000000000) (imul_py (-37137899/312500000) (-148509611/1250000000) pt170.2 hd6.1 (by norm_num)) (imul_px (-236066129/10000000000) (236066129/10000000000) pt170.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9898071763/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (124467341/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1424478897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-952010759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2441291951/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2597360261/10000000000) := imul_nn (2441291951/10000000000) (2597360261/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-371571857/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-117403483/5000000000) := imul_px (-371571857/10000000000) (-117403483/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2806127613/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3679180763/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-280050567/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (66163309/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (13895744374397320439/512000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (526223/262144) (539761/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1041/512) (6769/262144) (by norm_num) hx7
  have hc7r : (-938426731/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4228447859/10000000000) := cos_encl2 _ (1041/512) (isub (-938426731/2000000000) (-4228447859/10000000000) (imul_py (-4461034367/10000000000) (-4459547147/10000000000) pt171.1 hd7.1 (by norm_num)) (imul_px (-28887411/1250000000) (28887411/1250000000) pt171.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4415819491/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4532502763/5000000000) := sin_encl2 _ (1041/512) (iadd (4415819491/5000000000) (4532502763/5000000000) (imul_nn (894683041/1000000000) (4474907049/5000000000) pt171.2 hd7.1 (by norm_num)) (imul_nx (-28797857/2500000000) (28797857/2500000000) pt171.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-938426731/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4228447859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4415819491/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4532502763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1090302797/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-924587103/10000000000) := imul_px (-1090302797/10000000000) (-924587103/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (965557549/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2106419297/10000000000) := imul_nn (965557549/5000000000) (2106419297/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (107239051/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (137729683/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1651064531/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2635725769/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (14849292049129032041/512000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057285/1048576) (4115259/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7981/2048) (28987/1048576) (by norm_num) hx8
  have hc8r : (-186740739/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771952573/2500000000) := cos_encl2 _ (7981/2048) (isub (-186740739/250000000) (-1771952573/2500000000) (imul_py (-7280110791/10000000000) (-7277329061/10000000000) pt172.1 hd8.1 (by norm_num)) (imul_nx (-189518769/10000000000) (189518769/10000000000) pt172.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1764226543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6651781569/10000000000) := sin_encl2 _ (7981/2048) (iadd (-1764226543/2500000000) (-6651781569/10000000000) (imul_py (-6855653643/10000000000) (-3426517049/5000000000) pt172.2 hd8.1 (by norm_num)) (imul_nx (-201252529/10000000000) (201252529/10000000000) pt172.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-186740739/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771952573/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1764226543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6651781569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-392574357/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-27925613/200000000) := imul_px (-392574357/2500000000) (-27925613/200000000) hp8 hc8 (by norm_num)
  have hi8 : (-296706591/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-655192049/5000000000) := imul_px (-296706591/2000000000) (-655192049/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (36381847/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (135831301/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (20941447/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1325341671/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp117 rp118 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (3922595176687815761/128000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5841069/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11349/2048) (30381/1048576) (by norm_num) hx9
  have hc9r : (3587259003/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7569062493/10000000000) := cos_encl2 _ (11349/2048) (isub (3587259003/5000000000) (7569062493/10000000000) (imul_nn (1842560707/2500000000) (7373337671/10000000000) pt173.1 hd9.1 (by norm_num)) (imul_nx (-97862411/5000000000) (97862411/5000000000) pt173.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3484459091/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3269409393/5000000000) := sin_encl2 _ (11349/2048) (iadd (-3484459091/5000000000) (-3269409393/5000000000) (imul_py (-6755286197/10000000000) (-6752450771/10000000000) pt173.2 hd9.1 (by norm_num)) (imul_px (-42726397/2000000000) (42726397/2000000000) pt173.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3587259003/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7569062493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3484459091/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3269409393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (257822267/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1456667783/10000000000) := imul_nn (257822267/2000000000) (1456667783/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-10729359/80000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-293722359/2500000000) := imul_px (-10729359/80000000) (-293722359/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1434638723/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2814980793/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1173638299/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30090447/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp120 rp121 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (1644276014906379851/51200000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (732377/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1493/2048) (32039/1048576) (by norm_num) hx10
  have hc10r : (290054713/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (957739571/1250000000) := cos_encl2 _ (1493/2048) (isub (290054713/400000000) (957739571/1250000000) (imul_nn (372745071/500000000) (7458382973/10000000000) pt174.1 hd10.1 (by norm_num)) (imul_px (-40706719/2000000000) (40706719/2000000000) pt174.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3215135879/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1377831919/2000000000) := sin_encl2 _ (1493/2048) (iadd (3215135879/5000000000) (1377831919/2000000000) (imul_nn (1331632189/2000000000) (832658801/1250000000) pt174.2 hd10.1 (by norm_num)) (imul_px (-227889187/10000000000) (227889187/10000000000) pt174.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (290054713/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (957739571/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3215135879/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1377831919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1199967713/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1362503863/10000000000) := imul_nn (1199967713/10000000000) (1362503863/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1064091449/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1225085979/10000000000) := imul_nn (1064091449/10000000000) (1225085979/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (658651609/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (261092791/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-2190937/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (687769107/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (8561685071523238097/256000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (531563/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (2109/1024) (8341/262144) (by norm_num) hx11
  have hc11r : (-497636531/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412133477/10000000000) := cos_encl2 _ (2109/1024) (isub (-497636531/1000000000) (-4412133477/10000000000) (imul_py (-4695437821/10000000000) (-2346530483/5000000000) pt175.1 hd11.1 (by norm_num)) (imul_px (-280927489/10000000000) (280927489/10000000000) pt175.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8675221291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8978493167/10000000000) := sin_encl2 _ (2109/1024) (iadd (8675221291/10000000000) (8978493167/10000000000) (imul_nn (8824622563/10000000000) (1765818379/2000000000) pt175.2 hd11.1 (by norm_num)) (imul_nx (-18675159/1250000000) (18675159/1250000000) pt175.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-497636531/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4412133477/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8675221291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8978493167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-411943983/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-677735423/10000000000) := imul_px (-411943983/5000000000) (-677735423/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (666288181/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (743240499/5000000000) := imul_nn (666288181/5000000000) (743240499/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (181071847/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3499749233/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (152878689/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (715504803/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2407737/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1301081/8388608) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (17744718386129416883/512000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399037/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3353/1024) (34435/1048576) (by norm_num) hx12
  have hc12r : (-2488853021/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616442943/625000000) := cos_encl2 _ (3353/1024) (isub (-2488853021/2500000000) (-616442943/625000000) (imul_py (-9911921967/10000000000) (-1981315441/2000000000) pt176.1 hd12.1 (by norm_num)) (imul_nx (-43490117/10000000000) (43490117/10000000000) pt176.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-329963507/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998092853/10000000000) := sin_encl2 _ (3353/1024) (iadd (-329963507/2000000000) (-998092853/10000000000) (imul_py (-662156123/5000000000) (-661799071/5000000000) pt176.2 hd12.1 (by norm_num)) (imul_nx (-325505289/10000000000) (325505289/10000000000) pt176.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2488853021/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-616442943/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-329963507/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-998092853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1544093789/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1415474397/10000000000) := imul_px (-1544093789/10000000000) (-1415474397/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-127944127/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-143238609/10000000000) := imul_px (-127944127/5000000000) (-143238609/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (266624681/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (521068709/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (483570629/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2718780603/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282723/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1225273/8388608) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (18316303361626137459/512000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4641081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8995/2048) (35641/1048576) (by norm_num) hx13
  have hc13r : (-433889651/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2824073989/10000000000) := cos_encl2 _ (8995/2048) (isub (-433889651/1250000000) (-2824073989/10000000000) (imul_py (-3148504977/10000000000) (-157334311/500000000) pt177.1 hd13.1 (by norm_num)) (imul_nx (-322612231/10000000000) (322612231/10000000000) pt177.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9598430163/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4689456301/5000000000) := sin_encl2 _ (8995/2048) (iadd (-9598430163/10000000000) (-4689456301/5000000000) (imul_py (-9491412773/10000000000) (-1185741249/1250000000) pt177.2 hd13.1 (by norm_num)) (imul_nx (-10701739/1000000000) (10701739/1000000000) pt177.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433889651/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2824073989/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9598430163/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4689456301/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-101401/2000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-380721411/10000000000) := imul_px (-101401/2000000) (-380721411/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1401984373/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1264397767/10000000000) := imul_px (-1401984373/10000000000) (-1264397767/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-240380319/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (68142137/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-86968623/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (363595709/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2134553/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1159029/8388608) := rpow_mid 14 (by norm_num) rp144 rp145 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (235568854884698239/6400000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653125/1048576) (5726587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11113/2048) (36731/1048576) (by norm_num) hx14
  have hc14r : (784867289/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6812478819/10000000000) := cos_encl2 _ (11113/2048) (isub (784867289/1250000000) (6812478819/10000000000) (imul_nn (1308739991/2000000000) (818464647/1250000000) pt178.1 hd14.1 (by norm_num)) (imul_nx (-264761643/10000000000) (264761643/10000000000) pt178.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3893814831/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-183106677/250000000) := sin_encl2 _ (11113/2048) (iadd (-3893814831/5000000000) (-183106677/250000000) (imul_py (-7558266983/10000000000) (-7553629759/10000000000) pt178.2 hd14.1 (by norm_num)) (imul_px (-229362679/10000000000) (229362679/10000000000) pt178.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (784867289/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6812478819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3893814831/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-183106677/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (399432379/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (941259923/10000000000) := imul_nn (399432379/5000000000) (941259923/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-268998403/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-465930589/5000000000) := imul_px (-268998403/2500000000) (-465930589/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (558484439/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (661203337/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1510836727/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (261260829/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (126409/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1100581/8388608) := rpow_mid 15 (by norm_num) rp180 rp181 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (19338186486064176211/512000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74129/1048576) (149103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (109/1024) (37487/1048576) (by norm_num) hx15
  have hc15r : (618691461/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9981383241/10000000000) := cos_encl2 _ (109/1024) (isub (618691461/625000000) (9981383241/10000000000) (imul_nn (9937046167/10000000000) (198868009/200000000) pt179.1 hd15.1 (by norm_num)) (imul_px (-37982791/10000000000) (37982791/10000000000) pt179.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (706284727/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (28358491/200000000) := sin_encl2 _ (109/1024) (iadd (706284727/10000000000) (28358491/200000000) (imul_nn (1061765163/10000000000) (531222057/5000000000) pt179.2 hd15.1 (by norm_num)) (imul_px (-88870109/2500000000) (88870109/2500000000) pt179.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (618691461/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9981383241/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (706284727/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (28358491/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (37292561/312500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (654776141/5000000000) := imul_nn (37292561/312500000) (654776141/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (42572377/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (186030963/10000000000) := imul_nn (42572377/5000000000) (186030963/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1751846391/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (395436563/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1425691973/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (708552621/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-61786963/625000000) (-191608199/5000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-3984419227/2000000000) (1980210831/2000000000) hT hI15 (by norm_num)
  have e3 := icmul (111877683/62500000) (1964328423/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-3010258263/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (29161121987/10000000000) := iadd (-3010258263/10000000000) (29161121987/10000000000) (iadd (-20910687543/10000000000) (9517837757/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (24433466949/10000000000) (1381421333/250000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-44284539/2500000000) (178211497/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (127717131/1000000000) (558092889/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (2128657951/1000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (27078410083/5000000000) := isub (2128657951/1000000000) (27078410083/5000000000) (isub (4815408791/2000000000) (13858497869/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-327388071/10000000000) (-261047927/10000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (2375073/20000000) (2599528369/10000000000) hT hi15 (by norm_num)
  have hY := iadd (860148429/10000000000) (1169240221/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (16644136131/10000000000) (9149601369/5000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-46507741/10000000000) (-9312707/5000000000) hM hi15 (by norm_num)
  have hYI := isub (3332552309/2000000000) (18345710479/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-977288632393/5000000000) (-1946902809143/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7141/1024) (78601684571/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-51192422349/2000000000) (-232335973667/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (2375073/40000000) (365558677/2500000000) hwi hi15 (by norm_num)
  have hZ := iadd (-51073668699/2000000000) (-230873738959/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1664413613/2000000000) (514665077/500000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-36361189083/10000000000) (-8288428037/5000000000) hw hi15 (by norm_num)
  have hZI := isub (24898924139/10000000000) (46654490623/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-349888219/625000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (2744841589/1000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6126025813/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (46084631009/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_zero
  have hdI : (6126025813/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (3/4) (25/32) (14309/1024) (1100581/8388608) (0) (6126025813/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (4959121503309465663/512000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783819/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6987/2048) (4853/524288) (by norm_num) hx2
  have hc2r : (-2415581317/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505611/2000000000) := cos_encl2 _ (6987/2048) (isub (-2415581317/2500000000) (-1922505611/2000000000) (imul_py (-9637633101/10000000000) (-4818610111/5000000000) pt182.1 hd2.1 (by norm_num)) (imul_nx (-24692167/10000000000) (24692167/10000000000) pt182.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1378398947/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2578264753/10000000000) := sin_encl2 _ (6987/2048) (iadd (-1378398947/5000000000) (-2578264753/10000000000) (imul_py (-166724279/625000000) (-2667474183/10000000000) pt182.2 hd2.1 (by norm_num)) (imul_nx (-8920943/1000000000) (8920943/1000000000) pt182.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2415581317/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505611/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1378398947/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2578264753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5745254523/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2796583701/5000000000) := imul_px (-5745254523/10000000000) (-2796583701/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-409800569/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1500194983/10000000000) := imul_px (-409800569/2500000000) (-1500194983/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4254745477/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2203416299/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-409800569/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1500194983/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (7860021619269325001/512000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (184443/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (2867/1024) (955/65536) (by norm_num) hx3
  have hc3r : (-378816429/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371726859/10000000000) := cos_encl2 _ (2867/1024) (isub (-378816429/400000000) (-9371726859/10000000000) (imul_py (-4710784477/5000000000) (-942056863/1000000000) pt183.1 hd3.1 (by norm_num)) (imul_px (-48841771/10000000000) (48841771/10000000000) pt183.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1607036697/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (872253543/2500000000) := sin_encl2 _ (2867/1024) (iadd (1607036697/5000000000) (872253543/2500000000) (imul_nn (67027317/200000000) (837930429/2500000000) pt183.2 hd3.1 (by norm_num)) (imul_nx (-17161557/1250000000) (17161557/1250000000) pt183.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-378816429/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371726859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1607036697/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (872253543/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4154588657/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-794508429/2000000000) := imul_px (-4154588657/10000000000) (-794508429/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1362400143/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (30612017/200000000) := imul_nn (1362400143/10000000000) (30612017/200000000) hp3 hs3 (by norm_num)
  have hS3 : (5007841/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (434290453/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-276802133/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (30405867/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (9918243006625585011/512000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (586201/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1107/2048) (19417/1048576) (by norm_num) hx4
  have hc4r : (2119403861/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167415801/2500000000) := cos_encl2 _ (1107/2048) (isub (2119403861/2500000000) (2167415801/2500000000) (imul_nn (857290429/1000000000) (4287187179/5000000000) pt184.1 hd4.1 (by norm_num)) (imul_px (-47644423/5000000000) (47644423/5000000000) pt184.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (498622409/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5304658203/10000000000) := sin_encl2 _ (1107/2048) (iadd (498622409/1000000000) (5304658203/10000000000) (imul_nn (2572500009/5000000000) (205835291/400000000) pt184.2 hd4.1 (by norm_num)) (imul_px (-19846991/1250000000) (19846991/1250000000) pt184.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2119403861/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167415801/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (498622409/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5304658203/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2870213193/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3065190061/10000000000) := imul_nn (2870213193/10000000000) (3065190061/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1688154677/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (468870163/2500000000) := imul_nn (1688154677/10000000000) (468870163/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2970370013/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1749740257/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (44104767/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1905886519/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (23029447089006186603/1024000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (477061/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (3749/1024) (2811/131072) (by norm_num) hx5
  have hc5r : (-8786952193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572003031/10000000000) := cos_encl2 _ (3749/1024) (isub (-8786952193/10000000000) (-8572003031/10000000000) (imul_py (-8680475739/10000000000) (-1735695897/2000000000) pt185.1 hd5.1 (by norm_num)) (imul_nx (-53238227/5000000000) (53238227/5000000000) pt185.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-160967929/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4777505041/10000000000) := sin_encl2 _ (3749/1024) (iadd (-160967929/312500000) (-4777505041/10000000000) (imul_py (-992962053/2000000000) (-620458563/1250000000) pt185.2 hd5.1 (by norm_num)) (imul_nx (-186163463/10000000000) (186163463/10000000000) pt185.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8786952193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572003031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-160967929/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4777505041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2627912751/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2437877033/10000000000) := imul_px (-2627912751/10000000000) (-2437877033/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1540501103/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1358722083/10000000000) := imul_px (-1540501103/10000000000) (-1358722083/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (171228631/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1061603481/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-129148559/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (136791109/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (25638286245170874389/1024000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1622087/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12721/2048) (6201/262144) (by norm_num) hx6
  have hc6r : (995451321/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995612003/5000000000) := cos_encl2 _ (12721/2048) (isub (995451321/1000000000) (4995612003/5000000000) (imul_nn (9971473317/10000000000) (9974263899/10000000000) pt186.1 hd6.1 (by norm_num)) (imul_nx (-16960107/10000000000) (16960107/10000000000) pt186.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952920143/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240419181/5000000000) := sin_encl2 _ (12721/2048) (iadd (-952920143/10000000000) (-240419181/5000000000) (imul_py (-716979551/10000000000) (-358389477/5000000000) pt186.2 hd6.1 (by norm_num)) (imul_px (-14746287/625000000) (14746287/625000000) pt186.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (995451321/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4995612003/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952920143/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-240419181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2455212849/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2606186489/10000000000) := imul_nn (2455212849/10000000000) (2606186489/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-248566903/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-23719101/2000000000) := imul_px (-248566903/10000000000) (-23719101/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2797670111/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (366778997/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-188857731/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (428568931/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (27844028322819109111/1024000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (553191/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4269/2048) (6759/262144) (by norm_num) hx7
  have hc7r : (-2569192267/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2343815437/5000000000) := cos_encl2 _ (4269/2048) (isub (-2569192267/5000000000) (-2343815437/5000000000) (imul_py (-4913824371/10000000000) (-4912191037/10000000000) pt187.1 hd7.1 (by norm_num)) (imul_px (-224560163/10000000000) (224560163/10000000000) pt187.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (68638787/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4418067459/5000000000) := sin_encl2 _ (4269/2048) (iadd (68638787/80000000) (4418067459/5000000000) (imul_nn (8706544157/10000000000) (272169973/312500000) pt187.2 hd7.1 (by norm_num)) (imul_nx (-63347891/5000000000) (63347891/5000000000) pt187.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2569192267/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2343815437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (68638787/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4418067459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-298499331/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-204998297/2000000000) := imul_px (-298499331/2500000000) (-204998297/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1465671/7812500) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2053237039/10000000000) := imul_nn (1465671/7812500) (2053237039/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1603672787/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (528559697/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (749171709/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (248180597/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (29754729019883394409/1024000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2086503/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4047/1024) (14439/524288) (by norm_num) hx8
  have hc8r : (-443158343/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-668876883/1000000000) := cos_encl2 _ (4047/1024) (isub (-443158343/625000000) (-668876883/1000000000) (imul_py (-3445478897/5000000000) (-1722086131/2500000000) pt188.1 hd8.1 (by norm_num)) (imul_nx (-99787847/5000000000) (99787847/5000000000) pt188.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7436481151/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1763544041/2500000000) := sin_encl2 _ (4047/1024) (iadd (-7436481151/10000000000) (-1763544041/2500000000) (imul_py (-7246702747/10000000000) (-905494321/1250000000) pt188.2 hd8.1 (by norm_num)) (imul_nx (-47444601/2500000000) (47444601/2500000000) pt188.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-443158343/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-668876883/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7436481151/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1763544041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1490602233/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-658835247/5000000000) := imul_px (-1490602233/10000000000) (-658835247/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-390832207/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-347413703/2500000000) := imul_px (-390832207/2500000000) (-347413703/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (56535277/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1325127991/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-6498541/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (546075579/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp117 rp118 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (7860021619272644689/256000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (184443/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (2867/512) (955/32768) (by norm_num) hx9
  have hc9r : (3782916563/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7937258751/10000000000) := cos_encl2 _ (2867/512) (isub (3782916563/5000000000) (7937258751/10000000000) (imul_nn (484368723/625000000) (7753192309/10000000000) pt189.1 hd9.1 (by norm_num)) (imul_nx (-92033221/5000000000) (92033221/5000000000) pt189.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1308331343/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1217410389/2000000000) := sin_encl2 _ (2867/512) (iadd (-1308331343/2000000000) (-1217410389/2000000000) (imul_py (-1578923863/2500000000) (-789126651/1250000000) pt189.2 hd9.1 (by norm_num)) (imul_px (-225961263/10000000000) (225961263/10000000000) pt189.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782916563/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7937258751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1308331343/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1217410389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (271884501/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (381881809/2500000000) := imul_nn (271884501/2000000000) (381881809/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1258943309/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-8544659/78125000) := imul_px (-1258943309/10000000000) (-8544659/78125000) hp9 hs9 (by norm_num)
  have hS9 : (1472493059/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2852655227/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1323928719/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-782597/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp120 rp121 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (3294769009563841099/102400000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (199111/262144) (215097/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (809/1024) (7993/262144) (by norm_num) hx10
  have hc10r : (3409151341/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (906847123/1250000000) := cos_encl2 _ (809/1024) (isub (3409151341/5000000000) (906847123/1250000000) (imul_nn (1758725999/2500000000) (703817567/1000000000) pt190.1 hd10.1 (by norm_num)) (imul_px (-108300657/5000000000) (108300657/5000000000) pt190.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6885905339/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1829601949/2500000000) := sin_encl2 _ (809/1024) (iadd (6885905339/10000000000) (1829601949/2500000000) (imul_nn (1775126369/2500000000) (7103807659/10000000000) pt190.2 hd10.1 (by norm_num)) (imul_px (-214600137/10000000000) (214600137/10000000000) pt190.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3409151341/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (906847123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6885905339/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1829601949/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (564151707/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (258020603/2000000000) := imul_nn (564151707/5000000000) (258020603/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (142436301/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (32535459/250000000) := imul_nn (142436301/1250000000) (32535459/250000000) hp10 hs10 (by norm_num)
  have hS10 : (2600796473/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2071379121/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-184438311/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (649926583/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (17155741729229241553/512000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (274121/131072) (282423/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1087/512) (4151/131072) (by norm_num) hx11
  have hc11r : (-5515663537/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2486898343/5000000000) := cos_encl2 _ (1087/512) (isub (-5515663537/10000000000) (-2486898343/5000000000) (imul_py (-655755689/1250000000) (-5243414711/10000000000) pt191.1 hd11.1 (by norm_num)) (imul_px (-10784721/400000000) (10784721/400000000) pt191.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8343050711/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169900141/2500000000) := sin_encl2 _ (1087/512) (iadd (8343050711/10000000000) (2169900141/2500000000) (imul_nn (4254595481/5000000000) (8513460313/10000000000) pt191.2 hd11.1 (by norm_num)) (imul_nx (-166140251/10000000000) (166140251/10000000000) pt191.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5515663537/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2486898343/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8343050711/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2169900141/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-913174281/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-76401093/1000000000) := imul_px (-913174281/10000000000) (-76401093/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (320388143/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1436996283/10000000000) := imul_nn (320388143/2500000000) (1436996283/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (105476387/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (211171707/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1097114261/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2736849449/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2407737/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1301081/8388608) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (35556529251803084467/1024000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467551/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (855/256) (34529/1048576) (by norm_num) hx12
  have hc12r : (-493449073/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9733953651/10000000000) := cos_encl2 _ (855/256) (isub (-493449073/500000000) (-9733953651/10000000000) (imul_py (-2451031331/2500000000) (-9798809787/10000000000) pt192.1 hd12.1 (by norm_num)) (imul_nx (-8107017/1250000000) (8107017/1250000000) pt192.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-91695761/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-822818927/5000000000) := sin_encl2 _ (855/256) (iadd (-91695761/400000000) (-822818927/5000000000) (imul_py (-1969549859/10000000000) (-98424101/500000000) pt192.2 hd12.1 (by norm_num)) (imul_nx (-161422083/5000000000) (161422083/5000000000) pt192.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-493449073/500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9733953651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-91695761/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-822818927/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-765344159/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-17461777/125000000) := imul_px (-765344159/5000000000) (-17461777/125000000) hp12 hc12 (by norm_num)
  have hi12 : (-44444059/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-236169287/10000000000) := imul_px (-44444059/1250000000) (-236169287/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (78466937/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (61931411/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (741561789/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1250340081/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282723/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1225273/8388608) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (36701860355903711091/1024000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640551/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9133/2048) (35545/1048576) (by norm_num) hx13
  have hc13r : (-1415242521/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-543162147/2500000000) := cos_encl2 _ (9133/2048) (isub (-1415242521/5000000000) (-543162147/2500000000) (imul_py (-2502285659/10000000000) (-2500847971/10000000000) pt193.1 hd13.1 (by norm_num)) (imul_nx (-328199383/10000000000) (328199383/10000000000) pt193.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9766691289/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198935231/1250000000) := sin_encl2 _ (9133/2048) (iadd (-9766691289/10000000000) (-1198935231/1250000000) (imul_py (-2420466981/2500000000) (-9676305213/10000000000) pt193.2 hd13.1 (by norm_num)) (imul_nx (-16964673/2000000000) (16964673/2000000000) pt193.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1415242521/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-543162147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9766691289/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1198935231/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-51678969/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-73225227/2500000000) := imul_px (-51678969/1250000000) (-73225227/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1426561253/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1293054829/10000000000) := imul_px (-1426561253/10000000000) (-1293054829/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-128248939/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (422226061/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-85624933/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1207625333/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2134553/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1159029/8388608) := rpow_mid 14 (by norm_num) rp144 rp145 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (472028391618141311/12800000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5799569/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1407/256) (36497/1048576) (by norm_num) hx14
  have hc14r : (6808273837/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7305617363/10000000000) := cos_encl2 _ (1407/256) (isub (6808273837/10000000000) (7305617363/10000000000) (imul_nn (7054807623/10000000000) (7059083577/10000000000) pt194.1 hd14.1 (by norm_num)) (imul_nx (-123266893/5000000000) (123266893/5000000000) pt194.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7328732009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6833041071/10000000000) := sin_encl2 _ (1407/256) (iadd (-7328732009/10000000000) (-6833041071/10000000000) (imul_py (-708303177/1000000000) (-707874131/1000000000) pt194.2 hd14.1 (by norm_num)) (imul_px (-245700239/10000000000) (245700239/10000000000) pt194.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808273837/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7305617363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7328732009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6833041071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (216552933/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (63087213/625000000) := imul_nn (216552933/2500000000) (63087213/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-1012589089/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-17387257/200000000) := imul_px (-1012589089/10000000000) (-17387257/200000000) hp14 hs14 (by norm_num)
  have hS14 : (304856927/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (674574913/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1697588553/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (338262483/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (126409/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1100581/8388608) := rpow_mid 15 (by norm_num) rp180 rp181 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (38749490327558086739/1024000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148761/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (91/512) (37607/1048576) (by norm_num) hx15
  have hc15r : (9772728643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9905876867/10000000000) := cos_encl2 _ (91/512) (isub (9772728643/10000000000) (9905876867/10000000000) (imul_nn (9836137697/10000000000) (9842467813/10000000000) pt195.1 hd15.1 (by norm_num)) (imul_px (-31704527/5000000000) (31704527/5000000000) pt195.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (282773087/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060499693/5000000000) := sin_encl2 _ (91/512) (iadd (282773087/2000000000) (1060499693/5000000000) (imul_nn (1766863871/10000000000) (35360019/200000000) pt195.2 hd15.1 (by norm_num)) (imul_px (-88249609/2500000000) (88249609/2500000000) pt195.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9772728643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9905876867/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (282773087/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1060499693/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (589065959/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (649822943/5000000000) := imul_nn (589065959/5000000000) (649822943/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (170445743/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (55654803/2000000000) := imul_nn (170445743/10000000000) (55654803/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (446961443/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1998972769/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-152714281/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (308268249/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (961547/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1048577/8388608) := rpow_mid 16 (by norm_num) rp197 rp198 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (19836486013257795089/512000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094707/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2213/2048) (38349/1048576) (by norm_num) hx16
  have hc16r : (438248743/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (62886733/125000000) := cos_encl2 _ (2213/2048) (isub (438248743/1000000000) (62886733/125000000) (imul_nn (588142331/1250000000) (2354143711/5000000000) pt196.1 hd16.1 (by norm_num)) (imul_px (-161325609/5000000000) (161325609/5000000000) pt196.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (33766221/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (359777597/400000000) := sin_encl2 _ (2213/2048) (iadd (33766221/39062500) (359777597/400000000) (imul_nn (8816346213/10000000000) (551390393/625000000) pt196.2 hd16.1 (by norm_num)) (imul_px (-172193637/10000000000) (172193637/10000000000) pt196.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438248743/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (62886733/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (33766221/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (359777597/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (62793011/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (62886793/1000000000) := imul_nn (62793011/1250000000) (62886793/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (495419441/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1124306063/10000000000) := imul_nn (495419441/5000000000) (1124306063/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (114509493/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1156703367/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-67037991/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1740842561/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1156703367/10000000000) (-500979031/10000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-469265937/625000000) (12185897927/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (62793011/78125000) (62886793/62500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-627452951/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (33932703703/10000000000) := iadd (-627452951/10000000000) (33932703703/10000000000) (iadd (-8664958359/10000000000) (23870816823/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16001136087/5000000000) (8096923569/1250000000) hT hS16 (by norm_num)
  have f2 := imul_nx (-435210641/10000000000) (67037991/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (495419441/312500000) (1124306063/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (867456199/625000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (49357177081/10000000000) := isub (867456199/625000000) (49357177081/10000000000) (isub (995881131/312500000) (65210599193/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-157216983/10000000000) (-109887769/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (13845618713/10000000000) (7870142441/5000000000) hT hi16 (by norm_num)
  have hY := iadd (1368840173/1000000000) (15630397113/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7019571831/10000000000) (440207551/500000000) hT hr16 (by norm_num)
  have v2 := imul_py (-70269129/2500000000) (-43349201/2000000000) hM hi16 (by norm_num)
  have hYI := isub (1809079459/2500000000) (567826721/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-25113/128) (-390852952957/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (34934082031/5000000000) (63/8) hT h2s (by norm_num)
  have g1 := imul_py (-7711308753/625000000) (-98171335097/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1730702339/2500000000) (8853910247/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-29114532673/2500000000) (-1786348497/200000000) g1 g2 (by norm_num)
  have g3 := imul_nn (701957183/2000000000) (4952334949/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-13786473711/625000000) (-193636151467/10000000000) hw hi16 (by norm_num)
  have hZI := isub (98572968691/5000000000) (9021436573/400000000) g3 g4 (by norm_num)
  have hPR2 : (-9049204273/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (26623307917/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10363487173/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (1466052637/312500000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_zero
  have hdI : (10363487173/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (3/4) (25/32) (14) (1048577/8388608) (0) (10363487173/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (25/32) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-7/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4881017/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (2474882008185959487/256000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1784041/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3475/1024) (4841/524288) (by norm_num) hx2
  have hc2r : (-2426817723/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-77286553/80000000) := cos_encl2 _ (3475/1024) (isub (-2426817723/2500000000) (-77286553/80000000) (imul_py (-4842125711/5000000000) (-1936767719/2000000000) pt166.1 hd2.1 (by norm_num)) (imul_nx (-2301947/1000000000) (2301947/1000000000) pt166.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-5164929/20000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201759821/5000000000) := sin_encl2 _ (3475/1024) (iadd (-5164929/20000000) (-1201759821/5000000000) (imul_py (-2493045209/10000000000) (-2492938933/10000000000) pt166.2 hd2.1 (by norm_num)) (imul_nx (-89419291/10000000000) (89419291/10000000000) pt166.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2426817723/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-77286553/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-5164929/20000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1201759821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2824148789/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5500814099/10000000000) := imul_px (-2824148789/5000000000) (-5500814099/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-375659857/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-684275037/5000000000) := imul_px (-375659857/2500000000) (-684275037/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2175851211/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4499185901/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-375659857/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-684275037/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7111629/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (3922595176686159049/256000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2889643/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2837/1024) (15445/1048576) (by norm_num) hx3
  have hc3r : (-937275811/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9264920971/10000000000) := cos_encl2 _ (2837/1024) (isub (-937275811/1000000000) (-9264920971/10000000000) (imul_py (-4659672509/5000000000) (-9318334063/10000000000) pt167.1 hd3.1 (by norm_num)) (imul_px (-13353273/2500000000) (13353273/2500000000) pt167.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488603793/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3763535751/10000000000) := sin_encl2 _ (2837/1024) (iadd (3488603793/10000000000) (3763535751/10000000000) (imul_nn (906468271/2500000000) (181313323/500000000) pt167.2 hd3.1 (by norm_num)) (imul_nx (-137269291/10000000000) (137269291/10000000000) pt167.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-937275811/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9264920971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488603793/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3763535751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-496622759/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-948681703/2500000000) := imul_px (-496622759/1250000000) (-948681703/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (714431261/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1595310569/10000000000) := imul_nn (714431261/5000000000) (1595310569/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (7574407/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (704459089/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-36888453/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (45352099/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2840081/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (4949764016375239539/256000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (547729/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (129/256) (19345/1048576) (by norm_num) hx4
  have hc4r : (4333230361/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4423055657/5000000000) := cos_encl2 _ (129/256) (isub (4333230361/5000000000) (4423055657/5000000000) (imul_nn (8755540883/10000000000) (8757031153/10000000000) pt168.1 hd4.1 (by norm_num)) (imul_px (-89080161/10000000000) (89080161/10000000000) pt168.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4666120601/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4990056267/10000000000) := sin_encl2 _ (129/256) (iadd (4666120601/10000000000) (4990056267/10000000000) (imul_nn (4827677577/10000000000) (4828499291/10000000000) pt168.2 hd4.1 (by norm_num)) (imul_px (-10097311/625000000) (10097311/625000000) pt168.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4333230361/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4423055657/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4666120601/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4990056267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2809751061/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (299497517/1000000000) := imul_nn (2809751061/10000000000) (299497517/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (2954691/19531250) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1689453601/10000000000) := imul_nn (2954691/19531250) (1689453601/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3188471411/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3699434259/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (719512443/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (119763381/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1192861/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (11492996132685245547/512000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3817427/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1853/512) (22483/1048576) (by norm_num) hx5
  have hc5r : (-897979107/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34299447/39062500) := cos_encl2 _ (1853/512) (isub (-897979107/1000000000) (-34299447/39062500) (imul_py (-8881245509/10000000000) (-8879203993/10000000000) pt169.1 hd5.1 (by norm_num)) (imul_nx (-98545561/10000000000) (98545561/10000000000) pt169.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-957291079/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404545177/10000000000) := sin_encl2 _ (1853/512) (iadd (-957291079/2000000000) (-4404545177/10000000000) (imul_py (-4596028527/10000000000) (-918994409/2000000000) pt169.2 hd5.1 (by norm_num)) (imul_nx (-47606717/2500000000) (47606717/2500000000) pt169.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-897979107/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-34299447/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-957291079/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404545177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1276927299/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-74210217/312500000) := imul_px (-1276927299/5000000000) (-74210217/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-136126899/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-47648327/400000000) := imul_px (-136126899/1000000000) (-47648327/400000000) hp5 hs5 (by norm_num)
  have hS5 : (634616813/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (264941463/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9719487/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (725005921/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4137991/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (12794954369750871061/512000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3219279/524288) (3244209/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (789/128) (12465/524288) (by norm_num) hx6
  have hc6r : (9898071763/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (124467341/125000000) := cos_encl2 _ (789/128) (isub (9898071763/10000000000) (124467341/125000000) (imul_nn (9926326397/10000000000) (4964566323/5000000000) pt170.1 hd6.1 (by norm_num)) (imul_nx (-14127317/5000000000) (14127317/5000000000) pt170.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1424478897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-952010759/10000000000) := sin_encl2 _ (789/128) (iadd (-1424478897/10000000000) (-952010759/10000000000) (imul_py (-37137899/312500000) (-148509611/1250000000) pt170.2 hd6.1 (by norm_num)) (imul_px (-236066129/10000000000) (236066129/10000000000) pt170.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9898071763/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (124467341/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1424478897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-952010759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (577088591/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2455924687/10000000000) := imul_nn (577088591/2500000000) (2455924687/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-175669219/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-111010419/5000000000) := imul_px (-175669219/5000000000) (-111010419/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2942971177/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1890316001/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-136791271/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (502985083/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1834245/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (13895744374397320439/512000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (526223/262144) (539761/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1041/512) (6769/262144) (by norm_num) hx7
  have hc7r : (-938426731/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4228447859/10000000000) := cos_encl2 _ (1041/512) (isub (-938426731/2000000000) (-4228447859/10000000000) (imul_py (-4461034367/10000000000) (-4459547147/10000000000) pt171.1 hd7.1 (by norm_num)) (imul_px (-28887411/1250000000) (28887411/1250000000) pt171.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4415819491/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4532502763/5000000000) := sin_encl2 _ (1041/512) (iadd (4415819491/5000000000) (4532502763/5000000000) (imul_nn (894683041/1000000000) (4474907049/5000000000) pt171.2 hd7.1 (by norm_num)) (imul_nx (-28797857/2500000000) (28797857/2500000000) pt171.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-938426731/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4228447859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4415819491/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4532502763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1025977457/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-174007727/2000000000) := imul_px (-1025977457/10000000000) (-174007727/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (908591921/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (495536359/2500000000) := imul_nn (908591921/5000000000) (495536359/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (47924843/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2910593367/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (15436013/100000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2485130519/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (14849292049129032041/512000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057285/1048576) (4115259/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7981/2048) (28987/1048576) (by norm_num) hx8
  have hc8r : (-186740739/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771952573/2500000000) := cos_encl2 _ (7981/2048) (isub (-186740739/250000000) (-1771952573/2500000000) (imul_py (-7280110791/10000000000) (-7277329061/10000000000) pt172.1 hd8.1 (by norm_num)) (imul_nx (-189518769/10000000000) (189518769/10000000000) pt172.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1764226543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6651781569/10000000000) := sin_encl2 _ (7981/2048) (iadd (-1764226543/2500000000) (-6651781569/10000000000) (imul_py (-6855653643/10000000000) (-3426517049/5000000000) pt172.2 hd8.1 (by norm_num)) (imul_nx (-201252529/10000000000) (201252529/10000000000) pt172.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-186740739/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771952573/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1764226543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6651781569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-294300061/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1308431717/10000000000) := imul_px (-294300061/2000000000) (-1308431717/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1390194721/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-245587893/2000000000) := imul_px (-1390194721/10000000000) (-245587893/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (89098683/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (32043233/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (153406579/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (628595527/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3014521/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (3922595176687815761/128000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5841069/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11349/2048) (30381/1048576) (by norm_num) hx9
  have hc9r : (3587259003/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7569062493/10000000000) := cos_encl2 _ (11349/2048) (isub (3587259003/5000000000) (7569062493/10000000000) (imul_nn (1842560707/2500000000) (7373337671/10000000000) pt173.1 hd9.1 (by norm_num)) (imul_nx (-97862411/5000000000) (97862411/5000000000) pt173.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3484459091/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3269409393/5000000000) := sin_encl2 _ (11349/2048) (iadd (-3484459091/5000000000) (-3269409393/5000000000) (imul_py (-6755286197/10000000000) (-6752450771/10000000000) pt173.2 hd9.1 (by norm_num)) (imul_px (-42726397/2000000000) (42726397/2000000000) pt173.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3587259003/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7569062493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3484459091/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3269409393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (601783441/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (340001253/2500000000) := imul_nn (601783441/5000000000) (340001253/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-125217141/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-548462331/5000000000) := imul_px (-125217141/1000000000) (-548462331/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1649060297/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1481083331/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1098764831/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (20033299/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2776325/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (1644276014906379851/51200000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (732377/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1493/2048) (32039/1048576) (by norm_num) hx10
  have hc10r : (290054713/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (957739571/1250000000) := cos_encl2 _ (1493/2048) (isub (290054713/400000000) (957739571/1250000000) (imul_nn (372745071/500000000) (7458382973/10000000000) pt174.1 hd10.1 (by norm_num)) (imul_px (-40706719/2000000000) (40706719/2000000000) pt174.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3215135879/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1377831919/2000000000) := sin_encl2 _ (1493/2048) (iadd (3215135879/5000000000) (1377831919/2000000000) (imul_nn (1331632189/2000000000) (832658801/1250000000) pt174.2 hd10.1 (by norm_num)) (imul_px (-227889187/10000000000) (227889187/10000000000) pt174.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (290054713/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (957739571/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3215135879/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1377831919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1116656071/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1267908247/10000000000) := imul_nn (1116656071/10000000000) (1267908247/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (990213457/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1140030981/10000000000) := imul_nn (990213457/10000000000) (1140030981/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (172857273/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4230074909/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-54275687/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1300297373/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1288553/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (8561685071523238097/256000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (531563/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (2109/1024) (8341/262144) (by norm_num) hx11
  have hc11r : (-497636531/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412133477/10000000000) := cos_encl2 _ (2109/1024) (isub (-497636531/1000000000) (-4412133477/10000000000) (imul_py (-4695437821/10000000000) (-2346530483/5000000000) pt175.1 hd11.1 (by norm_num)) (imul_px (-280927489/10000000000) (280927489/10000000000) pt175.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8675221291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8978493167/10000000000) := sin_encl2 _ (2109/1024) (iadd (8675221291/10000000000) (8978493167/10000000000) (imul_nn (8824622563/10000000000) (1765818379/2000000000) pt175.2 hd11.1 (by norm_num)) (imul_nx (-18675159/1250000000) (18675159/1250000000) pt175.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-497636531/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4412133477/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8675221291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8978493167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-382203487/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-628806001/10000000000) := imul_px (-382203487/5000000000) (-628806001/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (618185197/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1379163779/10000000000) := imul_nn (618185197/5000000000) (1379163779/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1000654697/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (900317227/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (56390951/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (83733161/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-393888787/5000000000) (-375245511/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (1966248931/1250000000) (18720903137/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-4204238357/5000000000) (-6916866011/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (163343429/250000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (942177961/312500000) := iadd (163343429/250000000) (942177961/312500000) (iadd (7471106937/5000000000) (37066560763/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5582558743/2000000000) (2516140469/500000000) hT hS11 (by norm_num)
  have f2 := imul_py (-586132127/10000000000) (-105733033/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (6800037167/5000000000) (15170801569/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3238364553/2500000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (37308867173/10000000000) := isub (3238364553/2500000000) (37308867173/10000000000) (isub (28124259781/10000000000) (50908941507/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (25/32) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (9/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (943209/80000000) (83607013/5000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (2155498287/1250000000) (19271928237/10000000000) hT hi11 (by norm_num)
  have hY := iadd (17361887421/10000000000) (19439142263/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5340771187/5000000000) (-4385062161/5000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-301692077/10000000000) (-28977431/1250000000) hM hi11 (by norm_num)
  have hYI := isub (-5224861463/5000000000) (-1693686449/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-91/512) (-75/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-122150092721/625000000) (-1946727027893/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3922668457/500000000) (87335205079/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (3825355117/312500000) (74697906201/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (9699742291/10000000000) (3011238787/2500000000) hwi hi11 (by norm_num)
  have hZ := iadd (26422221207/2000000000) (3228815351/200000000) g1 g2 (by norm_num)
  have g3 := imul_px (-417247749/625000000) (-4933194931/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-67385993393/2500000000) (-30085945781/1250000000) hw hi11 (by norm_num)
  have hZI := isub (29251450283/1250000000) (264610778641/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-109249613/500000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (567294679/250000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9480244751/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (44538355747/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_zero
  have hdI : (9480244751/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (25/32) (13/16) (14309/1024) (1288553/8388608) (0) (9480244751/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

end RB2_H_c107
end EM

#print axioms EM.RB2_H_c107.tile0
#print axioms EM.RB2_H_c107.tile1
#print axioms EM.RB2_H_c107.tile2
#print axioms EM.RB2_H_c107.tile3
#print axioms EM.RB2_H_c107.tile4
#print axioms EM.RB2_H_c107.tile5
#print axioms EM.RB2_H_c107.tile6
#print axioms EM.RB2_H_c107.tile7
#print axioms EM.RB2_H_c107.tile8
#print axioms EM.RB2_H_c107.tile9
