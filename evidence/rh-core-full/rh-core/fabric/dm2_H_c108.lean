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
namespace RB2_H_c108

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

theorem pt0 : ((-9637633101/10000000000) ≤ Real.cos (6987/2048) ∧ Real.cos (6987/2048) ≤ (-96376331/100000000)) ∧ ((-166724279/625000000) ≤ Real.sin (6987/2048) ∧ Real.sin (6987/2048) ≤ (-2667588463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 26 32 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4881017/8388608) :=
  rpow_hi 2 (by norm_num) (25/32) 25 32 (4881017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4710784477/5000000000) ≤ Real.cos (2867/1024) ∧ Real.cos (2867/1024) ≤ (-9421568953/10000000000)) ∧ ((670344343/2000000000) ≤ Real.sin (2867/1024) ∧ Real.sin (2867/1024) ≤ (837930429/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 26 32 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (7111629/16777216) :=
  rpow_hi 3 (by norm_num) (25/32) 25 32 (7111629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8574374357/10000000000) ≤ Real.cos (1107/2048) ∧ Real.cos (1107/2048) ≤ (4287187179/5000000000)) ∧ ((2572941137/5000000000) ≤ Real.sin (1107/2048) ∧ Real.sin (1107/2048) ≤ (205835291/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 26 32 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2840081/8388608) :=
  rpow_hi 4 (by norm_num) (25/32) 25 32 (2840081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8680475739/10000000000) ≤ Real.cos (3749/1024) ∧ Real.cos (3749/1024) ≤ (-4340237869/5000000000)) ∧ ((-992962053/2000000000) ≤ Real.sin (3749/1024) ∧ Real.sin (3749/1024) ≤ (-620601283/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 26 32 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1192861/4194304) :=
  rpow_hi 5 (by norm_num) (25/32) 25 32 (1192861/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4987131949/5000000000) ≤ Real.cos (12721/2048) ∧ Real.cos (12721/2048) ≤ (9974263899/10000000000)) ∧ ((-716979551/10000000000) ≤ Real.sin (12721/2048) ∧ Real.sin (12721/2048) ≤ (-14339591/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 26 32 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4137991/16777216) :=
  rpow_hi 6 (by norm_num) (25/32) 25 32 (4137991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4913824371/10000000000) ≤ Real.cos (4269/2048) ∧ Real.cos (4269/2048) ≤ (-491382437/1000000000)) ∧ ((1741887827/2000000000) ≤ Real.sin (4269/2048) ∧ Real.sin (4269/2048) ≤ (272169973/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 26 32 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1834245/8388608) :=
  rpow_hi 7 (by norm_num) (25/32) 25 32 (1834245/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3445478897/5000000000) ≤ Real.cos (4047/1024) ∧ Real.cos (4047/1024) ≤ (-6890957793/10000000000)) ∧ ((-7246702747/10000000000) ≤ Real.sin (4047/1024) ∧ Real.sin (4047/1024) ≤ (-3623351373/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 26 32 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 8 (by norm_num) (25/32) 25 32 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1938298077/2500000000) ≤ Real.cos (2867/512) ∧ Real.cos (2867/512) ≤ (7753192309/10000000000)) ∧ ((-1578923863/2500000000) ≤ Real.sin (2867/512) ∧ Real.sin (2867/512) ≤ (-6315695451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (13/16) 26 32 (2814475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (3014521/16777216) :=
  rpow_hi 9 (by norm_num) (25/32) 25 32 (3014521/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((7038175669/10000000000) ≤ Real.cos (809/1024) ∧ Real.cos (809/1024) ≤ (703817567/1000000000)) ∧ ((3551903829/5000000000) ≤ Real.sin (809/1024) ∧ Real.sin (809/1024) ≤ (7103807659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (13/16) 26 32 (2583565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2776325/16777216) :=
  rpow_hi 10 (by norm_num) (25/32) 25 32 (2776325/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-655755689/1250000000) ≤ Real.cos (1087/512) ∧ Real.cos (1087/512) ≤ (-5246045511/10000000000)) ∧ ((1064182539/1250000000) ≤ Real.sin (1087/512) ∧ Real.sin (1087/512) ≤ (8513460313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (13/16) 26 32 (1195523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1288553/8388608) :=
  rpow_hi 11 (by norm_num) (25/32) 25 32 (1288553/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4874395997/5000000000) ≤ Real.cos (3447/1024) ∧ Real.cos (3447/1024) ≤ (-9748791993/10000000000)) ∧ ((-2227342513/10000000000) ≤ Real.sin (3447/1024) ∧ Real.sin (3447/1024) ≤ (-139208907/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (9348151/16777216) ≤ (((2:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (27/32) 27 32 (9348151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 26 32 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2288743733/2500000000) ≤ Real.cos (2793/1024) ∧ Real.cos (2793/1024) ≤ (-9154974931/10000000000)) ∧ ((4023236757/10000000000) ≤ Real.sin (2793/1024) ∧ Real.sin (2793/1024) ≤ (2011618379/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (6639703/16777216) ≤ (((3:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (27/32) 27 32 (6639703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 26 32 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((9009985789/10000000000) ≤ Real.cos (919/2048) ∧ Real.cos (919/2048) ≤ (900998579/1000000000)) ∧ ((4338220381/10000000000) ≤ Real.sin (919/2048) ∧ Real.sin (919/2048) ≤ (2169110191/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (5208727/16777216) ≤ (((4:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (27/32) 27 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 26 32 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1831373341/2000000000) ≤ Real.cos (7281/2048) ∧ Real.cos (7281/2048) ≤ (-572304169/625000000)) ∧ ((-251183077/625000000) ≤ Real.sin (7281/2048) ∧ Real.sin (7281/2048) ≤ (-4018929231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2157415/8388608) ≤ (((5:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (27/32) 27 32 (2157415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 26 32 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1227523329/1250000000) ≤ Real.cos (12479/2048) ∧ Real.cos (12479/2048) ≤ (9820186633/10000000000)) ∧ ((-94391929/500000000) ≤ Real.sin (12479/2048) ∧ Real.sin (12479/2048) ≤ (-1887838579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (1849799/8388608) ≤ (((6:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (27/32) 27 32 (1849799/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 26 32 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1878992863/5000000000) ≤ Real.cos (2003/1024) ∧ Real.cos (2003/1024) ≤ (-150319429/400000000)) ∧ ((231675343/250000000) ≤ Real.sin (2003/1024) ∧ Real.sin (2003/1024) ≤ (9267013721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3248389/16777216) ≤ (((7:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (27/32) 27 32 (3248389/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 26 32 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-977172183/1250000000) ≤ Real.cos (7813/2048) ∧ Real.cos (7813/2048) ≤ (-7817377463/10000000000)) ∧ ((-1559018313/2500000000) ≤ Real.sin (7813/2048) ∧ Real.sin (7813/2048) ≤ (-6236073251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2902267/16777216) ≤ (((8:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (27/32) 27 32 (2902267/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((8:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 8 (by norm_num) (13/16) 26 32 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((105611179/156250000) ≤ Real.cos (11171/2048) ∧ Real.cos (11171/2048) ≤ (6759115457/10000000000)) ∧ ((-7369827559/10000000000) ≤ Real.sin (11171/2048) ∧ Real.sin (11171/2048) ≤ (-3684913779/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1313855/8388608) ≤ (((9:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (27/32) 27 32 (1313855/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((9:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (175905/1048576) :=
  rpow_hi 9 (by norm_num) (13/16) 26 32 (175905/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((2007947959/2500000000) ≤ Real.cos (1307/2048) ∧ Real.cos (1307/2048) ≤ (8031791837/10000000000)) ∧ ((1489343813/2500000000) ≤ Real.sin (1307/2048) ∧ Real.sin (1307/2048) ≤ (5957375253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1202097/8388608) ≤ (((10:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (27/32) 27 32 (1202097/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((10:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1291785/8388608) :=
  rpow_hi 10 (by norm_num) (13/16) 26 32 (1291785/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 28 32 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((2:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (2337039/4194304) :=
  rpow_hi 2 (by norm_num) (27/32) 27 32 (2337039/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 28 32 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((3:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (1659927/4194304) :=
  rpow_hi 3 (by norm_num) (27/32) 27 32 (1659927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 28 32 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 4 (by norm_num) (27/32) 27 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 28 32 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((5:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (4314835/16777216) :=
  rpow_hi 5 (by norm_num) (27/32) 27 32 (4314835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 28 32 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((6:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (3699603/16777216) :=
  rpow_hi 6 (by norm_num) (27/32) 27 32 (3699603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 28 32 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((7:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (1624197/8388608) :=
  rpow_hi 7 (by norm_num) (27/32) 27 32 (1624197/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 28 32 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((8:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (11337/65536) :=
  rpow_hi 8 (by norm_num) (27/32) 27 32 (11337/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 28 32 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((9:ℕ)):ℝ)^(-((27/32):ℝ)) ≤ (2627715/16777216) :=
  rpow_hi 9 (by norm_num) (27/32) 27 32 (2627715/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((-4830353081/5000000000) ≤ Real.cos (6969/2048) ∧ Real.cos (6969/2048) ≤ (-9660706161/10000000000)) ∧ ((-2582780763/10000000000) ≤ Real.sin (6969/2048) ∧ Real.sin (6969/2048) ≤ (-1291390381/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-9371462417/10000000000) ≤ Real.cos (713/256) ∧ Real.cos (713/256) ≤ (-585716401/625000000)) ∧ ((3489368449/10000000000) ≤ Real.sin (713/256) ∧ Real.sin (713/256) ≤ (69787369/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((8668373181/10000000000) ≤ Real.cos (1069/2048) ∧ Real.cos (1069/2048) ≤ (4334186591/5000000000)) ∧ ((1246477697/2500000000) ≤ Real.sin (1069/2048) ∧ Real.sin (1069/2048) ≤ (4985910789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-8782796439/10000000000) ≤ Real.cos (7455/2048) ∧ Real.cos (7455/2048) ≤ (-4391398219/5000000000)) ∧ ((-4781473279/10000000000) ≤ Real.sin (7455/2048) ∧ Real.sin (7455/2048) ≤ (-2390736639/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((9954721841/10000000000) ≤ Real.cos (12673/2048) ∧ Real.cos (12673/2048) ≤ (4977360921/5000000000)) ∧ ((-237633261/2500000000) ≤ Real.sin (12673/2048) ∧ Real.sin (12673/2048) ≤ (-950533043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-4686813423/10000000000) ≤ Real.cos (527/256) ∧ Real.cos (527/256) ≤ (-2343406711/5000000000)) ∧ ((8833673071/10000000000) ≤ Real.sin (527/256) ∧ Real.sin (527/256) ≤ (552104567/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-7086509173/10000000000) ≤ Real.cos (4019/1024) ∧ Real.cos (4019/1024) ≤ (-1771627293/2500000000)) ∧ ((-3527796329/5000000000) ≤ Real.sin (4019/1024) ∧ Real.sin (4019/1024) ≤ (-7055592657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((1891215391/2500000000) ≤ Real.cos (713/128) ∧ Real.cos (713/128) ≤ (1512972313/2000000000)) ∧ ((-6540097057/10000000000) ≤ Real.sin (713/128) ∧ Real.sin (713/128) ≤ (-204378033/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((7249974567/10000000000) ≤ Real.cos (389/512) ∧ Real.cos (389/512) ≤ (906246821/1250000000)) ∧ ((6887515427/10000000000) ≤ Real.sin (389/512) ∧ Real.sin (389/512) ≤ (1721878857/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-2486623139/5000000000) ≤ Real.cos (4283/2048) ∧ Real.cos (4283/2048) ≤ (-4973246277/10000000000)) ∧ ((1735129061/2000000000) ≤ Real.sin (4283/2048) ∧ Real.sin (4283/2048) ≤ (4337822653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (2218423/16777216) ≤ (((11:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (27/32) 27 32 (2218423/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((11:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2391051/16777216) :=
  rpow_hi 11 (by norm_num) (13/16) 26 32 (2391051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((-394271573/400000000) ≤ Real.cos (6781/2048) ∧ Real.cos (6781/2048) ≤ (-2464197331/2500000000)) ∧ ((-84316431/500000000) ≤ Real.sin (6781/2048) ∧ Real.sin (6781/2048) ≤ (-1686328619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (8760001/16777216) ≤ (((2:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (15/16) 15 16 (8760001/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 14 16 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((-8771182333/10000000000) ≤ Real.cos (169/64) ∧ Real.cos (169/64) ≤ (-2192795583/2500000000)) ∧ ((4802745099/10000000000) ≤ Real.sin (169/64) ∧ Real.sin (169/64) ≤ (48027451/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (2994943/8388608) ≤ (((3:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (15/16) 15 16 (2994943/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 14 16 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((75437553/80000000) ≤ Real.cos (695/2048) ∧ Real.cos (695/2048) ≤ (4714847063/5000000000)) ∧ ((83219847/250000000) ≤ Real.sin (695/2048) ∧ Real.sin (695/2048) ≤ (3328793881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (2286959/8388608) ≤ (((4:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (15/16) 15 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 14 16 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((-4796700119/5000000000) ≤ Real.cos (1755/512) ∧ Real.cos (1755/512) ≤ (-9593400237/10000000000)) ∧ ((-2822529341/10000000000) ≤ Real.sin (1755/512) ∧ Real.sin (1755/512) ≤ (-141126467/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (927631/4194304) ≤ (((5:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (15/16) 15 16 (927631/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 14 16 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((9455470289/10000000000) ≤ Real.cos (12189/2048) ∧ Real.cos (12189/2048) ≤ (945547029/1000000000)) ∧ ((-813713771/2500000000) ≤ Real.sin (12189/2048) ∧ Real.sin (12189/2048) ≤ (-3254855083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (3127539/16777216) ≤ (((6:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (15/16) 15 16 (3127539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 14 16 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((-2293888729/10000000000) ≤ Real.cos (3691/2048) ∧ Real.cos (3691/2048) ≤ (-286736091/1250000000)) ∧ ((304167143/312500000) ≤ Real.sin (3691/2048) ∧ Real.sin (3691/2048) ≤ (9733348577/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (676675/4194304) ≤ (((7:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (15/16) 15 16 (676675/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((7:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3056747/16777216) :=
  rpow_hi 7 (by norm_num) (7/8) 14 16 (3056747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((-8733306801/10000000000) ≤ Real.cos (1869/512) ∧ Real.cos (1869/512) ≤ (-21833267/25000000)) ∧ ((-4871278307/10000000000) ≤ Real.sin (1869/512) ∧ Real.sin (1869/512) ≤ (-2435639153/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (1194105/8388608) ≤ (((8:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (15/16) 15 16 (1194105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((8:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 8 (by norm_num) (7/8) 14 16 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((5382613417/10000000000) ≤ Real.cos (10815/2048) ∧ Real.cos (10815/2048) ≤ (2691306709/5000000000)) ∧ ((-8427779827/10000000000) ≤ Real.sin (10815/2048) ∧ Real.sin (10815/2048) ≤ (-4213889913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (1069269/8388608) ≤ (((9:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (15/16) 15 16 (1069269/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((9:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1226671/8388608) :=
  rpow_hi 9 (by norm_num) (7/8) 14 16 (1226671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((2244492583/2500000000) ≤ Real.cos (467/1024) ∧ Real.cos (467/1024) ≤ (8977970333/10000000000)) ∧ ((2202047269/5000000000) ≤ Real.sin (467/1024) ∧ Real.sin (467/1024) ≤ (4404094539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (242175/2097152) ≤ (((10:ℕ)):ℝ)^(-((15/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (15/16) 15 16 (242175/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((10:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (69915/524288) :=
  rpow_hi 10 (by norm_num) (7/8) 14 16 (69915/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 16 16 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((2:ℕ)):ℝ)^(-((15/16):ℝ)) ≤ (4380003/8388608) :=
  rpow_hi 2 (by norm_num) (15/16) 15 16 (4380003/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 16 16 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((3:ℕ)):ℝ)^(-((15/16):ℝ)) ≤ (5989891/16777216) :=
  rpow_hi 3 (by norm_num) (15/16) 15 16 (5989891/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 16 16 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((4:ℕ)):ℝ)^(-((15/16):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 4 (by norm_num) (15/16) 15 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 16 16 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((5:ℕ)):ℝ)^(-((15/16):ℝ)) ≤ (3710529/16777216) :=
  rpow_hi 5 (by norm_num) (15/16) 15 16 (3710529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 16 16 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((6:ℕ)):ℝ)^(-((15/16):ℝ)) ≤ (390943/2097152) :=
  rpow_hi 6 (by norm_num) (15/16) 15 16 (390943/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 16 16 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((7:ℕ)):ℝ)^(-((15/16):ℝ)) ≤ (2706705/16777216) :=
  rpow_hi 7 (by norm_num) (15/16) 15 16 (2706705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((-9706963173/10000000000) ≤ Real.cos (6931/2048) ∧ Real.cos (6931/2048) ≤ (-2426740793/2500000000)) ∧ ((-1201547541/5000000000) ≤ Real.sin (6931/2048) ∧ Real.sin (6931/2048) ≤ (-2403095081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-9267063939/10000000000) ≤ Real.cos (5645/2048) ∧ Real.cos (5645/2048) ≤ (-4633531969/5000000000)) ∧ ((1878930943/5000000000) ≤ Real.sin (5645/2048) ∧ Real.sin (5645/2048) ≤ (3757861887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((884510993/1000000000) ≤ Real.cos (497/1024) ∧ Real.cos (497/1024) ≤ (8845109931/10000000000)) ∧ ((4665193491/10000000000) ≤ Real.sin (497/1024) ∧ Real.sin (497/1024) ≤ (1166298373/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-8977931097/10000000000) ≤ Real.cos (921/256) ∧ Real.cos (921/256) ≤ (-1122241387/1250000000)) ∧ ((-4404174523/10000000000) ≤ Real.sin (921/256) ∧ Real.sin (921/256) ≤ (-2202087261/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((4949277389/5000000000) ≤ Real.cos (393/64) ∧ Real.cos (393/64) ≤ (9898554779/10000000000)) ∧ ((-1420779117/10000000000) ≤ Real.sin (393/64) ∧ Real.sin (393/64) ≤ (-355194779/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-1056988771/2500000000) ≤ Real.cos (4111/2048) ∧ Real.cos (4111/2048) ≤ (-4227955083/10000000000)) ∧ ((1132781393/1250000000) ≤ Real.sin (4111/2048) ∧ Real.sin (4111/2048) ≤ (1812450229/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (25/32) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-7/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4881017/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (4959121503309465663/512000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783819/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6987/2048) (4853/524288) (by norm_num) hx2
  have hc2r : (-2415581317/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505611/2000000000) := cos_encl2 _ (6987/2048) (isub (-2415581317/2500000000) (-1922505611/2000000000) (imul_py (-9637633101/10000000000) (-4818610111/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-24692167/10000000000) (24692167/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1378398947/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2578264753/10000000000) := sin_encl2 _ (6987/2048) (iadd (-1378398947/5000000000) (-2578264753/10000000000) (imul_py (-166724279/625000000) (-2667474183/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-8920943/1000000000) (8920943/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2415581317/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505611/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1378398947/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2578264753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2811072701/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1094663489/2000000000) := imul_px (-2811072701/5000000000) (-1094663489/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-320815501/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-734024461/5000000000) := imul_px (-320815501/2000000000) (-734024461/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2188927299/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (905336511/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-320815501/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-734024461/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7111629/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (7860021619269325001/512000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (184443/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (2867/1024) (955/65536) (by norm_num) hx3
  have hc3r : (-378816429/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371726859/10000000000) := cos_encl2 _ (2867/1024) (isub (-378816429/400000000) (-9371726859/10000000000) (imul_py (-4710784477/5000000000) (-942056863/1000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-48841771/10000000000) (48841771/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1607036697/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (872253543/2500000000) := sin_encl2 _ (2867/1024) (iadd (1607036697/5000000000) (872253543/2500000000) (imul_nn (67027317/200000000) (837930429/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-17161557/1250000000) (17161557/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-378816429/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371726859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1607036697/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (872253543/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4014375661/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3838472373/10000000000) := imul_px (-4014375661/10000000000) (-3838472373/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1316420347/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (739472341/5000000000) := imul_nn (1316420347/10000000000) (739472341/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (363478937/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (344105091/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-143828579/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (136197/125000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2840081/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (9918243006625585011/512000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (586201/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1107/2048) (19417/1048576) (by norm_num) hx4
  have hc4r : (2119403861/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167415801/2500000000) := cos_encl2 _ (1107/2048) (isub (2119403861/2500000000) (2167415801/2500000000) (imul_nn (857290429/1000000000) (4287187179/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-47644423/5000000000) (47644423/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (498622409/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5304658203/10000000000) := sin_encl2 _ (1107/2048) (iadd (498622409/1000000000) (5304658203/10000000000) (imul_nn (2572500009/5000000000) (205835291/400000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19846991/1250000000) (19846991/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2119403861/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167415801/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (498622409/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5304658203/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2748525581/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (587047237/2000000000) := imul_nn (2748525581/10000000000) (587047237/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (25259101/156250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1795966503/10000000000) := imul_nn (25259101/156250000) (1795966503/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1556002259/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3623446367/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (664462653/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1806862263/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1192861/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (23029447089006186603/1024000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (477061/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (3749/1024) (2811/131072) (by norm_num) hx5
  have hc5r : (-8786952193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572003031/10000000000) := cos_encl2 _ (3749/1024) (isub (-8786952193/10000000000) (-8572003031/10000000000) (imul_py (-8680475739/10000000000) (-1735695897/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-53238227/5000000000) (53238227/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-160967929/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4777505041/10000000000) := sin_encl2 _ (3749/1024) (iadd (-160967929/312500000) (-4777505041/10000000000) (imul_py (-992962053/2000000000) (-620458563/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-186163463/10000000000) (186163463/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8786952193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572003031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-160967929/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4777505041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1249505589/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2318296141/10000000000) := imul_px (-1249505589/5000000000) (-2318296141/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-732469043/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-32301877/250000000) := imul_px (-732469043/5000000000) (-32301877/250000000) hp5 hs5 (by norm_num)
  have hS5 : (30649667/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (652575113/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6800639/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (514787183/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4137991/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (25638286245170874389/1024000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1622087/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12721/2048) (6201/262144) (by norm_num) hx6
  have hc6r : (995451321/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995612003/5000000000) := cos_encl2 _ (12721/2048) (isub (995451321/1000000000) (4995612003/5000000000) (imul_nn (9971473317/10000000000) (9974263899/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-16960107/10000000000) (16960107/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952920143/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240419181/5000000000) := sin_encl2 _ (12721/2048) (iadd (-952920143/10000000000) (-240419181/5000000000) (imul_py (-716979551/10000000000) (-358389477/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14746287/625000000) (14746287/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (995451321/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4995612003/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952920143/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-240419181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (72547413/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (492854059/2000000000) := imul_nn (72547413/312500000) (492854059/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-29378943/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-112137531/10000000000) := imul_px (-29378943/1250000000) (-112137531/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (733627639/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3769420521/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-92761081/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (100662413/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1834245/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (27844028322819109111/1024000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (553191/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4269/2048) (6759/262144) (by norm_num) hx7
  have hc7r : (-2569192267/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2343815437/5000000000) := cos_encl2 _ (4269/2048) (isub (-2569192267/5000000000) (-2343815437/5000000000) (imul_py (-4913824371/10000000000) (-4912191037/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-224560163/10000000000) (224560163/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (68638787/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4418067459/5000000000) := sin_encl2 _ (4269/2048) (iadd (68638787/80000000) (4418067459/5000000000) (imul_nn (8706544157/10000000000) (272169973/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-63347891/5000000000) (63347891/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2569192267/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2343815437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (68638787/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4418067459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1123554247/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-482259697/5000000000) := imul_px (-1123554247/10000000000) (-482259697/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (441343953/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (241512601/1250000000) := imul_nn (441343953/2500000000) (241512601/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1810956309/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2804901127/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (43572859/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (116737523/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (29754729019883394409/1024000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2086503/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4047/1024) (14439/524288) (by norm_num) hx8
  have hc8r : (-443158343/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-668876883/1000000000) := cos_encl2 _ (4047/1024) (isub (-443158343/625000000) (-668876883/1000000000) (imul_py (-3445478897/5000000000) (-1722086131/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-99787847/5000000000) (99787847/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7436481151/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1763544041/2500000000) := sin_encl2 _ (4047/1024) (iadd (-7436481151/10000000000) (-1763544041/2500000000) (imul_py (-7246702747/10000000000) (-905494321/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-47444601/2500000000) (47444601/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-443158343/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-668876883/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7436481151/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1763544041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1396819227/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-308691857/2500000000) := imul_px (-1396819227/10000000000) (-308691857/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-732485071/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-40694461/312500000) := imul_px (-732485071/5000000000) (-40694461/312500000) hp8 hs8 (by norm_num)
  have hS8 : (207068541/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1570133699/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-35319327/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (258131927/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3014521/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (7860021619272644689/256000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (184443/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (2867/512) (955/32768) (by norm_num) hx9
  have hc9r : (3782916563/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7937258751/10000000000) := cos_encl2 _ (2867/512) (isub (3782916563/5000000000) (7937258751/10000000000) (imul_nn (484368723/625000000) (7753192309/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-92033221/5000000000) (92033221/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1308331343/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1217410389/2000000000) := sin_encl2 _ (2867/512) (iadd (-1308331343/2000000000) (-1217410389/2000000000) (imul_py (-1578923863/2500000000) (-789126651/1250000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-225961263/10000000000) (225961263/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782916563/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7937258751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1308331343/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1217410389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1269212257/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (713081157/5000000000) := imul_nn (1269212257/10000000000) (713081157/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1175401303/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-510569081/5000000000) := imul_px (-1175401303/10000000000) (-510569081/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1683349339/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2996296013/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1246039957/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5694773/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2776325/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (3294769009563841099/102400000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (199111/262144) (215097/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (809/1024) (7993/262144) (by norm_num) hx10
  have hc10r : (3409151341/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (906847123/1250000000) := cos_encl2 _ (809/1024) (isub (3409151341/5000000000) (906847123/1250000000) (imul_nn (1758725999/2500000000) (703817567/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-108300657/5000000000) (108300657/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6885905339/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1829601949/2500000000) := sin_encl2 _ (809/1024) (iadd (6885905339/10000000000) (1829601949/2500000000) (imul_nn (1775126369/2500000000) (7103807659/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-214600137/10000000000) (214600137/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3409151341/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (906847123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6885905339/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1829601949/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1049967299/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1200534029/10000000000) := imul_nn (1049967299/10000000000) (1200534029/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1060377599/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (605531887/5000000000) := imul_nn (1060377599/10000000000) (605531887/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1366658319/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2098415021/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-92831179/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30561333/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1288553/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (17155741729229241553/512000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (274121/131072) (282423/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1087/512) (4151/131072) (by norm_num) hx11
  have hc11r : (-5515663537/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2486898343/5000000000) := cos_encl2 _ (1087/512) (isub (-5515663537/10000000000) (-2486898343/5000000000) (imul_py (-655755689/1250000000) (-5243414711/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-10784721/400000000) (10784721/400000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8343050711/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169900141/2500000000) := sin_encl2 _ (1087/512) (iadd (8343050711/10000000000) (2169900141/2500000000) (imul_nn (4254595481/5000000000) (8513460313/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-166140251/10000000000) (166140251/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5515663537/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2486898343/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8343050711/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2169900141/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-847247219/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-708852807/10000000000) := imul_px (-847247219/10000000000) (-708852807/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1189030291/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1333251637/10000000000) := imul_nn (1189030291/10000000000) (1333251637/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1886069419/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (697595447/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1003367933/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2555704957/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-762995021/10000000000) (-2762797/78125000) hM hS11 (by norm_num)
  have e2 := imul_nn (14020695071/10000000000) (17889934699/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-9319719409/10000000000) (-7797380877/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (3937980641/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (5525770101/2000000000) := iadd (3937980641/10000000000) (5525770101/2000000000) (iadd (265154001/200000000) (17713115691/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (26355241519/10000000000) (4883168129/1000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-27953023/500000000) (-188131487/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (13079333201/10000000000) (14665768007/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (11877604999/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (36311408549/10000000000) := isub (11877604999/10000000000) (36311408549/10000000000) (isub (13271686503/5000000000) (197562967/40000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (25/32) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (9/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (132909901/10000000000) (18533533/1000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (16615072689/10000000000) (9332761459/5000000000) hT hi11 (by norm_num)
  have hY := iadd (1674798259/1000000000) (2356357281/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5930730533/5000000000) (-9905248843/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-72912199/2500000000) (-222943179/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-11638517887/10000000000) (-9613600047/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-91/512) (-75/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-100443/512) (-390817796707/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7860168457/1000000000) (35/4) hT h2s (by norm_num)
  have g1 := imul_nx (13851614611/1000000000) (166211039879/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (9345978387/10000000000) (729121989/625000000) hwi hi11 (by norm_num)
  have hZ := iadd (147862124497/10000000000) (177876991703/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7413413167/10000000000) (-2785851237/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-261554285499/10000000000) (-232347099273/10000000000) hw hi11 (by norm_num)
  have hZI := isub (112466843053/5000000000) (10239303321/400000000) g3 g4 (by norm_num)
  have hPR2 : (-2183640437/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (10301206089/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9194224049/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (22034964743/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_zero
  have hdI : (9194224049/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (25/32) (13/16) (14) (1288553/8388608) (0) (9194224049/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (27/32)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-5/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9348151/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (1232762260624206399/128000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1774533/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3447/1024) (9669/524288) (by norm_num) hx2
  have hc2r : (-2447467247/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706057153/10000000000) := cos_encl2 _ (3447/1024) (isub (-2447467247/2500000000) (-9706057153/10000000000) (imul_py (-4874395997/5000000000) (-9747134147/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_nx (-20538497/5000000000) (20538497/5000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-601782809/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023587507/5000000000) := sin_encl2 _ (3447/1024) (iadd (-601782809/2500000000) (-1023587507/5000000000) (imul_py (-2227342513/10000000000) (-2226963737/10000000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-179788723/10000000000) (179788723/10000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447467247/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706057153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-601782809/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1023587507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5574297257/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1081629847/2000000000) := imul_px (-5574297257/10000000000) (-1081629847/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1370607213/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1140672037/10000000000) := imul_px (-1370607213/10000000000) (-1140672037/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4425702743/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (918370153/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1370607213/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1140672037/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6639703/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (1953881955394576073/128000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (722665/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2793/1024) (7657/262144) (by norm_num) hx3
  have hc3r : (-4636245103/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1806710853/2000000000) := cos_encl2 _ (2793/1024) (isub (-4636245103/5000000000) (-1806710853/2000000000) (imul_py (-2288743733/2500000000) (-9151069539/10000000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-58757637/5000000000) (58757637/5000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (187705579/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (171625827/400000000) := sin_encl2 _ (2793/1024) (iadd (187705579/500000000) (171625827/400000000) (imul_nn (4021520497/10000000000) (2011618379/5000000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-267408917/10000000000) (267408917/10000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4636245103/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1806710853/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (187705579/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (171625827/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-474728723/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-893773397/2500000000) := imul_px (-474728723/1250000000) (-893773397/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1485716457/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1757364157/10000000000) := imul_nn (1485716457/10000000000) (1757364157/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (627872959/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1016757177/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (28777311/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (15417303/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5208727/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (2465524521250066803/128000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216005/524288) (254523/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (919/2048) (19259/524288) (by norm_num) hx4
  have hc4r : (8844548363/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9169344361/10000000000) := cos_encl2 _ (919/2048) (isub (8844548363/10000000000) (9169344361/10000000000) (imul_nn (4501953467/5000000000) (900998579/1000000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-159358571/10000000000) (159358571/10000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (400432401/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4669189843/10000000000) := sin_encl2 _ (919/2048) (iadd (400432401/1000000000) (4669189843/10000000000) (imul_nn (4335293471/10000000000) (2169110191/5000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-330969461/10000000000) (330969461/10000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8844548363/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9169344361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (400432401/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4669189843/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (549183343/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2972793573/10000000000) := imul_nn (549183343/2000000000) (2972793573/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1243199741/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (756899131/5000000000) := imul_nn (1243199741/10000000000) (756899131/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1686894837/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15958203/40000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (271661797/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1065245191/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2157415/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (5724770654524775019/256000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3683275/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7281/2048) (44597/1048576) (by norm_num) hx5
  have hc5r : (-9327795839/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89776557/100000000) := cos_encl2 _ (7281/2048) (isub (-9327795839/10000000000) (-89776557/100000000) (imul_py (-1831373341/2000000000) (-4574292417/5000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-85464567/5000000000) (85464567/5000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2204190027/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1812921757/5000000000) := sin_encl2 _ (7281/2048) (iadd (-2204190027/5000000000) (-1812921757/5000000000) (imul_py (-251183077/625000000) (-31369487/78125000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-194725411/5000000000) (194725411/5000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9327795839/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-89776557/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2204190027/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1812921757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-315337863/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-230890859/1000000000) := imul_px (-315337863/1250000000) (-230890859/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1192246631/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-932508609/10000000000) := imul_px (-1192246631/10000000000) (-932508609/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (85108677/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (21008027/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (83031177/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1197981773/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1849799/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (6373288432040869397/256000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339617/1048576) (6438879/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12479/2048) (49631/1048576) (by norm_num) hx6
  have hc6r : (9719831731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (198190829/200000000) := cos_encl2 _ (12479/2048) (isub (9719831731/10000000000) (198190829/200000000) (imul_nn (2452296637/2500000000) (9820186633/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-89354817/10000000000) (89354817/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-588161447/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-355229177/2500000000) := sin_encl2 _ (12479/2048) (iadd (-588161447/2500000000) (-355229177/2500000000) (imul_py (-94391929/500000000) (-471430979/2500000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-58100901/1250000000) (58100901/1250000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9719831731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (198190829/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-588161447/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-355229177/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2143351437/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2311032193/10000000000) := imul_nn (2143351437/10000000000) (2311032193/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-548667179/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-12533237/400000000) := imul_px (-548667179/10000000000) (-12533237/400000000) hp6 hs6 (by norm_num)
  have hS6 : (2994438207/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3991674353/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-15304193/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (27645339/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3248389/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (6921602400186426103/256000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1997243/1048576) (2104901/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2003/1024) (53829/1048576) (by norm_num) hx7
  have hc7r : (-2116855489/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3277308731/10000000000) := cos_encl2 _ (2003/1024) (isub (-2116855489/5000000000) (-3277308731/10000000000) (imul_py (-1878992863/5000000000) (-3753033983/10000000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-118931313/2500000000) (118931313/2500000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4530942753/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9459931177/10000000000) := sin_encl2 _ (2003/1024) (iadd (4530942753/5000000000) (9459931177/10000000000) (imul_nn (4627401481/5000000000) (9267013721/10000000000) pt45.2 hd7.1 (by norm_num)) (imul_nx (-12057341/625000000) (12057341/625000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2116855489/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3277308731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4530942753/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9459931177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-871122829/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-158637369/2500000000) := imul_px (-871122829/10000000000) (-158637369/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (877276933/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (389292611/2000000000) := imul_nn (877276933/5000000000) (389292611/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1061657689/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3357124877/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1371949041/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2831113903/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2902267/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (7396573563751850857/256000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942745/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7813/2048) (57511/1048576) (by norm_num) hx8
  have hc8r : (-81594059/100000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1865897759/2500000000) := cos_encl2 _ (7813/2048) (isub (-81594059/100000000) (-1865897759/2500000000) (imul_py (-977172183/1250000000) (-487851217/625000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-85507109/2500000000) (85507109/2500000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3332415553/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-289896791/500000000) := sin_encl2 _ (7813/2048) (iadd (-3332415553/5000000000) (-289896791/500000000) (imul_py (-1559018313/2500000000) (-3113346837/5000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-214378927/5000000000) (214378927/5000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-81594059/100000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1865897759/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3332415553/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-289896791/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-301250803/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-322779029/2500000000) := imul_px (-301250803/2000000000) (-322779029/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1230350437/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1002976763/10000000000) := imul_px (-1230350437/10000000000) (-1002976763/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (617061363/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2066008761/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (35399651/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (91406857/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1313855/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (1953881955395401297/64000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1414697/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11171/2048) (15191/262144) (by norm_num) hx9
  have hc9r : (6320691957/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3593095041/5000000000) := cos_encl2 _ (11171/2048) (isub (6320691957/10000000000) (3593095041/5000000000) (imul_nn (3373883291/5000000000) (6759115457/10000000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-3416597/80000000) (3416597/80000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1940377997/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6965768841/10000000000) := sin_encl2 _ (11171/2048) (iadd (-1940377997/2500000000) (-6965768841/10000000000) (imul_py (-7369827559/10000000000) (-735745327/1000000000) pt51.2 hd9.1 (by norm_num)) (imul_px (-391684429/10000000000) (391684429/10000000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6320691957/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3593095041/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1940377997/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6965768841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (494985147/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1205527083/10000000000) := imul_nn (494985147/5000000000) (1205527083/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1302040831/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-272751159/2500000000) := imul_px (-1302040831/10000000000) (-272751159/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1607031657/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (817883961/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1160442227/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (92141563/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1202097/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291785/8388608) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (819029517577649227/25600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (366455/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1307/2048) (31863/524288) (by norm_num) hx10
  have hc10r : (3827453327/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (524615279/625000000) := cos_encl2 _ (1307/2048) (isub (3827453327/5000000000) (524615279/625000000) (imul_nn (8016959281/10000000000) (8031791837/10000000000) pt54.1 hd10.1 (by norm_num)) (imul_px (-362052627/10000000000) (362052627/10000000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5458250677/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3222749081/5000000000) := sin_encl2 _ (1307/2048) (iadd (5458250677/10000000000) (3222749081/5000000000) (imul_nn (2973186793/5000000000) (5957375253/10000000000) pt54.2 hd10.1 (by norm_num)) (imul_px (-488122909/10000000000) (488122909/10000000000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3827453327/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (524615279/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5458250677/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3222749081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (34279899/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (646295689/5000000000) := imul_nn (34279899/312500000) (646295689/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (391086743/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (99256013/1000000000) := imul_nn (391086743/5000000000) (99256013/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (108159537/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2282063611/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-378268741/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (864846317/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-171154771/2000000000) (-422498191/10000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-5275814609/10000000000) (24124482617/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (34279899/31250000) (646295689/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (302373701/625000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (18313949103/5000000000) := iadd (302373701/625000000) (18313949103/5000000000) (iadd (-383224279/625000000) (11850992213/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3757065167/1000000000) (7957136839/1250000000) hT hS10 (by norm_num)
  have f2 := imul_nx (-324317369/10000000000) (70925389/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (391086743/500000000) (99256013/100000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (27574124981/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (56159677221/10000000000) := isub (27574124981/10000000000) (56159677221/10000000000) (isub (37499726281/10000000000) (63981412081/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (27/32) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-60590221/2500000000) (-34279899/2000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (1358491743/1250000000) (6921749891/5000000000) hT hi10 (by norm_num)
  have hY := iadd (531278653/500000000) (13672100287/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3810425023/2500000000) (9014057647/5000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-7444201/400000000) (-122214607/10000000000) hM hi10 (by norm_num)
  have hYI := isub (15363914699/10000000000) (18214220319/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-81/512) (-65/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-973422107697/5000000000) (-965924758911/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10855102539/1250000000) (23971862793/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-251647404713/10000000000) (-211915540333/10000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (1358491743/2000000000) (9517406101/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-122427472999/5000000000) (-25299766779/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (9526062557/10000000000) (2478865853/2000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-193235994753/10000000000) (-75552073589/5000000000) hw hi10 (by norm_num)
  have hZI := isub (32126041947/2000000000) (102815162009/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-1009632203/2500000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (14814230279/5000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9902799951/5000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (25095652953/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_zero
  have hdI : (9902799951/5000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (13/16) (27/32) (7141/512) (1291785/8388608) (0) (9902799951/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (27/32) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-5/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2337039/4194304) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (1232762260624206399/128000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1774533/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3447/1024) (9669/524288) (by norm_num) hx2
  have hc2r : (-2447467247/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706057153/10000000000) := cos_encl2 _ (3447/1024) (isub (-2447467247/2500000000) (-9706057153/10000000000) (imul_py (-4874395997/5000000000) (-9747134147/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_nx (-20538497/5000000000) (20538497/5000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-601782809/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023587507/5000000000) := sin_encl2 _ (3447/1024) (iadd (-601782809/2500000000) (-1023587507/5000000000) (imul_py (-2227342513/10000000000) (-2226963737/10000000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-179788723/10000000000) (179788723/10000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447467247/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706057153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-601782809/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1023587507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-272742577/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5292263517/10000000000) := imul_px (-272742577/500000000) (-5292263517/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1341237921/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-558114869/5000000000) := imul_px (-1341237921/10000000000) (-558114869/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (227257423/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4707736483/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1341237921/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-558114869/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1659927/4194304) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (1953881955394576073/128000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (722665/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2793/1024) (7657/262144) (by norm_num) hx3
  have hc3r : (-4636245103/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1806710853/2000000000) := cos_encl2 _ (2793/1024) (isub (-4636245103/5000000000) (-1806710853/2000000000) (imul_py (-2288743733/2500000000) (-9151069539/10000000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-58757637/5000000000) (58757637/5000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (187705579/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (171625827/400000000) := sin_encl2 _ (2793/1024) (iadd (187705579/500000000) (171625827/400000000) (imul_nn (4021520497/10000000000) (2011618379/5000000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-267408917/10000000000) (267408917/10000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4636245103/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1806710853/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (187705579/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (171625827/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3669656957/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-215902371/625000000) := imul_px (-3669656957/10000000000) (-215902371/625000000) hp3 hc3 (by norm_num)
  have hi3 : (1435575087/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (339610987/2000000000) := imul_nn (1435575087/10000000000) (339610987/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (875491503/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1253298547/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (47168583/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (581825197/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (2465524521250066803/128000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216005/524288) (254523/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (919/2048) (19259/524288) (by norm_num) hx4
  have hc4r : (8844548363/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9169344361/10000000000) := cos_encl2 _ (919/2048) (isub (8844548363/10000000000) (9169344361/10000000000) (imul_nn (4501953467/5000000000) (900998579/1000000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-159358571/10000000000) (159358571/10000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (400432401/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4669189843/10000000000) := sin_encl2 _ (919/2048) (iadd (400432401/1000000000) (4669189843/10000000000) (imul_nn (4335293471/10000000000) (2169110191/5000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-330969461/10000000000) (330969461/10000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8844548363/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9169344361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (400432401/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4669189843/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1314749411/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2846757019/10000000000) := imul_nn (1314749411/5000000000) (2846757019/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (238098427/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (724809127/5000000000) := imul_nn (238098427/2000000000) (724809127/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (140199613/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2050027783/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1284829301/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2031443451/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4314835/16777216) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (5724770654524775019/256000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3683275/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7281/2048) (44597/1048576) (by norm_num) hx5
  have hc5r : (-9327795839/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89776557/100000000) := cos_encl2 _ (7281/2048) (isub (-9327795839/10000000000) (-89776557/100000000) (imul_py (-1831373341/2000000000) (-4574292417/5000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-85464567/5000000000) (85464567/5000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2204190027/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1812921757/5000000000) := sin_encl2 _ (7281/2048) (iadd (-2204190027/5000000000) (-1812921757/5000000000) (imul_py (-251183077/625000000) (-31369487/78125000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-194725411/5000000000) (194725411/5000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9327795839/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-89776557/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2204190027/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1812921757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2398961781/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-274456771/1250000000) := imul_px (-2398961781/10000000000) (-274456771/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1133765731/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-88676807/1000000000) := imul_px (-1133765731/10000000000) (-88676807/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (1080106/9765625) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (952200699/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15106357/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1144675381/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3699603/16777216) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (6373288432040869397/256000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339617/1048576) (6438879/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12479/2048) (49631/1048576) (by norm_num) hx6
  have hc6r : (9719831731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (198190829/200000000) := cos_encl2 _ (12479/2048) (isub (9719831731/10000000000) (198190829/200000000) (imul_nn (2452296637/2500000000) (9820186633/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-89354817/10000000000) (89354817/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-588161447/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-355229177/2500000000) := sin_encl2 _ (12479/2048) (iadd (-588161447/2500000000) (-355229177/2500000000) (imul_py (-94391929/500000000) (-471430979/2500000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-58100901/1250000000) (58100901/1250000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9719831731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (198190829/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-588161447/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-355229177/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (81065493/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2185187893/10000000000) := imul_nn (81065493/400000000) (2185187893/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-518790211/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-59253759/2000000000) := imul_px (-518790211/10000000000) (-59253759/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (3132665869/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4089589291/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-367726641/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (424203293/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1624197/8388608) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (6921602400186426103/256000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1997243/1048576) (2104901/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2003/1024) (53829/1048576) (by norm_num) hx7
  have hc7r : (-2116855489/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3277308731/10000000000) := cos_encl2 _ (2003/1024) (isub (-2116855489/5000000000) (-3277308731/10000000000) (imul_py (-1878992863/5000000000) (-3753033983/10000000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-118931313/2500000000) (118931313/2500000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4530942753/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9459931177/10000000000) := sin_encl2 _ (2003/1024) (iadd (4530942753/5000000000) (9459931177/10000000000) (imul_nn (4627401481/5000000000) (9267013721/10000000000) pt45.2 hd7.1 (by norm_num)) (imul_nx (-12057341/625000000) (12057341/625000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2116855489/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3277308731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4530942753/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9459931177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-163945691/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-59711261/1000000000) := imul_px (-163945691/2000000000) (-59711261/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (825519741/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (5723831/31250000) := imul_nn (825519741/5000000000) (5723831/31250000) hp7 hs7 (by norm_num)
  have hS7 : (1156468707/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3492476681/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1283312841/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1340016253/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (7396573563751850857/256000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942745/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7813/2048) (57511/1048576) (by norm_num) hx8
  have hc8r : (-81594059/100000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1865897759/2500000000) := cos_encl2 _ (7813/2048) (isub (-81594059/100000000) (-1865897759/2500000000) (imul_py (-977172183/1250000000) (-487851217/625000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-85507109/2500000000) (85507109/2500000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3332415553/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-289896791/500000000) := sin_encl2 _ (7813/2048) (iadd (-3332415553/5000000000) (-289896791/500000000) (imul_py (-1559018313/2500000000) (-3113346837/5000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-214378927/5000000000) (214378927/5000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-81594059/100000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1865897759/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3332415553/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-289896791/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1411486583/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1209883823/10000000000) := imul_px (-1411486583/10000000000) (-1209883823/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-576470873/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-469936571/5000000000) := imul_px (-576470873/5000000000) (-469936571/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (901450831/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1141296429/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26074219/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (435039841/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2627715/16777216) := rpow_mid 9 (by norm_num) rp71 rp72 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (1953881955395401297/64000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1414697/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11171/2048) (15191/262144) (by norm_num) hx9
  have hc9r : (6320691957/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3593095041/5000000000) := cos_encl2 _ (11171/2048) (isub (6320691957/10000000000) (3593095041/5000000000) (imul_nn (3373883291/5000000000) (6759115457/10000000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-3416597/80000000) (3416597/80000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1940377997/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6965768841/10000000000) := sin_encl2 _ (11171/2048) (iadd (-1940377997/2500000000) (-6965768841/10000000000) (imul_py (-7369827559/10000000000) (-735745327/1000000000) pt51.2 hd9.1 (by norm_num)) (imul_px (-391684429/10000000000) (391684429/10000000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6320691957/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3593095041/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1940377997/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6965768841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (924276557/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1125529973/10000000000) := imul_nn (924276557/10000000000) (1125529973/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1215639203/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-101860633/1000000000) := imul_px (-1215639203/10000000000) (-101860633/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (456431847/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3408122831/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-271317027/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (360776517/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-532519193/10000000000) (-228215923/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-15136522577/10000000000) (2515922957/2500000000) hT hI9 (by norm_num)
  have e3 := icmul (8318489013/10000000000) (10129769757/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-7350552757/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (9982622831/5000000000) := iadd (-7350552757/10000000000) (9982622831/5000000000) (iadd (-1566904177/1000000000) (1967095181/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12683813123/5000000000) (47533994407/10000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (-56371331/5000000000) (84786571/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (-10940752827/10000000000) (-916745697/1000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (17182755037/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (7323436237/1250000000) := isub (17182755037/5000000000) (7323436237/1250000000) (isub (1574878319/625000000) (47646737069/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (27/32) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (11/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-175864059/10000000000) (-115534569/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-16954842869/10000000000) (-14153057483/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-1070669183/625000000) (-3567148013/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12541396/9765625) (15698065503/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (127325791/10000000000) (94971813/5000000000) hM hi9 (by norm_num)
  have hYI := isub (6326222939/5000000000) (30411601/19531250) v1 v2 (by norm_num)
  have hm := imul_py (-35/256) (-27/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-486657342911/2500000000) (-241454334259/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (95524902343/10000000000) (26151123047/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-219098970411/10000000000) (-178536464593/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-1589516519/1250000000) (-9730227019/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-231815102563/10000000000) (-47066672903/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (34488839/39062500) (11773549127/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (314812049/16000000) (236639897789/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-45562151001/2000000000) (-92491990749/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-1181346433/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (26787389019/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (195766251/80000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (25274226157/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_zero
  have hdI : (195766251/80000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (27/32) (7/8) (7141/512) (2627715/16777216) (0) (195766251/80000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (27/32)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-5/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9348151/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (2474882008185959487/256000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1793769/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6969/2048) (9705/524288) (by norm_num) hx2
  have hc2r : (-2427128887/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2402810413/2500000000) := cos_encl2 _ (6969/2048) (isub (-2427128887/2500000000) (-2402810413/2500000000) (imul_py (-4830353081/5000000000) (-4829525519/5000000000) pt73.1 hd2.1 (by norm_num)) (imul_nx (-23904693/5000000000) (23904693/5000000000) pt73.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1380804171/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2403510687/10000000000) := sin_encl2 _ (6969/2048) (iadd (-1380804171/5000000000) (-2403510687/10000000000) (imul_py (-2582780763/10000000000) (-1291169133/5000000000) pt73.2 hd2.1 (by norm_num)) (imul_nx (-178827579/10000000000) (178827579/10000000000) pt73.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2427128887/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2402810413/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1380804171/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2403510687/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2763987529/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5355318681/10000000000) := imul_px (-2763987529/5000000000) (-5355318681/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1572444517/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-669609929/5000000000) := imul_px (-1572444517/10000000000) (-669609929/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2236012471/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4644681319/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1572444517/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-669609929/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6639703/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (3922595176686159049/256000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2889989/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (713/256) (30459/1048576) (by norm_num) hx3
  have hc3r : (-4736410737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2316537403/2500000000) := cos_encl2 _ (713/256) (isub (-4736410737/5000000000) (-2316537403/2500000000) (imul_py (-9371462417/10000000000) (-9367508669/10000000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-101359057/10000000000) (101359057/10000000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215674389/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (940397593/2500000000) := sin_encl2 _ (713/256) (iadd (3215674389/10000000000) (940397593/2500000000) (imul_nn (3487896311/10000000000) (69787369/200000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-136110961/5000000000) (136110961/5000000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4736410737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2316537403/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215674389/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (940397593/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-775976307/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3667144857/10000000000) := imul_px (-775976307/2000000000) (-3667144857/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (254525219/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1540673501/10000000000) := imul_nn (254525219/2000000000) (1540673501/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (592143407/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (488768231/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-149909211/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (201453643/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5208727/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (4949764016375239539/256000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (508953/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1069/2048) (38375/1048576) (by norm_num) hx4
  have hc4r : (1696019503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1106355477/1250000000) := cos_encl2 _ (1069/2048) (isub (1696019503/2000000000) (1106355477/1250000000) (imul_nn (8662568149/10000000000) (4334186591/5000000000) pt75.1 hd4.1 (by norm_num)) (imul_px (-91235317/5000000000) (91235317/5000000000) pt75.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4665333189/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2651574713/5000000000) := sin_encl2 _ (1069/2048) (iadd (4665333189/10000000000) (2651574713/5000000000) (imul_nn (2491285913/5000000000) (4985910789/10000000000) pt75.2 hd4.1 (by norm_num)) (imul_px (-317238637/10000000000) (317238637/10000000000) pt75.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1696019503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1106355477/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4665333189/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2651574713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (263276773/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (179345781/625000000) := imul_nn (263276773/1000000000) (179345781/625000000) hp4 hc4 (by norm_num)
  have hi4 : (362104877/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1719334329/10000000000) := imul_nn (362104877/2500000000) (1719334329/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3224911137/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1923534479/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (574300543/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (480196993/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2157415/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (11492996132685245547/512000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (471557/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7455/2048) (5563/131072) (by norm_num) hx5
  have hc5r : (-8985733267/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8571949161/10000000000) := cos_encl2 _ (7455/2048) (isub (-8985733267/10000000000) (-8571949161/10000000000) (imul_py (-8782796439/10000000000) (-8774885989/10000000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-50734207/2500000000) (50734207/2500000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-161069861/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404404449/10000000000) := sin_encl2 _ (7455/2048) (iadd (-161069861/312500000) (-4404404449/10000000000) (imul_py (-4781473279/10000000000) (-2388583361/5000000000) pt76.2 hd5.1 (by norm_num)) (imul_nx (-372762273/10000000000) (372762273/10000000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8985733267/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8571949161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-161069861/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404404449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1215096031/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-551141849/2500000000) := imul_px (-1215096031/5000000000) (-551141849/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-348490823/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-566370977/5000000000) := imul_px (-348490823/2500000000) (-566370977/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (31788763/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (821250781/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-122681103/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (394023009/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1849799/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (12794954369750871061/512000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (804859/131072) (817285/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12673/2048) (6213/131072) (by norm_num) hx6
  have hc6r : (9898481607/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999889233/5000000000) := cos_encl2 _ (12673/2048) (isub (9898481607/10000000000) (4999889233/5000000000) (imul_nn (9943538231/10000000000) (4977360921/5000000000) pt77.1 hd6.1 (by norm_num)) (imul_nx (-2816039/625000000) (2816039/625000000) pt77.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1422401077/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95519427/2000000000) := sin_encl2 _ (12673/2048) (iadd (-1422401077/10000000000) (-95519427/2000000000) (imul_py (-237633261/2500000000) (-59341573/625000000) pt77.2 hd6.1 (by norm_num)) (imul_px (-471868033/10000000000) (471868033/10000000000) pt77.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9898481607/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4999889233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1422401077/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-95519427/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2182746097/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1166038311/5000000000) := imul_nn (2182746097/10000000000) (1166038311/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-331722179/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-26329121/2500000000) := imul_px (-331722179/10000000000) (-26329121/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (744366293/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (496822273/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-115416877/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (341364767/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3248389/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (13895744374397320439/512000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1052341/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (527/256) (26955/524288) (by norm_num) hx7
  have hc7r : (-642621921/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113228629/5000000000) := cos_encl2 _ (527/256) (isub (-642621921/1250000000) (-2113228629/5000000000) (imul_py (-4686813423/10000000000) (-4680619203/10000000000) pt78.1 hd7.1 (by norm_num)) (imul_px (-90832389/2000000000) (90832389/2000000000) pt78.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581037069/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4537317127/5000000000) := sin_encl2 _ (527/256) (iadd (8581037069/10000000000) (4537317127/5000000000) (imul_nn (8821998251/10000000000) (552104567/625000000) pt78.2 hd7.1 (by norm_num)) (imul_nx (-120480591/5000000000) (120480591/5000000000) pt78.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-642621921/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113228629/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581037069/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4537317127/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-528900181/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-818322733/10000000000) := imul_px (-528900181/5000000000) (-818322733/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1661452437/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (58349527/312500000) := imul_nn (1661452437/10000000000) (58349527/312500000) hp7 hs7 (by norm_num)
  have hS7 : (191966481/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3156255451/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (271092013/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1274957199/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2902267/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (14849292049129032041/512000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057757/1048576) (4173155/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (4019/1024) (57699/1048576) (by norm_num) hx8
  have hc8r : (-7474750599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6687539243/10000000000) := cos_encl2 _ (4019/1024) (isub (-7474750599/10000000000) (-6687539243/10000000000) (imul_py (-7086509173/10000000000) (-7075780669/10000000000) pt79.1 hd8.1 (by norm_num)) (imul_nx (-194120713/5000000000) (194120713/5000000000) pt79.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3722767649/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2599597/3906250) := sin_encl2 _ (4019/1024) (iadd (-3722767649/5000000000) (-2599597/3906250) (imul_py (-3527796329/5000000000) (-88061387/125000000) pt79.2 hd8.1 (by norm_num)) (imul_nx (-4874283/125000000) (4874283/125000000) pt79.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7474750599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6687539243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3722767649/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2599597/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1379864323/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-144608501/1250000000) := imul_px (-1379864323/10000000000) (-144608501/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-34361777/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1151233609/10000000000) := imul_px (-34361777/250000000) (-1151233609/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (539800487/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1999387443/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-72525757/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1398680789/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1313855/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (3922595176687815761/128000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2889989/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (713/128) (30459/524288) (by norm_num) hx9
  have hc9r : (3586071153/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7944814599/10000000000) := cos_encl2 _ (713/128) (isub (3586071153/5000000000) (7944814599/10000000000) (imul_nn (377604767/500000000) (1512972313/2000000000) pt80.1 hd9.1 (by norm_num)) (imul_nx (-189976517/5000000000) (189976517/5000000000) pt80.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6979584741/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6089572509/10000000000) := sin_encl2 _ (713/128) (iadd (-6979584741/10000000000) (-6089572509/10000000000) (imul_py (-6540097057/10000000000) (-6529060193/10000000000) pt80.2 hd9.1 (by norm_num)) (imul_px (-109871921/2500000000) (109871921/2500000000) pt80.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3586071153/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7944814599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6979584741/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6089572509/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (8775997/78125000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1332790959/10000000000) := imul_nn (8775997/78125000) (1332790959/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1170867781/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-476885753/5000000000) := imul_px (-1170867781/10000000000) (-476885753/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1663128103/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1666089201/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1460970809/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (444909283/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1202097/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291785/8388608) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (1644276014906379851/51200000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (430281/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (389/512) (31945/524288) (by norm_num) hx10
  have hc10r : (1363371753/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (383481631/500000000) := cos_encl2 _ (389/512) (isub (1363371753/2000000000) (383481631/500000000) (imul_nn (7236516817/10000000000) (906246821/1250000000) pt81.1 hd10.1 (by norm_num)) (imul_px (-104914513/2500000000) (104914513/2500000000) pt81.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6432987713/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3664629103/5000000000) := sin_encl2 _ (389/512) (iadd (6432987713/10000000000) (3664629103/5000000000) (imul_nn (6874730491/10000000000) (1721878857/2500000000) pt81.2 hd10.1 (by norm_num)) (imul_px (-220871389/5000000000) (220871389/5000000000) pt81.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1363371753/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (383481631/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6432987713/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3664629103/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (976863559/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1181067989/10000000000) := imul_nn (976863559/10000000000) (1181067989/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (230463601/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1128652789/10000000000) := imul_nn (230463601/2500000000) (1128652789/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1319995831/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4513246391/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-107823281/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (196695259/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2218423/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2391051/16777216) := rpow_mid 11 (by norm_num) rp83 rp84 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (8561685071523238097/256000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126515/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4283/2048) (66381/1048576) (by norm_num) hx11
  have hc11r : (-5522465421/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-882812333/2000000000) := cos_encl2 _ (4283/2048) (isub (-5522465421/10000000000) (-882812333/2000000000) (imul_py (-2486623139/5000000000) (-620410101/1250000000) pt82.1 hd11.1 (by norm_num)) (imul_px (-549219143/10000000000) (549219143/10000000000) pt82.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1042928163/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8990480913/10000000000) := sin_encl2 _ (4283/2048) (iadd (1042928163/1250000000) (8990480913/10000000000) (imul_nn (8658260911/10000000000) (4337822653/5000000000) pt82.2 hd11.1 (by norm_num)) (imul_nx (-314835607/10000000000) (314835607/10000000000) pt82.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5522465421/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-882812333/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1042928163/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8990480913/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-393524661/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-116732787/2000000000) := imul_px (-393524661/5000000000) (-116732787/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (275809267/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1281303071/10000000000) := imul_nn (275809267/2500000000) (1281303071/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (92647117/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (491197807/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (564120663/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2854865143/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-736796711/10000000000) (-904757/31250000) hM hS11 (by norm_num)
  have e2 := imul_nn (7867940731/10000000000) (19984056001/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-4328771271/5000000000) (-1284060657/2000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-763199261/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (33258286477/10000000000) := iadd (-763199261/5000000000) (33258286477/10000000000) (iadd (356557201/500000000) (19839294881/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (25843479003/10000000000) (3438384649/625000000) hT hS11 (by norm_num)
  have f2 := imul_py (-107057443/2000000000) (-88143853/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (3033901937/2500000000) (14094333781/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (473491563/400000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (43413833851/10000000000) := isub (473491563/400000000) (43413833851/10000000000) (isub (3241452857/1250000000) (55549441599/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (27/32) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (91197489/10000000000) (36892937/2500000000) hM hr11 (by norm_num)
  have u2 := imul_nn (7693570217/5000000000) (8969121497/5000000000) hT hi11 (by norm_num)
  have hY := iadd (15478337923/10000000000) (9042907371/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2754672627/2500000000) (-8140515937/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-120122163/5000000000) (-172380791/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-10846309717/10000000000) (-7900271611/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-81/512) (-65/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-100433/512) (-1946531715393/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21792602539/2500000000) (77/8) hT h2s (by norm_num)
  have g1 := imul_nx (5680601803/500000000) (6175447231/400000000) hw hr11 (by norm_num)
  have g2 := imul_nn (9616962771/10000000000) (12332542059/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (123228998831/10000000000) (83359361417/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-303013989/400000000) (-254391123/500000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-125669054033/5000000000) (-42949718849/2000000000) hw hi11 (by norm_num)
  have hZI := isub (5179331113/250000000) (123125142803/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-1204469109/1250000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (836941817/312500000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4339229789/2500000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (50702521177/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_zero
  have hdI : (4339229789/2500000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (13/16) (27/32) (14) (2391051/16777216) (0) (4339229789/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (27/32) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-5/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2337039/4194304) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (2474882008185959487/256000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1793769/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6969/2048) (9705/524288) (by norm_num) hx2
  have hc2r : (-2427128887/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2402810413/2500000000) := cos_encl2 _ (6969/2048) (isub (-2427128887/2500000000) (-2402810413/2500000000) (imul_py (-4830353081/5000000000) (-4829525519/5000000000) pt73.1 hd2.1 (by norm_num)) (imul_nx (-23904693/5000000000) (23904693/5000000000) pt73.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1380804171/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2403510687/10000000000) := sin_encl2 _ (6969/2048) (iadd (-1380804171/5000000000) (-2403510687/10000000000) (imul_py (-2582780763/10000000000) (-1291169133/5000000000) pt73.2 hd2.1 (by norm_num)) (imul_nx (-178827579/10000000000) (178827579/10000000000) pt73.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2427128887/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2402810413/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1380804171/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2403510687/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-540952193/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1048113003/2000000000) := imul_px (-540952193/1000000000) (-1048113003/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1538750267/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-32763077/250000000) := imul_px (-1538750267/10000000000) (-32763077/250000000) hp2 hs2 (by norm_num)
  have hS2 : (459047807/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (951886997/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1538750267/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-32763077/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1659927/4194304) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (3922595176686159049/256000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2889989/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (713/256) (30459/1048576) (by norm_num) hx3
  have hc3r : (-4736410737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2316537403/2500000000) := cos_encl2 _ (713/256) (isub (-4736410737/5000000000) (-2316537403/2500000000) (imul_py (-9371462417/10000000000) (-9367508669/10000000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-101359057/10000000000) (101359057/10000000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215674389/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (940397593/2500000000) := sin_encl2 _ (713/256) (iadd (3215674389/10000000000) (940397593/2500000000) (imul_nn (3487896311/10000000000) (69787369/200000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-136110961/5000000000) (136110961/5000000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4736410737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2316537403/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215674389/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (940397593/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1874469773/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3543382571/10000000000) := imul_px (-1874469773/5000000000) (-3543382571/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1229676301/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (372169341/2500000000) := imul_nn (1229676301/10000000000) (372169341/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (210384631/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (608026207/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-154536983/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (44538571/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (4949764016375239539/256000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (508953/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1069/2048) (38375/1048576) (by norm_num) hx4
  have hc4r : (1696019503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1106355477/1250000000) := cos_encl2 _ (1069/2048) (isub (1696019503/2000000000) (1106355477/1250000000) (imul_nn (8662568149/10000000000) (4334186591/5000000000) pt75.1 hd4.1 (by norm_num)) (imul_px (-91235317/5000000000) (91235317/5000000000) pt75.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4665333189/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2651574713/5000000000) := sin_encl2 _ (1069/2048) (iadd (4665333189/10000000000) (2651574713/5000000000) (imul_nn (2491285913/5000000000) (4985910789/10000000000) pt75.2 hd4.1 (by norm_num)) (imul_px (-317238637/10000000000) (317238637/10000000000) pt75.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1696019503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1106355477/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4665333189/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2651574713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2521146983/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (686968467/2500000000) := imul_nn (2521146983/10000000000) (686968467/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (277402251/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (65857611/400000000) := imul_nn (277402251/2000000000) (65857611/400000000) hp4 hs4 (by norm_num)
  have hS4 : (3362685507/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1981963141/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1077937289/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1824594559/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4314835/16777216) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (11492996132685245547/512000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (471557/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7455/2048) (5563/131072) (by norm_num) hx5
  have hc5r : (-8985733267/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8571949161/10000000000) := cos_encl2 _ (7455/2048) (isub (-8985733267/10000000000) (-8571949161/10000000000) (imul_py (-8782796439/10000000000) (-8774885989/10000000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-50734207/2500000000) (50734207/2500000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-161069861/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404404449/10000000000) := sin_encl2 _ (7455/2048) (iadd (-161069861/312500000) (-4404404449/10000000000) (imul_py (-4781473279/10000000000) (-2388583361/5000000000) pt76.2 hd5.1 (by norm_num)) (imul_nx (-372762273/10000000000) (372762273/10000000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8985733267/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8571949161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-161069861/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404404449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2310988689/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2096431021/10000000000) := imul_px (-2310988689/10000000000) (-2096431021/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-662793993/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1077179757/10000000000) := imul_px (-662793993/5000000000) (-1077179757/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (525848409/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1867495261/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-247650697/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (373707401/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3699603/16777216) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (12794954369750871061/512000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (804859/131072) (817285/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12673/2048) (6213/131072) (by norm_num) hx6
  have hc6r : (9898481607/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999889233/5000000000) := cos_encl2 _ (12673/2048) (isub (9898481607/10000000000) (4999889233/5000000000) (imul_nn (9943538231/10000000000) (4977360921/5000000000) pt77.1 hd6.1 (by norm_num)) (imul_nx (-2816039/625000000) (2816039/625000000) pt77.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1422401077/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95519427/2000000000) := sin_encl2 _ (12673/2048) (iadd (-1422401077/10000000000) (-95519427/2000000000) (imul_py (-237633261/2500000000) (-59341573/625000000) pt77.2 hd6.1 (by norm_num)) (imul_px (-471868033/10000000000) (471868033/10000000000) pt77.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9898481607/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4999889233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1422401077/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-95519427/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (515971697/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (275635797/1250000000) := imul_nn (515971697/2500000000) (275635797/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-313658673/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-99581577/10000000000) := imul_px (-313658673/10000000000) (-99581577/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1557791803/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4072581637/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-56130937/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (25913329/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1624197/8388608) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (13895744374397320439/512000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1052341/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (527/256) (26955/524288) (by norm_num) hx7
  have hc7r : (-642621921/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113228629/5000000000) := cos_encl2 _ (527/256) (isub (-642621921/1250000000) (-2113228629/5000000000) (imul_py (-4686813423/10000000000) (-4680619203/10000000000) pt78.1 hd7.1 (by norm_num)) (imul_px (-90832389/2000000000) (90832389/2000000000) pt78.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581037069/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4537317127/5000000000) := sin_encl2 _ (527/256) (iadd (8581037069/10000000000) (4537317127/5000000000) (imul_nn (8821998251/10000000000) (552104567/625000000) pt78.2 hd7.1 (by norm_num)) (imul_nx (-120480591/5000000000) (120480591/5000000000) pt78.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-642621921/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113228629/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581037069/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4537317127/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-199078483/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-154008739/2000000000) := imul_px (-199078483/2000000000) (-154008739/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (156343081/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (439256243/2500000000) := imul_nn (156343081/1000000000) (439256243/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2120191191/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1651268971/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6263259/62500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2404858197/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (14849292049129032041/512000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057757/1048576) (4173155/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (4019/1024) (57699/1048576) (by norm_num) hx8
  have hc8r : (-7474750599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6687539243/10000000000) := cos_encl2 _ (4019/1024) (isub (-7474750599/10000000000) (-6687539243/10000000000) (imul_py (-7086509173/10000000000) (-7075780669/10000000000) pt79.1 hd8.1 (by norm_num)) (imul_nx (-194120713/5000000000) (194120713/5000000000) pt79.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3722767649/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2599597/3906250) := sin_encl2 _ (4019/1024) (iadd (-3722767649/5000000000) (-2599597/3906250) (imul_py (-3527796329/5000000000) (-88061387/125000000) pt79.2 hd8.1 (by norm_num)) (imul_nx (-4874283/125000000) (4874283/125000000) pt79.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7474750599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6687539243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3722767649/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2599597/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-646524411/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-542041057/5000000000) := imul_px (-646524411/5000000000) (-542041057/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1287994899/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1078802211/10000000000) := imul_px (-1287994899/10000000000) (-1078802211/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (827142369/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (554613957/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-285873459/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (663027993/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2627715/16777216) := rpow_mid 9 (by norm_num) rp71 rp72 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (3922595176687815761/128000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2889989/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (713/128) (30459/524288) (by norm_num) hx9
  have hc9r : (3586071153/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7944814599/10000000000) := cos_encl2 _ (713/128) (isub (3586071153/5000000000) (7944814599/10000000000) (imul_nn (377604767/500000000) (1512972313/2000000000) pt80.1 hd9.1 (by norm_num)) (imul_nx (-189976517/5000000000) (189976517/5000000000) pt80.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6979584741/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6089572509/10000000000) := sin_encl2 _ (713/128) (iadd (-6979584741/10000000000) (-6089572509/10000000000) (imul_py (-6540097057/10000000000) (-6529060193/10000000000) pt80.2 hd9.1 (by norm_num)) (imul_px (-109871921/2500000000) (109871921/2500000000) pt80.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3586071153/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7944814599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6979584741/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6089572509/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (52439219/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (622174397/5000000000) := imul_nn (52439219/500000000) (622174397/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-218634123/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-178095979/2000000000) := imul_px (-218634123/2000000000) (-178095979/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1875926749/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1731402311/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-689522037/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (435576091/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-541063223/10000000000) (-234490843/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-4826654259/2500000000) (3049032637/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (471952971/500000000) (5599569573/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-10408620839/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (17062713577/10000000000) := iadd (-10408620839/10000000000) (17062713577/10000000000) (iadd (-19847680259/10000000000) (5863574431/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (26164048661/10000000000) (12119816177/2500000000) hT hS9 (by norm_num)
  have f2 := imul_nx (-13611753/2000000000) (215475637/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-1967707107/2000000000) (-1602863811/2000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (33962892079/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (912279047/156250000) := isub (33962892079/10000000000) (912279047/156250000) (isub (810892907/312500000) (48547323473/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (27/32) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (11/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-388859/20000000) (-131098047/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-1530438861/1000000000) (-12419759629/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-1549881811/1000000000) (-3137714419/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (14627674331/10000000000) (4355220779/2500000000) hT hr9 (by norm_num)
  have v2 := imul_nx (55654993/5000000000) (170807909/10000000000) hM hi9 (by norm_num)
  have hYI := isub (7228433211/5000000000) (1730957313/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/256) (-27/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-50211/256) (-1946316871643/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (95887451171/10000000000) (21/2) hT h2s (by norm_num)
  have g1 := imul_py (-61015622359/2500000000) (-4082533467/200000000) hw hr9 (by norm_num)
  have g2 := imul_px (-5739145729/5000000000) (-1707716949/2000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-127770390447/5000000000) (-42533051619/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5028263051/5000000000) (13065662337/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (173315604349/10000000000) (214410897461/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-204354371359/10000000000) (-40062485503/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-6499310343/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (356921873/156250000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1463495963/625000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (24836815019/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_zero
  have hdI : (1463495963/625000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (27/32) (7/8) (14) (2627715/16777216) (0) (1463495963/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (15/16)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (8760001/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp86 rp87 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (122340477368665971/12800000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433351/1048576) (3510393/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6781/2048) (38521/1048576) (by norm_num) hx2
  have hc2r : (-9918739117/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61176177/62500000) := cos_encl2 _ (6781/2048) (isub (-9918739117/10000000000) (-61176177/62500000) (imul_py (-394271573/400000000) (-19238551/19531250) pt85.1 hd2.1 (by norm_num)) (imul_nx (-1935931/312500000) (1935931/312500000) pt85.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2048432447/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323086883/10000000000) := sin_encl2 _ (6781/2048) (iadd (-2048432447/10000000000) (-1323086883/10000000000) (imul_py (-84316431/500000000) (-168519071/1000000000) pt85.2 hd2.1 (by norm_num)) (imul_nx (-362103827/10000000000) (362103827/10000000000) pt85.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9918739117/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-61176177/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2048432447/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323086883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-54082321/100000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-319423301/625000000) := imul_px (-54082321/100000000) (-319423301/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-111691597/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-345416141/5000000000) := imul_px (-111691597/1000000000) (-345416141/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (45917679/100000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (305576699/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-111691597/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-345416141/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2994943/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp89 rp90 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (193905068949756917/12800000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2829885/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (169/64) (60989/1048576) (by norm_num) hx3
  have hc3r : (-2262631871/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1695400137/2000000000) := cos_encl2 _ (169/64) (isub (-2262631871/2500000000) (-1695400137/2000000000) (imul_py (-8771182333/10000000000) (-2189086459/2500000000) pt88.1 hd3.1 (by norm_num)) (imul_px (-279345151/10000000000) (279345151/10000000000) pt88.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1071114329/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5312909017/10000000000) := sin_encl2 _ (169/64) (iadd (1071114329/2500000000) (5312909017/10000000000) (imul_nn (4794621233/10000000000) (48027451/100000000) pt88.2 hd3.1 (by norm_num)) (imul_nx (-510163917/10000000000) (510163917/10000000000) pt88.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2262631871/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1695400137/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1071114329/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5312909017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1730465603/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-15132507/50000000) := imul_px (-1730465603/5000000000) (-15132507/50000000) hp3 hc3 (by norm_num)
  have hi3 : (152965849/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2031661983/10000000000) := imul_nn (152965849/1000000000) (2031661983/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (565418347/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (232840723/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10318563/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1340829701/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2286959/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp92 rp93 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (244680954737496087/12800000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (432611/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (695/2048) (76771/1048576) (by norm_num) hx4
  have hc4r : (1145088091/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9673410209/10000000000) := cos_encl2 _ (695/2048) (isub (1145088091/1250000000) (9673410209/10000000000) (imul_nn (9404420811/10000000000) (4714847063/5000000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-243716083/10000000000) (243716083/10000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2629481467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2009592257/5000000000) := sin_encl2 _ (695/2048) (iadd (2629481467/10000000000) (2009592257/5000000000) (imul_nn (33198721/100000000) (3328793881/10000000000) pt91.2 hd4.1 (by norm_num)) (imul_px (-690390633/10000000000) (690390633/10000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1145088091/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9673410209/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2629481467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2009592257/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2497453227/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (28759237/100000000) := imul_nn (2497453227/10000000000) (28759237/100000000) hp4 hc4 (by norm_num)
  have hi4 : (358433503/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (597455693/5000000000) := imul_nn (358433503/5000000000) (597455693/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3628289921/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1184662371/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (564804763/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2535741087/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (927631/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp95 rp96 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (568131583088907951/25600000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505007/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1755/512) (89233/1048576) (by norm_num) hx5
  have hc5r : (-1966719057/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329617019/2500000000) := cos_encl2 _ (1755/512) (isub (-1966719057/2000000000) (-2329617019/2500000000) (imul_py (-4796700119/5000000000) (-9558663123/10000000000) pt94.1 hd5.1 (by norm_num)) (imul_nx (-240195047/10000000000) (240195047/10000000000) pt94.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1819460111/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1995918253/10000000000) := sin_encl2 _ (1755/512) (iadd (-1819460111/5000000000) (-1995918253/10000000000) (imul_py (-2822529341/10000000000) (-1406154567/5000000000) pt94.2 hd5.1 (by norm_num)) (imul_nx (-816390881/10000000000) (816390881/10000000000) pt94.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1966719057/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2329617019/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1819460111/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1995918253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2404993187/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1030457003/5000000000) := imul_px (-2404993187/10000000000) (-1030457003/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-88996731/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-27589137/625000000) := imul_px (-88996731/1000000000) (-27589137/625000000) hp5 hs5 (by norm_num)
  have hS5 : (611648367/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1338867739/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (29955277/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (418862979/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3127539/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp98 rp99 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (632491092637173713/25600000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6339895/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12189/2048) (99127/1048576) (by norm_num) hx6
  have hc6r : (9105521949/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4881583803/5000000000) := cos_encl2 _ (12189/2048) (isub (9105521949/10000000000) (4881583803/5000000000) (imul_nn (1882643853/2000000000) (945547029/1000000000) pt97.1 hd6.1 (by norm_num)) (imul_nx (-76924329/2500000000) (76924329/2500000000) pt97.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4148726777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1173219663/5000000000) := sin_encl2 _ (12189/2048) (iadd (-4148726777/10000000000) (-1173219663/5000000000) (imul_py (-813713771/2500000000) (-3240311019/10000000000) pt97.2 hd6.1 (by norm_num)) (imul_px (-893871693/10000000000) (893871693/10000000000) pt97.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9105521949/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4881583803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4148726777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1173219663/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1697413623/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (508919/2500000) := imul_nn (1697413623/10000000000) (508919/2500000) hp6 hc6 (by norm_num)
  have hi6 : (-43251657/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-109353371/2500000000) := imul_px (-43251657/500000000) (-109353371/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2920710357/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2356705739/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-156347731/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1656901411/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (676675/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp101 rp102 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (686906282616195787/25600000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1997495/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3691/2048) (107703/1048576) (by norm_num) hx7
  have hc7r : (-658727171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-641020623/5000000000) := cos_encl2 _ (3691/2048) (isub (-658727171/2000000000) (-641020623/5000000000) (imul_py (-2293888729/10000000000) (-570447093/2500000000) pt100.1 hd7.1 (by norm_num)) (imul_px (-499873563/5000000000) (499873563/5000000000) pt100.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1889278247/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (155765033/156250000) := sin_encl2 _ (3691/2048) (iadd (1889278247/2000000000) (155765033/156250000) (imul_nn (968200477/1000000000) (9733348577/10000000000) pt100.2 hd7.1 (by norm_num)) (imul_nx (-47122707/2000000000) (47122707/2000000000) pt100.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-658727171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-641020623/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1889278247/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (155765033/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-60008833/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-206834139/10000000000) := imul_px (-60008833/1000000000) (-206834139/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (152400417/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1816308203/10000000000) := imul_nn (152400417/1000000000) (1816308203/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2320622027/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4506577339/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (449306623/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1736604807/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1194105/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 8 (by norm_num) rp104 rp105 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (734042864212652053/25600000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1856321/524288) (1971391/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1869/512) (57535/524288) (by norm_num) hx8
  have hc8r : (-926787749/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8146149749/10000000000) := cos_encl2 _ (1869/512) (isub (-926787749/1000000000) (-8146149749/10000000000) (imul_py (-8733306801/10000000000) (-4340360219/5000000000) pt103.1 hd8.1 (by norm_num)) (imul_nx (-534570689/10000000000) (534570689/10000000000) pt103.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2914832657/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3883559591/10000000000) := sin_encl2 _ (1869/512) (iadd (-2914832657/5000000000) (-3883559591/10000000000) (imul_py (-4871278307/10000000000) (-2420973299/5000000000) pt103.2 hd8.1 (by norm_num)) (imul_nx (-958387007/10000000000) (958387007/10000000000) pt103.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-926787749/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8146149749/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2914832657/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3883559591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-300474011/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1159591453/10000000000) := imul_px (-300474011/2000000000) (-1159591453/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-945018383/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-552818527/10000000000) := imul_px (-945018383/10000000000) (-552818527/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (204562993/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1673492943/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-46405137/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2920391087/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1069269/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1226671/8388608) := rpow_mid 9 (by norm_num) rp107 rp108 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (193905068949838813/6400000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5415741/1048576) (5658819/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10815/2048) (121539/1048576) (by norm_num) hx9
  have hc9r : (136550121/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6359465771/10000000000) := cos_encl2 _ (10815/2048) (isub (136550121/312500000) (6359465771/10000000000) (imul_nn (213858249/400000000) (2691306709/5000000000) pt106.1 hd9.1 (by norm_num)) (imul_nx (-976852353/10000000000) (976852353/10000000000) pt106.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-282864723/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7747275711/10000000000) := sin_encl2 _ (10815/2048) (iadd (-282864723/312500000) (-7747275711/10000000000) (imul_py (-8427779827/10000000000) (-418558351/500000000) pt106.2 hd9.1 (by norm_num)) (imul_px (-623891309/10000000000) (623891309/10000000000) pt106.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (136550121/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6359465771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-282864723/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7747275711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (556979413/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (929948359/10000000000) := imul_nn (556979413/10000000000) (929948359/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-661815553/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-493760213/5000000000) := imul_px (-661815553/5000000000) (-493760213/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (275046277/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (855386849/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1370036243/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1932870661/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (242175/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (69915/524288) := rpow_mid 10 (by norm_num) rp110 rp111 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (81281253782656783/2560000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350811/1048576) (605605/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (467/1024) (127397/1048576) (by norm_num) hx10
  have hc10r : (8376631441/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9513046887/10000000000) := cos_encl2 _ (467/1024) (isub (8376631441/10000000000) (9513046887/10000000000) (imul_nn (1782341599/2000000000) (8977970333/10000000000) pt109.1 hd10.1 (by norm_num)) (imul_px (-267538277/5000000000) (267538277/5000000000) pt109.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1640404593/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2747437631/5000000000) := sin_encl2 _ (467/1024) (iadd (1640404593/5000000000) (2747437631/5000000000) (imul_nn (4371589909/10000000000) (4404094539/10000000000) pt109.2 hd10.1 (by norm_num)) (imul_px (-1090780723/10000000000) (1090780723/10000000000) pt109.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8376631441/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9513046887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1640404593/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2747437631/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (96731697/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1268586489/10000000000) := imul_nn (96731697/1000000000) (1268586489/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (37886141/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (732754143/10000000000) := imul_nn (37886141/1000000000) (732754143/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (468509671/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2772760367/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-991174833/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (666406201/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-173297523/2500000000) (-18301159/1250000000) hM hS10 (by norm_num)
  have e2 := imul_px (-3442977423/2500000000) (1851880357/500000000) hT hI10 (by norm_num)
  have e3 := icmul (96731697/100000000) (1268586489/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-1197982521/2500000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (24788531379/5000000000) := iadd (-1197982521/2500000000) (24788531379/5000000000) (iadd (-1808137473/1250000000) (9222799467/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8075386419/2500000000) (77052411137/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (-333203101/10000000000) (24779371/2000000000) hM hI10 (by norm_num)
  have f3 := icmul (37886141/100000000) (732754143/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (24850107391/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (36798500069/5000000000) := isub (24850107391/10000000000) (36798500069/5000000000) (isub (32177648821/10000000000) (38692807119/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (15/16) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-619427/39062500) (-6045731/1000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (5224143661/10000000000) (10181275339/10000000000) hT hi10 (by norm_num)
  have hY := iadd (5065570349/10000000000) (10120818029/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3334598539/2500000000) (3525282923/2000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-22898567/2500000000) (-11839419/5000000000) hM hi10 (by norm_num)
  have hYI := isub (6681036497/5000000000) (17718008883/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/128) (-7/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1931751861573/10000000000) (-1901929321289/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5295/512) (60788574219/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-24505943117/1000000000) (-91988425411/5000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (783621549/2000000000) (4454307961/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-9645652937/400000000) (-1750682349/100000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10003795617/10000000000) (3855778197/2500000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-70774958991/5000000000) (-36028381219/5000000000) hw hi10 (by norm_num)
  have hZI := isub (16412111611/2000000000) (15697303077/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-741365633/625000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (45585375627/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4168735233/2500000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (68224072231/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_zero
  have hdI : (4168735233/2500000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (7/8) (15/16) (3557/256) (69915/524288) (0) (4168735233/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (15/16) ≤ σ) (h2 : σ ≤ (1)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-1/16) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4380003/8388608) := rpow_mid 2 (by norm_num) rp112 rp113 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (122340477368665971/12800000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433351/1048576) (3510393/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6781/2048) (38521/1048576) (by norm_num) hx2
  have hc2r : (-9918739117/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61176177/62500000) := cos_encl2 _ (6781/2048) (isub (-9918739117/10000000000) (-61176177/62500000) (imul_py (-394271573/400000000) (-19238551/19531250) pt85.1 hd2.1 (by norm_num)) (imul_nx (-1935931/312500000) (1935931/312500000) pt85.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2048432447/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323086883/10000000000) := sin_encl2 _ (6781/2048) (iadd (-2048432447/10000000000) (-1323086883/10000000000) (imul_py (-84316431/500000000) (-168519071/1000000000) pt85.2 hd2.1 (by norm_num)) (imul_nx (-362103827/10000000000) (362103827/10000000000) pt85.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9918739117/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-61176177/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2048432447/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323086883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2589470571/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4894092993/10000000000) := imul_px (-2589470571/5000000000) (-4894092993/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1069562467/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-661543283/10000000000) := imul_px (-1069562467/10000000000) (-661543283/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2410529429/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5105907007/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1069562467/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-661543283/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (5989891/16777216) := rpow_mid 3 (by norm_num) rp114 rp115 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (193905068949756917/12800000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2829885/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (169/64) (60989/1048576) (by norm_num) hx3
  have hc3r : (-2262631871/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1695400137/2000000000) := cos_encl2 _ (169/64) (isub (-2262631871/2500000000) (-1695400137/2000000000) (imul_py (-8771182333/10000000000) (-2189086459/2500000000) pt88.1 hd3.1 (by norm_num)) (imul_px (-279345151/10000000000) (279345151/10000000000) pt88.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1071114329/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5312909017/10000000000) := sin_encl2 _ (169/64) (iadd (1071114329/2500000000) (5312909017/10000000000) (imul_nn (4794621233/10000000000) (48027451/100000000) pt88.2 hd3.1 (by norm_num)) (imul_nx (-510163917/10000000000) (510163917/10000000000) pt88.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2262631871/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1695400137/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1071114329/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5312909017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-10097711/31250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-706416429/2500000000) := imul_px (-10097711/31250000) (-706416429/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (714075921/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1896843071/10000000000) := imul_nn (714075921/5000000000) (1896843071/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (794895669/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2280241291/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (573743/16000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (308824947/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 4 (by norm_num) rp116 rp117 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (244680954737496087/12800000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (432611/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (695/2048) (76771/1048576) (by norm_num) hx4
  have hc4r : (1145088091/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9673410209/10000000000) := cos_encl2 _ (695/2048) (isub (1145088091/1250000000) (9673410209/10000000000) (imul_nn (9404420811/10000000000) (4714847063/5000000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-243716083/10000000000) (243716083/10000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2629481467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2009592257/5000000000) := sin_encl2 _ (695/2048) (iadd (2629481467/10000000000) (2009592257/5000000000) (imul_nn (33198721/100000000) (3328793881/10000000000) pt91.2 hd4.1 (by norm_num)) (imul_px (-690390633/10000000000) (690390633/10000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1145088091/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9673410209/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2629481467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2009592257/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2290175089/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (41206771/156250000) := imul_nn (2290175089/10000000000) (41206771/156250000) hp4 hc4 (by norm_num)
  have hi4 : (657370053/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1095738441/10000000000) := imul_nn (657370053/10000000000) (1095738441/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3879966427/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (983494927/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (253989857/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2331038229/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3710529/16777216) := rpow_mid 5 (by norm_num) rp118 rp119 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (568131583088907951/25600000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505007/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1755/512) (89233/1048576) (by norm_num) hx5
  have hc5r : (-1966719057/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329617019/2500000000) := cos_encl2 _ (1755/512) (isub (-1966719057/2000000000) (-2329617019/2500000000) (imul_py (-4796700119/5000000000) (-9558663123/10000000000) pt94.1 hd5.1 (by norm_num)) (imul_nx (-240195047/10000000000) (240195047/10000000000) pt94.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1819460111/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1995918253/10000000000) := sin_encl2 _ (1755/512) (iadd (-1819460111/5000000000) (-1995918253/10000000000) (imul_py (-2822529341/10000000000) (-1406154567/5000000000) pt94.2 hd5.1 (by norm_num)) (imul_nx (-816390881/10000000000) (816390881/10000000000) pt94.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1966719057/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2329617019/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1819460111/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1995918253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2174844771/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1863692393/10000000000) := imul_px (-2174844771/10000000000) (-1863692393/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-804800929/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-99795847/2500000000) := imul_px (-804800929/10000000000) (-99795847/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (213140207/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1526891121/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (211158499/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1931854841/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (390943/2097152) := rpow_mid 6 (by norm_num) rp120 rp121 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (632491092637173713/25600000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6339895/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12189/2048) (99127/1048576) (by norm_num) hx6
  have hc6r : (9105521949/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4881583803/5000000000) := cos_encl2 _ (12189/2048) (isub (9105521949/10000000000) (4881583803/5000000000) (imul_nn (1882643853/2000000000) (945547029/1000000000) pt97.1 hd6.1 (by norm_num)) (imul_nx (-76924329/2500000000) (76924329/2500000000) pt97.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4148726777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1173219663/5000000000) := sin_encl2 _ (12189/2048) (iadd (-4148726777/10000000000) (-1173219663/5000000000) (imul_py (-813713771/2500000000) (-3240311019/10000000000) pt97.2 hd6.1 (by norm_num)) (imul_px (-893871693/10000000000) (893871693/10000000000) pt97.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9105521949/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4881583803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4148726777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1173219663/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (189698193/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1820012109/10000000000) := imul_nn (189698193/1250000000) (1820012109/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-77338967/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-24442053/625000000) := imul_px (-77338967/1000000000) (-24442053/625000000) hp6 hs6 (by norm_num)
  have hS6 : (125887/390625) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4873794351/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-562231171/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1540781993/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2706705/16777216) := rpow_mid 7 (by norm_num) rp122 rp123 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (686906282616195787/25600000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1997495/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3691/2048) (107703/1048576) (by norm_num) hx7
  have hc7r : (-658727171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-641020623/5000000000) := cos_encl2 _ (3691/2048) (isub (-658727171/2000000000) (-641020623/5000000000) (imul_py (-2293888729/10000000000) (-570447093/2500000000) pt100.1 hd7.1 (by norm_num)) (imul_px (-499873563/5000000000) (499873563/5000000000) pt100.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1889278247/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (155765033/156250000) := sin_encl2 _ (3691/2048) (iadd (1889278247/2000000000) (155765033/156250000) (imul_nn (968200477/1000000000) (9733348577/10000000000) pt100.2 hd7.1 (by norm_num)) (imul_nx (-47122707/2000000000) (47122707/2000000000) pt100.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-658727171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-641020623/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1889278247/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (155765033/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-265684743/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-36629717/2000000000) := imul_px (-265684743/5000000000) (-36629717/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (269896651/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (160831449/1000000000) := imul_nn (269896651/2000000000) (160831449/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1345668857/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2345322883/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (196813021/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3149096483/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-293165361/10000000000) (0) hM hS7 (by norm_num)
  have e2 := imul_nn (10855468189/10000000000) (43755219493/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-1859793201/5000000000) (-256408019/2000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3421358213/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (21236589699/5000000000) := iadd (3421358213/5000000000) (21236589699/5000000000) (iadd (2640575707/2500000000) (43755219493/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18555511973/5000000000) (65174324179/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-196818531/10000000000) (0) hM hI7 (by norm_num)
  have f3 := icmul (1889276557/2000000000) (1125820143/1000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (6463205629/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (2236990397/400000000) := isub (6463205629/2500000000) (2236990397/400000000) (isub (18555511973/5000000000) (6537114271/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (15/16) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (7/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (33210593/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (3721621789/2000000000) (11173387971/5000000000) hT hi7 (by norm_num)
  have hY := iadd (3721621789/2000000000) (4475997307/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7383129929/10000000000) (-505089457/2000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-12564957/1250000000) (0) hM hi7 (by norm_num)
  have hYI := isub (-7383129929/10000000000) (-2424927629/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/16) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1931204986573/10000000000) (-1901382446289/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12355/1024) (3557/256) hT h2s (by norm_num)
  have g1 := imul_nx (17411775229/5000000000) (25654585027/2500000000) hw hr7 (by norm_num)
  have g2 := imul_nn (16282095327/10000000000) (11173387971/5000000000) hwi hi7 (by norm_num)
  have hZ := iadd (10221129157/2000000000) (2499302321/200000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7383129929/10000000000) (-1104883187/5000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-310598496307/10000000000) (-256588377261/10000000000) hw hi7 (by norm_num)
  have hZI := isub (62301311833/2500000000) (308388729933/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-3738876297/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (34656804879/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3754001933/1250000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (31643809647/5000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_zero
  have hdI : (3754001933/1250000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (15/16) (1) (3557/256) (2706705/16777216) (0) (3754001933/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (15/16)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (8760001/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp86 rp87 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (1232762260624206399/128000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1774533/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3447/1024) (9669/524288) (by norm_num) hx2
  have hc2r : (-2447467247/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706057153/10000000000) := cos_encl2 _ (3447/1024) (isub (-2447467247/2500000000) (-9706057153/10000000000) (imul_py (-4874395997/5000000000) (-9747134147/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_nx (-20538497/5000000000) (20538497/5000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-601782809/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023587507/5000000000) := sin_encl2 _ (3447/1024) (iadd (-601782809/2500000000) (-1023587507/5000000000) (imul_py (-2227342513/10000000000) (-2226963737/10000000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-179788723/10000000000) (179788723/10000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447467247/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706057153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-601782809/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1023587507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1334491287/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1266972279/2500000000) := imul_px (-1334491287/2500000000) (-1266972279/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-328124479/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-133613163/1250000000) := imul_px (-328124479/2500000000) (-133613163/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1165508713/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1233027721/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-328124479/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-133613163/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2994943/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp89 rp90 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (1953881955394576073/128000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (722665/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2793/1024) (7657/262144) (by norm_num) hx3
  have hc3r : (-4636245103/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1806710853/2000000000) := cos_encl2 _ (2793/1024) (isub (-4636245103/5000000000) (-1806710853/2000000000) (imul_py (-2288743733/2500000000) (-9151069539/10000000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-58757637/5000000000) (58757637/5000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (187705579/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (171625827/400000000) := sin_encl2 _ (2793/1024) (iadd (187705579/500000000) (171625827/400000000) (imul_nn (4021520497/10000000000) (2011618379/5000000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-267408917/10000000000) (267408917/10000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4636245103/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1806710853/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (187705579/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (171625827/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3545809983/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3225204957/10000000000) := imul_px (-3545809983/10000000000) (-3225204957/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1340311789/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (102546713/625000000) := imul_nn (1340311789/10000000000) (102546713/625000000) hp3 hs3 (by norm_num)
  have hS3 : (1116224869/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1706905927/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (27813873/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (71480263/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2286959/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp92 rp93 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (2465524521250066803/128000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216005/524288) (254523/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (919/2048) (19259/524288) (by norm_num) hx4
  have hc4r : (8844548363/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9169344361/10000000000) := cos_encl2 _ (919/2048) (isub (8844548363/10000000000) (9169344361/10000000000) (imul_nn (4501953467/5000000000) (900998579/1000000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-159358571/10000000000) (159358571/10000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (400432401/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4669189843/10000000000) := sin_encl2 _ (919/2048) (iadd (400432401/1000000000) (4669189843/10000000000) (imul_nn (4335293471/10000000000) (2169110191/5000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-330969461/10000000000) (330969461/10000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8844548363/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9169344361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (400432401/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4669189843/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1205630271/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1363031971/5000000000) := imul_nn (1205630271/5000000000) (1363031971/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1091685871/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1388159237/10000000000) := imul_nn (1091685871/10000000000) (1388159237/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3527485411/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4432969869/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (34984367/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1960001341/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (927631/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp95 rp96 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (5724770654524775019/256000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3683275/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7281/2048) (44597/1048576) (by norm_num) hx5
  have hc5r : (-9327795839/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89776557/100000000) := cos_encl2 _ (7281/2048) (isub (-9327795839/10000000000) (-89776557/100000000) (imul_py (-1831373341/2000000000) (-4574292417/5000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-85464567/5000000000) (85464567/5000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2204190027/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1812921757/5000000000) := sin_encl2 _ (7281/2048) (iadd (-2204190027/5000000000) (-1812921757/5000000000) (imul_py (-251183077/625000000) (-31369487/78125000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-194725411/5000000000) (194725411/5000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9327795839/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-89776557/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2204190027/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1812921757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-228129029/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1985538419/10000000000) := imul_px (-228129029/1000000000) (-1985538419/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-53907669/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-40095387/500000000) := imul_px (-53907669/500000000) (-40095387/500000000) hp5 hs5 (by norm_num)
  have hS5 : (1246195121/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (48948629/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (10336591/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1158093601/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3127539/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp98 rp99 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (6373288432040869397/256000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339617/1048576) (6438879/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12479/2048) (49631/1048576) (by norm_num) hx6
  have hc6r : (9719831731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (198190829/200000000) := cos_encl2 _ (12479/2048) (isub (9719831731/10000000000) (198190829/200000000) (imul_nn (2452296637/2500000000) (9820186633/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-89354817/10000000000) (89354817/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-588161447/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-355229177/2500000000) := sin_encl2 _ (12479/2048) (iadd (-588161447/2500000000) (-355229177/2500000000) (imul_py (-94391929/500000000) (-471430979/2500000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-58100901/1250000000) (58100901/1250000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9719831731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (198190829/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-588161447/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-355229177/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (113245669/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2066195779/10000000000) := imul_nn (113245669/625000000) (2066195779/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-245270017/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-264881397/10000000000) := imul_px (-245270017/5000000000) (-264881397/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (122325033/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4513627229/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-44919367/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (223303051/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (676675/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp101 rp102 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (6921602400186426103/256000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1997243/1048576) (2104901/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2003/1024) (53829/1048576) (by norm_num) hx7
  have hc7r : (-2116855489/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3277308731/10000000000) := cos_encl2 _ (2003/1024) (isub (-2116855489/5000000000) (-3277308731/10000000000) (imul_py (-1878992863/5000000000) (-3753033983/10000000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-118931313/2500000000) (118931313/2500000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4530942753/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9459931177/10000000000) := sin_encl2 _ (2003/1024) (iadd (4530942753/5000000000) (9459931177/10000000000) (imul_nn (4627401481/5000000000) (9267013721/10000000000) pt45.2 hd7.1 (by norm_num)) (imul_nx (-12057341/625000000) (12057341/625000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2116855489/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3277308731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4530942753/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9459931177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-771366557/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-264367209/5000000000) := imul_px (-771366557/10000000000) (-264367209/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1461971133/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (10772279/62500000) := imul_nn (1461971133/10000000000) (10772279/62500000) hp7 hs7 (by norm_num)
  have hS7 : (571689817/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3984892811/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1012777463/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (654194211/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1194105/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 8 (by norm_num) rp104 rp105 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (7396573563751850857/256000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942745/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7813/2048) (57511/1048576) (by norm_num) hx8
  have hc8r : (-81594059/100000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1865897759/2500000000) := cos_encl2 _ (7813/2048) (isub (-81594059/100000000) (-1865897759/2500000000) (imul_py (-977172183/1250000000) (-487851217/625000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-85507109/2500000000) (85507109/2500000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3332415553/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-289896791/500000000) := sin_encl2 _ (7813/2048) (iadd (-3332415553/5000000000) (-289896791/500000000) (imul_py (-1559018313/2500000000) (-3113346837/5000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-214378927/5000000000) (214378927/5000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-81594059/100000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1865897759/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3332415553/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-289896791/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-52907247/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1062430307/10000000000) := imul_px (-52907247/400000000) (-1062430307/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1080403003/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-825326937/10000000000) := imul_px (-1080403003/10000000000) (-825326937/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (964078093/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (365307813/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-3381277/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1791449907/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-365307813/10000000000) (-376593/62500000) hM hS8 (by norm_num)
  have e2 := imul_px (-94319137/1000000000) (24985827707/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-52907247/50000000) (-1062430307/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-11889948583/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (16426130371/10000000000) := iadd (-11889948583/10000000000) (16426130371/10000000000) (iadd (-1308499183/10000000000) (24925572827/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1339541319/1000000000) (40760360823/10000000000) hT hS8 (by norm_num)
  have f2 := imul_nx (-223931239/10000000000) (8453193/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (-1080403003/1250000000) (-825326937/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (19989575493/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (24813758043/5000000000) := isub (19989575493/10000000000) (24813758043/5000000000) (isub (13386959997/10000000000) (20492146031/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (15/16) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (33200947/5000000000) (165335147/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-3013733533/2000000000) (-11467530917/10000000000) hT hi8 (by norm_num)
  have hY := iadd (-15002265771/10000000000) (-1130219577/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3689557137/2000000000) (-14761971101/10000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (51582933/10000000000) (16881297/1250000000) hM hi8 (by norm_num)
  have hYI := isub (-18582836061/10000000000) (-7406777017/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/128) (-7/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-243304257393/1250000000) (-482781715393/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (10671/1024) (122038574219/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (205168770439/10000000000) (257451168841/10000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-13185084207/10000000000) (-2150162047/2500000000) hwi hi8 (by norm_num)
  have hZ := iadd (23997960779/1250000000) (248850520653/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-645672499/400000000) (-5535739163/5000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (159381101761/10000000000) (42058664053/2000000000) hw hi8 (by norm_num)
  have hZI := isub (-11321756637/500000000) (-170452580087/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-2119510317/5000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (26519456181/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2503765321/1000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (7142923301/1250000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_zero
  have hdI : (2503765321/1000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (7/8) (15/16) (7141/512) (339959/2097152) (0) (2503765321/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (15/16)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (8760001/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp86 rp87 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (2474882008185959487/256000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1793769/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6969/2048) (9705/524288) (by norm_num) hx2
  have hc2r : (-2427128887/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2402810413/2500000000) := cos_encl2 _ (6969/2048) (isub (-2427128887/2500000000) (-2402810413/2500000000) (imul_py (-4830353081/5000000000) (-4829525519/5000000000) pt73.1 hd2.1 (by norm_num)) (imul_nx (-23904693/5000000000) (23904693/5000000000) pt73.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1380804171/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2403510687/10000000000) := sin_encl2 _ (6969/2048) (iadd (-1380804171/5000000000) (-2403510687/10000000000) (imul_py (-2582780763/10000000000) (-1291169133/5000000000) pt73.2 hd2.1 (by norm_num)) (imul_nx (-178827579/10000000000) (178827579/10000000000) pt73.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2427128887/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2402810413/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1380804171/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2403510687/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-264680343/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2509191229/5000000000) := imul_px (-264680343/500000000) (-2509191229/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-752888987/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1254961253/10000000000) := imul_px (-752888987/5000000000) (-1254961253/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (235319657/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2490808771/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-752888987/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1254961253/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2994943/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp89 rp90 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (3922595176686159049/256000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2889989/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (713/256) (30459/1048576) (by norm_num) hx3
  have hc3r : (-4736410737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2316537403/2500000000) := cos_encl2 _ (713/256) (isub (-4736410737/5000000000) (-2316537403/2500000000) (imul_py (-9371462417/10000000000) (-9367508669/10000000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-101359057/10000000000) (101359057/10000000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215674389/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (940397593/2500000000) := sin_encl2 _ (713/256) (iadd (3215674389/10000000000) (940397593/2500000000) (imul_nn (3487896311/10000000000) (69787369/200000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-136110961/5000000000) (136110961/5000000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4736410737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2316537403/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215674389/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (940397593/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-362241687/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3308247317/10000000000) := imul_px (-362241687/1000000000) (-3308247317/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (287019059/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (287687221/2000000000) := imul_nn (287019059/2500000000) (287687221/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (108397627/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (66934809/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-178850869/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (45868713/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2286959/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp92 rp93 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (4949764016375239539/256000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (508953/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1069/2048) (38375/1048576) (by norm_num) hx4
  have hc4r : (1696019503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1106355477/1250000000) := cos_encl2 _ (1069/2048) (isub (1696019503/2000000000) (1106355477/1250000000) (imul_nn (8662568149/10000000000) (4334186591/5000000000) pt75.1 hd4.1 (by norm_num)) (imul_px (-91235317/5000000000) (91235317/5000000000) pt75.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4665333189/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2651574713/5000000000) := sin_encl2 _ (1069/2048) (iadd (4665333189/10000000000) (2651574713/5000000000) (imul_nn (2491285913/5000000000) (4985910789/10000000000) pt75.2 hd4.1 (by norm_num)) (imul_px (-317238637/10000000000) (317238637/10000000000) pt75.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1696019503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1106355477/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4665333189/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2651574713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2311901489/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2631373109/10000000000) := imul_nn (2311901489/10000000000) (2631373109/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (63594733/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (98539791/625000000) := imul_nn (63594733/500000000) (98539791/625000000) hp4 hs4 (by norm_num)
  have hS4 : (3395877759/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2152371667/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (457096461/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (440027877/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (927631/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp95 rp96 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (11492996132685245547/512000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (471557/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7455/2048) (5563/131072) (by norm_num) hx5
  have hc5r : (-8985733267/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8571949161/10000000000) := cos_encl2 _ (7455/2048) (isub (-8985733267/10000000000) (-8571949161/10000000000) (imul_py (-8782796439/10000000000) (-8774885989/10000000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-50734207/2500000000) (50734207/2500000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-161069861/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404404449/10000000000) := sin_encl2 _ (7455/2048) (iadd (-161069861/312500000) (-4404404449/10000000000) (imul_py (-4781473279/10000000000) (-2388583361/5000000000) pt76.2 hd5.1 (by norm_num)) (imul_nx (-372762273/10000000000) (372762273/10000000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8985733267/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8571949161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-161069861/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404404449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-137352023/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1895810549/10000000000) := imul_px (-137352023/625000000) (-1895810549/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1260566561/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-974097753/10000000000) := imul_px (-1260566561/10000000000) (-974097753/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1198245391/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (481786557/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-346373639/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (157202751/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3127539/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp98 rp99 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (12794954369750871061/512000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (804859/131072) (817285/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12673/2048) (6213/131072) (by norm_num) hx6
  have hc6r : (9898481607/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999889233/5000000000) := cos_encl2 _ (12673/2048) (isub (9898481607/10000000000) (4999889233/5000000000) (imul_nn (9943538231/10000000000) (4977360921/5000000000) pt77.1 hd6.1 (by norm_num)) (imul_nx (-2816039/625000000) (2816039/625000000) pt77.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1422401077/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95519427/2000000000) := sin_encl2 _ (12673/2048) (iadd (-1422401077/10000000000) (-95519427/2000000000) (imul_py (-237633261/2500000000) (-59341573/625000000) pt77.2 hd6.1 (by norm_num)) (imul_px (-471868033/10000000000) (471868033/10000000000) pt77.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9898481607/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4999889233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1422401077/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-95519427/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1845233873/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (208501071/1000000000) := imul_nn (1845233873/10000000000) (208501071/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-296578719/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-22257919/2500000000) := imul_px (-296578719/10000000000) (-22257919/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (95108727/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (898788699/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-321476179/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (696982079/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (676675/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp101 rp102 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (13895744374397320439/512000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1052341/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (527/256) (26955/524288) (by norm_num) hx7
  have hc7r : (-642621921/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113228629/5000000000) := cos_encl2 _ (527/256) (isub (-642621921/1250000000) (-2113228629/5000000000) (imul_py (-4686813423/10000000000) (-4680619203/10000000000) pt78.1 hd7.1 (by norm_num)) (imul_px (-90832389/2000000000) (90832389/2000000000) pt78.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581037069/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4537317127/5000000000) := sin_encl2 _ (527/256) (iadd (8581037069/10000000000) (4537317127/5000000000) (imul_nn (8821998251/10000000000) (552104567/625000000) pt78.2 hd7.1 (by norm_num)) (imul_nx (-120480591/5000000000) (120480591/5000000000) pt78.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-642621921/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113228629/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581037069/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4537317127/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-936666789/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-136372469/2000000000) := imul_px (-936666789/10000000000) (-136372469/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (276878989/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1653364959/10000000000) := imul_nn (276878989/2000000000) (1653364959/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (84272499/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (76241623/200000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (741442587/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1175173519/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1194105/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 8 (by norm_num) rp104 rp105 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (14849292049129032041/512000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057757/1048576) (4173155/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (4019/1024) (57699/1048576) (by norm_num) hx8
  have hc8r : (-7474750599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6687539243/10000000000) := cos_encl2 _ (4019/1024) (isub (-7474750599/10000000000) (-6687539243/10000000000) (imul_py (-7086509173/10000000000) (-7075780669/10000000000) pt79.1 hd8.1 (by norm_num)) (imul_nx (-194120713/5000000000) (194120713/5000000000) pt79.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3722767649/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2599597/3906250) := sin_encl2 _ (4019/1024) (iadd (-3722767649/5000000000) (-2599597/3906250) (imul_py (-3527796329/5000000000) (-88061387/125000000) pt79.2 hd8.1 (by norm_num)) (imul_nx (-4874283/125000000) (4874283/125000000) pt79.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7474750599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6687539243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3722767649/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2599597/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-121169507/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-951960569/10000000000) := imul_px (-121169507/1000000000) (-951960569/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1206959121/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-18946483/200000000) := imul_px (-1206959121/10000000000) (-18946483/200000000) hp8 hs8 (by norm_num)
  have hS8 : (179023481/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2860120581/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-232758267/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (175377861/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1069269/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1226671/8388608) := rpow_mid 9 (by norm_num) rp107 rp108 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (3922595176687815761/128000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2889989/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (713/128) (30459/524288) (by norm_num) hx9
  have hc9r : (3586071153/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7944814599/10000000000) := cos_encl2 _ (713/128) (isub (3586071153/5000000000) (7944814599/10000000000) (imul_nn (377604767/500000000) (1512972313/2000000000) pt80.1 hd9.1 (by norm_num)) (imul_nx (-189976517/5000000000) (189976517/5000000000) pt80.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6979584741/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6089572509/10000000000) := sin_encl2 _ (713/128) (iadd (-6979584741/10000000000) (-6089572509/10000000000) (imul_py (-6540097057/10000000000) (-6529060193/10000000000) pt80.2 hd9.1 (by norm_num)) (imul_px (-109871921/2500000000) (109871921/2500000000) pt80.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3586071153/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7944814599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6979584741/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6089572509/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (914210013/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (232354967/2000000000) := imul_nn (914210013/10000000000) (232354967/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-510314357/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-776218307/10000000000) := imul_px (-510314357/5000000000) (-776218307/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (904663709/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (502736927/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-46442039/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (626804581/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-502736927/10000000000) (-113082963/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-325094273/156250000) (4387632067/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (8227890117/10000000000) (2091194703/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-6540440141/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (9559077343/5000000000) := iadd (-6540440141/5000000000) (9559077343/5000000000) (iadd (-21308770399/10000000000) (8662181171/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (25235170101/10000000000) (3519158489/625000000) hT hS9 (by norm_num)
  have f2 := imul_nx (-78350573/10000000000) (46442039/2500000000) hM hI9 (by norm_num)
  have f3 := icmul (-4592829213/5000000000) (-6985964763/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (8008841677/2500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (65570544823/10000000000) := isub (8008841677/2500000000) (65570544823/10000000000) (isub (5009880389/2000000000) (56384886397/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (15/16) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-29044371/2000000000) (-91421/16000000) hM hr9 (by norm_num)
  have u2 := imul_px (-3572200499/2500000000) (-1082612291/1000000000) hT hi9 (by norm_num)
  have hY := iadd (-14434023851/10000000000) (-2176652207/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (398460309/312500000) (1626484769/1000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (12128411/2500000000) (12757859/1000000000) hM hi9 (by norm_num)
  have hYI := isub (6311575649/5000000000) (8108167023/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/128) (-7/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-25103/128) (-1945809059143/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (104604492187/10000000000) (49/4) hT h2s (by norm_num)
  have g1 := imul_py (-227844013149/10000000000) (-7115512501/400000000) hw hr9 (by norm_num)
  have g2 := imul_px (-12502701747/10000000000) (-4059796091/5000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-15021669681/625000000) (-186007404707/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1195380927/1250000000) (14231741729/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (151037261363/10000000000) (25020354109/1250000000) hw hi9 (by norm_num)
  have hZI := isub (-11912486591/625000000) (-68402759817/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-9864682311/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (6153218957/2500000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2770298357/1250000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (289961257/50000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_zero
  have hdI : (2770298357/1250000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (7/8) (15/16) (14) (1226671/8388608) (0) (2770298357/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (15/16) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-1/16) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4380003/8388608) := rpow_mid 2 (by norm_num) rp112 rp113 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (1232762260624206399/128000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755147/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6931/2048) (19189/524288) (by norm_num) hx2
  have hc2r : (-391796669/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-192250161/200000000) := cos_encl2 _ (6931/2048) (isub (-391796669/400000000) (-192250161/200000000) (imul_py (-9706963173/10000000000) (-4850230801/5000000000) pt124.1 hd2.1 (by norm_num)) (imul_nx (-5497097/625000000) (5497097/625000000) pt124.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2758371031/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2046209577/10000000000) := sin_encl2 _ (6931/2048) (iadd (-2758371031/10000000000) (-2046209577/10000000000) (imul_py (-1201547541/5000000000) (-1200742763/5000000000) pt124.2 hd2.1 (by norm_num)) (imul_nx (-355275949/10000000000) (355275949/10000000000) pt124.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-391796669/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-192250161/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2758371031/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2046209577/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1278572221/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4806252879/10000000000) := imul_px (-1278572221/2500000000) (-4806252879/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-720123851/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-31972017/312500000) := imul_px (-720123851/5000000000) (-31972017/312500000) hp2 hs2 (by norm_num)
  have hS2 : (1221427779/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5193747121/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-720123851/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-31972017/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (5989891/16777216) := rpow_mid 3 (by norm_num) rp114 rp115 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (1953881955394576073/128000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (737769/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5645/2048) (15209/262144) (by norm_num) hx3
  have hc3r : (-9485086559/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1129180573/1250000000) := cos_encl2 _ (5645/2048) (isub (-9485086559/10000000000) (-1129180573/1250000000) (imul_py (-9267063939/10000000000) (-2312866801/2500000000) pt125.1 hd3.1 (by norm_num)) (imul_px (-10901131/500000000) (10901131/500000000) pt125.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (803470819/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1073878977/2500000000) := sin_encl2 _ (5645/2048) (iadd (803470819/2500000000) (1073878977/2500000000) (imul_nn (3751537297/10000000000) (3757861887/10000000000) pt125.2 hd3.1 (by norm_num)) (imul_nx (-537654021/10000000000) (537654021/10000000000) pt125.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9485086559/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1129180573/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (803470819/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1073878977/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-677283223/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1505573469/5000000000) := imul_px (-677283223/2000000000) (-1505573469/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (535646989/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (306721593/2000000000) := imul_nn (535646989/5000000000) (306721593/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (1499295001/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2182600183/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-92238431/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (510503421/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 4 (by norm_num) rp116 rp117 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (2465524521250066803/128000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (432153/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (497/1024) (76775/1048576) (by norm_num) hx4
  have hc4r : (8479823189/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9186687681/10000000000) := cos_encl2 _ (497/1024) (isub (8479823189/10000000000) (9186687681/10000000000) (imul_nn (8821400939/10000000000) (8845109931/10000000000) pt126.1 hd4.1 (by norm_num)) (imul_px (-1366311/40000000) (1366311/40000000) pt126.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (801012859/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5312817809/10000000000) := sin_encl2 _ (497/1024) (iadd (801012859/2000000000) (5312817809/10000000000) (imul_nn (1163172153/2500000000) (1166298373/2500000000) pt126.2 hd4.1 (by norm_num)) (imul_px (-647624317/10000000000) (647624317/10000000000) pt126.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8479823189/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9186687681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (801012859/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5312817809/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1059977393/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1252269807/5000000000) := imul_nn (1059977393/5000000000) (1252269807/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (250316399/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1448417877/10000000000) := imul_nn (250316399/2500000000) (1448417877/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3619249787/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4687139797/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (9879873/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (979460649/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3710529/16777216) := rpow_mid 5 (by norm_num) rp118 rp119 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (5724770654524775019/256000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (460421/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (921/256) (11131/131072) (by norm_num) hx5
  have hc5r : (-292248309/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4285771211/5000000000) := cos_encl2 _ (921/256) (isub (-292248309/312500000) (-4285771211/5000000000) (imul_py (-8977931097/10000000000) (-8945557213/10000000000) pt127.1 hd5.1 (by norm_num)) (imul_nx (-374014791/10000000000) (374014791/10000000000) pt127.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1033321097/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-362586237/1000000000) := sin_encl2 _ (921/256) (iadd (-1033321097/2000000000) (-362586237/1000000000) (imul_py (-4404174523/10000000000) (-1097073333/2500000000) pt127.2 hd5.1 (by norm_num)) (imul_nx (-381215481/5000000000) (381215481/5000000000) pt127.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-292248309/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4285771211/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1033321097/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-362586237/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-16158757/78125000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-10714421/62500000) := imul_px (-16158757/78125000) (-10714421/62500000) hp5 hc5 (by norm_num)
  have hi5 : (-571335539/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-362585999/5000000000) := imul_px (-571335539/5000000000) (-362585999/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1550928891/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2972832437/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-255179603/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (12337493/100000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (390943/2097152) := rpow_mid 6 (by norm_num) rp120 rp121 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (6373288432040869397/256000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6538029/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (393/64) (99117/1048576) (by norm_num) hx6
  have hc6r : (9720033163/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2006570881/2000000000) := cos_encl2 _ (393/64) (isub (9720033163/10000000000) (2006570881/2000000000) (imul_nn (9854332789/10000000000) (9898554779/10000000000) pt128.1 hd6.1 (by norm_num)) (imul_nx (-67149813/5000000000) (67149813/5000000000) pt128.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1178221673/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-59845941/1250000000) := sin_encl2 _ (393/64) (iadd (-1178221673/5000000000) (-59845941/1250000000) (imul_py (-1420779117/10000000000) (-1414431757/10000000000) pt128.2 hd6.1 (by norm_num)) (imul_px (-935664229/10000000000) (935664229/10000000000) pt128.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9720033163/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2006570881/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1178221673/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-59845941/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (810001991/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (467571521/2500000000) := imul_nn (810001991/5000000000) (467571521/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-87855819/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-79794511/10000000000) := imul_px (-87855819/2000000000) (-79794511/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3170932873/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4843118521/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-949638301/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1153954789/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2706705/16777216) := rpow_mid 7 (by norm_num) rp122 rp123 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (6921602400186426103/256000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (998581/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4111/2048) (53835/524288) (by norm_num) hx7
  have hc7r : (-2579243093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-818783753/2500000000) := cos_encl2 _ (4111/2048) (isub (-2579243093/5000000000) (-818783753/2500000000) (imul_py (-1056988771/2500000000) (-2102833057/5000000000) pt129.1 hd7.1 (by norm_num)) (imul_px (-465265551/5000000000) (465265551/5000000000) pt129.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (536271333/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (949638651/1000000000) := sin_encl2 _ (4111/2048) (iadd (536271333/625000000) (949638651/1000000000) (imul_nn (9014476693/10000000000) (1812450229/2000000000) pt129.2 hd7.1 (by norm_num)) (imul_nx (-86827073/2000000000) (86827073/2000000000) pt129.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2579243093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-818783753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (536271333/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (949638651/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-416114937/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-467876011/10000000000) := imul_px (-416114937/5000000000) (-467876011/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (24515239/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (766036417/5000000000) := imul_nn (24515239/200000000) (766036417/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2338702999/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (437524251/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (276123649/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2686027623/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-273452657/10000000000) (0) hM hS7 (by norm_num)
  have e2 := imul_nn (3836608669/10000000000) (18802193361/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-2912804559/5000000000) (-3275132077/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-1131226553/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (6865850929/2000000000) := iadd (-1131226553/5000000000) (6865850929/2000000000) (iadd (890789003/2500000000) (18802193361/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2030948869/625000000) (3062669757/500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-167876727/10000000000) (0) hM hI7 (by norm_num)
  have f3 := icmul (171606673/200000000) (5362254919/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (10885336033/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (52840938217/10000000000) := isub (10885336033/5000000000) (52840938217/10000000000) (isub (2030948869/625000000) (61421271867/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (15/16) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (7/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (1625449/312500000) hM hr7 (by norm_num)
  have u2 := imul_nn (17031387719/10000000000) (5362254919/2500000000) hT hi7 (by norm_num)
  have hY := iadd (17031387719/10000000000) (5375258511/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2912804559/2500000000) (-1300183571/2000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-95754553/10000000000) (0) hM hi7 (by norm_num)
  have hYI := isub (-2912804559/2500000000) (-3202581651/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/16) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-3137/16) (-482644996643/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (121577148437/10000000000) (14) hT h2s (by norm_num)
  have g1 := imul_nx (90327206303/10000000000) (20396133709/1250000000) hw hr7 (by norm_num)
  have g2 := imul_nn (7451232127/5000000000) (5362254919/2500000000) hwi hi7 (by norm_num)
  have hZ := iadd (105229670557/10000000000) (46154522337/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2912804559/2500000000) (-5688303123/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-300382030017/10000000000) (-236643148897/10000000000) hw hi7 (by norm_num)
  have hZI := isub (224991930661/10000000000) (147346863447/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-2352047191/2000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (28011395183/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13825864541/5000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (62174805989/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_zero
  have hdI : (13825864541/5000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (15/16) (1) (14) (2706705/16777216) (0) (13825864541/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

end RB2_H_c108
end EM

#print axioms EM.RB2_H_c108.tile0
#print axioms EM.RB2_H_c108.tile1
#print axioms EM.RB2_H_c108.tile2
#print axioms EM.RB2_H_c108.tile3
#print axioms EM.RB2_H_c108.tile4
#print axioms EM.RB2_H_c108.tile5
#print axioms EM.RB2_H_c108.tile6
#print axioms EM.RB2_H_c108.tile7
#print axioms EM.RB2_H_c108.tile8
#print axioms EM.RB2_H_c108.tile9
