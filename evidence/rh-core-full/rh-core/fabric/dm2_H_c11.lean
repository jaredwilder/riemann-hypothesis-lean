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
namespace RB2_H_c11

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

theorem pt0 : ((-9995120369/10000000000) ≤ Real.cos (3185/1024) ∧ Real.cos (3185/1024) ≤ (-624695023/625000000)) ∧ ((156180047/5000000000) ≤ Real.sin (3185/1024) ∧ Real.sin (3185/1024) ≤ (62472019/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 24 32 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 23 32 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-6823562311/10000000000) ≤ Real.cos (4755/2048) ∧ Real.cos (4755/2048) ≤ (-682356231/1000000000)) ∧ ((7310198177/10000000000) ≤ Real.sin (4755/2048) ∧ Real.sin (4755/2048) ≤ (3655099089/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 24 32 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 23 32 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 24 32 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 23 32 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4918630949/5000000000) ≤ Real.cos (379/128) ∧ Real.cos (379/128) ≤ (-9837261897/10000000000)) ∧ ((449185259/2500000000) ≤ Real.sin (379/128) ∧ Real.sin (379/128) ≤ (1796741037/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 24 32 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 23 32 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1647972811/2500000000) ≤ Real.cos (11125/2048) ∧ Real.cos (11125/2048) ≤ (1318378249/2000000000)) ∧ ((-7519771927/10000000000) ≤ Real.sin (11125/2048) ∧ Real.sin (11125/2048) ≤ (-3759885963/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 24 32 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 23 32 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((653765733/2000000000) ≤ Real.cos (2535/2048) ∧ Real.cos (2535/2048) ≤ (1634414333/5000000000)) ∧ ((945064861/1000000000) ≤ Real.sin (2535/2048) ∧ Real.sin (2535/2048) ≤ (9450648611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 24 32 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 23 32 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1244454621/1250000000) ≤ Real.cos (6241/2048) ∧ Real.cos (6241/2048) ≤ (-9955636967/10000000000)) ∧ ((940899877/10000000000) ≤ Real.sin (6241/2048) ∧ Real.sin (6241/2048) ≤ (470449939/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 24 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 23 32 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-4820140467/5000000000) ≤ Real.cos (5883/2048) ∧ Real.cos (5883/2048) ≤ (-9640280933/10000000000)) ∧ ((2658003673/10000000000) ≤ Real.sin (5883/2048) ∧ Real.sin (5883/2048) ≤ (1329001837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-1829111409/5000000000) ≤ Real.cos (249/128) ∧ Real.cos (249/128) ≤ (-3658222817/10000000000)) ∧ ((4653423627/5000000000) ≤ Real.sin (249/128) ∧ Real.sin (249/128) ≤ (1861369451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 7 8 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 6 8 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((8587003293/10000000000) ≤ Real.cos (5883/1024) ∧ Real.cos (5883/1024) ≤ (4293501647/5000000000)) ∧ ((-1281195107/2500000000) ≤ Real.sin (5883/1024) ∧ Real.sin (5883/1024) ≤ (-5124780427/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 7 8 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 6 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-7438895091/10000000000) ≤ Real.cos (4935/2048) ∧ Real.cos (4935/2048) ≤ (-743889509/1000000000)) ∧ ((835378281/1250000000) ≤ Real.sin (4935/2048) ∧ Real.sin (4935/2048) ≤ (6683026249/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 7 8 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 6 8 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((1052866147/10000000000) ≤ Real.cos (9867/2048) ∧ Real.cos (9867/2048) ≤ (263216537/2500000000)) ∧ ((-9944419183/10000000000) ≤ Real.sin (9867/2048) ∧ Real.sin (9867/2048) ≤ (-4972209591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 7 8 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 6 8 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((420734289/500000000) ≤ Real.cos (1169/2048) ∧ Real.cos (1169/2048) ≤ (8414685781/10000000000)) ∧ ((5403060541/10000000000) ≤ Real.sin (1169/2048) ∧ Real.sin (1169/2048) ≤ (2701530271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 7 8 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 6 8 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9808939237/10000000000) ≤ Real.cos (6033/2048) ∧ Real.cos (6033/2048) ≤ (-2452234809/2500000000)) ∧ ((972716693/5000000000) ≤ Real.sin (6033/2048) ∧ Real.sin (6033/2048) ≤ (1945433387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 13 16 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 12 16 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4708366019/10000000000) ≤ Real.cos (4221/2048) ∧ Real.cos (4221/2048) ≤ (-2354183009/5000000000)) ∧ ((8822204341/10000000000) ≤ Real.sin (4221/2048) ∧ Real.sin (4221/2048) ≤ (4411102171/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 13 16 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 12 16 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((9243057787/10000000000) ≤ Real.cos (6033/1024) ∧ Real.cos (6033/1024) ≤ (2310764447/2500000000)) ∧ ((-477065947/1250000000) ≤ Real.sin (6033/1024) ∧ Real.sin (6033/1024) ≤ (-152661103/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 13 16 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 12 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-1057411563/1250000000) ≤ Real.cos (2641/1024) ∧ Real.cos (2641/1024) ≤ (-8459292503/10000000000)) ∧ ((1333237843/2500000000) ≤ Real.sin (2641/1024) ∧ Real.sin (2641/1024) ≤ (5332951373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 13 16 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 12 16 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((290210653/1000000000) ≤ Real.cos (5127/1024) ∧ Real.cos (5127/1024) ≤ (2902106531/10000000000)) ∧ ((-2392406969/2500000000) ≤ Real.sin (5127/1024) ∧ Real.sin (5127/1024) ≤ (-76557023/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 13 16 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 12 16 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((7138057733/10000000000) ≤ Real.cos (1589/2048) ∧ Real.cos (1589/2048) ≤ (3569028867/5000000000)) ∧ ((7003437141/10000000000) ≤ Real.sin (1589/2048) ∧ Real.sin (1589/2048) ≤ (3501718571/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 13 16 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 12 16 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 14 16 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 13 16 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 14 16 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 13 16 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 14 16 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 13 16 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 14 16 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 13 16 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 14 16 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 13 16 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-4962201867/5000000000) ≤ Real.cos (3091/1024) ∧ Real.cos (3091/1024) ≤ (-9924403733/10000000000)) ∧ ((1227277691/10000000000) ≤ Real.sin (3091/1024) ∧ Real.sin (3091/1024) ≤ (306819423/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-5695526373/10000000000) ≤ Real.cos (2229/1024) ∧ Real.cos (2229/1024) ≤ (-1423881593/2500000000)) ∧ ((8219548609/10000000000) ≤ Real.sin (2229/1024) ∧ Real.sin (2229/1024) ≤ (821954861/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((969994619/1000000000) ≤ Real.cos (12365/2048) ∧ Real.cos (12365/2048) ≤ (9699946191/10000000000)) ∧ ((-48625277/200000000) ≤ Real.sin (12365/2048) ∧ Real.sin (12365/2048) ≤ (-2431263849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-4619646111/5000000000) ≤ Real.cos (2815/1024) ∧ Real.cos (2815/1024) ≤ (-9239292221/10000000000)) ∧ ((3825634489/10000000000) ≤ Real.sin (2815/1024) ∧ Real.sin (2815/1024) ≤ (382563449/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((116200683/250000000) ≤ Real.cos (10641/2048) ∧ Real.cos (10641/2048) ≤ (4648027321/10000000000)) ∧ ((-1106767831/1250000000) ≤ Real.sin (10641/2048) ∧ Real.sin (10641/2048) ≤ (-8854142647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((5558216371/10000000000) ≤ Real.cos (1005/1024) ∧ Real.cos (1005/1024) ≤ (1389554093/2500000000)) ∧ ((129890871/156250000) ≤ Real.sin (1005/1024) ∧ Real.sin (1005/1024) ≤ (1662603149/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-2332482209/2500000000) ≤ Real.cos (355/128) ∧ Real.cos (355/128) ≤ (-1865985767/2000000000)) ∧ ((449868521/1250000000) ≤ Real.sin (355/128) ∧ Real.sin (355/128) ≤ (3598948169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 13 16 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 12 16 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-1753811853/5000000000) ≤ Real.cos (8917/2048) ∧ Real.cos (8917/2048) ≤ (-701524741/2000000000)) ∧ ((-4682322499/5000000000) ≤ Real.sin (8917/2048) ∧ Real.sin (8917/2048) ≤ (-9364644997/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (13/16) 13 16 (2814475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 12 16 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 14 16 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 13 16 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((-1995396491/2000000000) ≤ Real.cos (6295/2048) ∧ Real.cos (6295/2048) ≤ (-4988491227/5000000000)) ∧ ((339050547/5000000000) ≤ Real.sin (6295/2048) ∧ Real.sin (6295/2048) ≤ (135620219/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-3193761513/5000000000) ≤ Real.cos (1159/512) ∧ Real.cos (1159/512) ≤ (-255500921/400000000)) ∧ ((1538824871/2000000000) ≤ Real.sin (1159/512) ∧ Real.sin (1159/512) ≤ (1923531089/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((9908035781/10000000000) ≤ Real.cos (6295/1024) ∧ Real.cos (6295/1024) ≤ (4954017891/5000000000)) ∧ ((-676540273/5000000000) ≤ Real.sin (6295/1024) ∧ Real.sin (6295/1024) ≤ (-270616109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-1930118037/2000000000) ≤ Real.cos (5891/2048) ∧ Real.cos (5891/2048) ≤ (-1206323773/1250000000)) ∧ ((2620326143/10000000000) ≤ Real.sin (5891/2048) ∧ Real.sin (5891/2048) ≤ (10235649/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((58510811/100000000) ≤ Real.cos (10931/2048) ∧ Real.cos (10931/2048) ≤ (5851081101/10000000000)) ∧ ((-4054776503/5000000000) ≤ Real.sin (10931/2048) ∧ Real.sin (10931/2048) ≤ (-1621910601/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((2109511221/5000000000) ≤ Real.cos (2325/2048) ∧ Real.cos (2325/2048) ≤ (4219022443/10000000000)) ∧ ((1133301659/1250000000) ≤ Real.sin (2325/2048) ∧ Real.sin (2325/2048) ≤ (9066413273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (6925/512) ≤ t) (h4 : t ≤ (869/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6925/512) ≤ t ∧ t ≤ (869/64) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (96000884507423439/10240000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (301172449953682373/32000000000000000) := imul_nn (96000884507423439/10240000000000000) (301172449953682373/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (810523/262144) (820197/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3185/1024) (4837/262144) (by norm_num) hx2
  have hc2r : (-10000883941/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4993827651/5000000000) := cos_encl2 _ (3185/1024) (isub (-10000883941/10000000000) (-4993827651/5000000000) (imul_py (-9995120369/10000000000) (-4996709437/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1440893/2500000000) (1440893/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2557601/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (99357393/2000000000) := sin_encl2 _ (3185/1024) (iadd (2557601/200000000) (99357393/2000000000) (imul_nn (7807673/250000000) (62472019/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-18442687/1000000000) (18442687/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000883941/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4993827651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2557601/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (99357393/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6076775259/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5938693993/10000000000) := imul_px (-6076775259/10000000000) (-5938693993/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (38018957/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (37732449/1250000000) := imul_nn (38018957/5000000000) (37732449/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3923224741/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4061306007/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (38018957/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (37732449/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (152157801980404153/10240000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (954694078853360131/64000000000000000) := imul_nn (152157801980404153/10240000000000000) (954694078853360131/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1202081/524288) (1232479/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4755/2048) (15199/524288) (by norm_num) hx3
  have hc3r : (-1407096687/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6608773897/10000000000) := cos_encl2 _ (4755/2048) (isub (-1407096687/2000000000) (-6608773897/10000000000) (imul_py (-6823562311/10000000000) (-6820695021/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-52980281/2500000000) (52980281/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (28437251/40000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (750801183/1000000000) := sin_encl2 _ (4755/2048) (iadd (28437251/40000000) (750801183/1000000000) (imul_nn (3653563201/5000000000) (3655099089/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-49453413/2500000000) (49453413/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1407096687/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6608773897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (28437251/40000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (750801183/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-99819/312500) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2899210943/10000000000) := imul_px (-99819/312500) (-2899210943/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3118792933/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (852185627/2500000000) := imul_nn (3118792933/10000000000) (852185627/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (729016741/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (145261883/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3194830847/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (37106021/100000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (192001769014975683/10240000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (60234489990697891/3200000000000000) := imul_nn (192001769014975683/10240000000000000) (60234489990697891/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3241945/524288) (3280423/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12739/2048) (19239/524288) (by norm_num) hx4
  have hc4r : (497518433/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003272201/10000000000) := cos_encl2 _ (12739/2048) (isub (497518433/500000000) (10003272201/10000000000) (imul_nn (4986730353/5000000000) (1996036031/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-11546023/5000000000) (11546023/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-995516063/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-52527473/2000000000) := sin_encl2 _ (12739/2048) (iadd (-995516063/10000000000) (-52527473/2000000000) (imul_py (-314644279/5000000000) (-62886487/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-73245501/2000000000) (73245501/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (497518433/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10003272201/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-995516063/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-52527473/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1758992517/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (923318697/2500000000) := imul_nn (1758992517/5000000000) (923318697/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-5742987/156250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-9285629/1000000000) := imul_px (-5742987/156250000) (-9285629/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (169880071/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1213842463/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2827279679/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (361774581/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (445814301743987259/20480000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (139860154590600631/6400000000000000) := imul_nn (445814301743987259/20480000000000000) (139860154590600631/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (765009/262144) (787375/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (379/128) (11183/262144) (by norm_num) hx5
  have hc5r : (-9913910439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-121895777/125000000) := cos_encl2 _ (379/128) (isub (-9913910439/10000000000) (-121895777/125000000) (imul_py (-4918630949/5000000000) (-9828310701/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-76648541/10000000000) (76648541/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (171931363/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (277049533/1250000000) := sin_encl2 _ (379/128) (iadd (171931363/1250000000) (277049533/1250000000) (imul_nn (1795106131/10000000000) (1796741037/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-419655227/10000000000) (419655227/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9913910439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-121895777/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (171931363/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (277049533/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1558943971/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2916425539/10000000000) := imul_px (-1558943971/5000000000) (-2916425539/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (51419441/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (348524189/5000000000) := imul_nn (51419441/1250000000) (348524189/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1129113833/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1938944313/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3238635207/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1078698547/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (496317372975912517/20480000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (311407795751990641/12800000000000000) := imul_nn (496317372975912517/20480000000000000) (311407795751990641/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5646255/1048576) (5745745/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11125/2048) (49745/1048576) (by norm_num) hx6
  have hc6r : (3113865709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6948633203/10000000000) := cos_encl2 _ (11125/2048) (isub (3113865709/5000000000) (6948633203/10000000000) (imul_nn (205764793/312500000) (1318378249/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-178370979/5000000000) (178370979/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3916247367/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1439717421/2000000000) := sin_encl2 _ (11125/2048) (iadd (-3916247367/5000000000) (-1439717421/2000000000) (imul_py (-7519771927/10000000000) (-938913739/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-312722807/10000000000) (312722807/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3113865709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6948633203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3916247367/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1439717421/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1624486741/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (958458773/5000000000) := imul_nn (1624486741/10000000000) (958458773/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1080374093/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1877731797/10000000000) := imul_px (-1080374093/5000000000) (-1877731797/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1376800287/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3855861859/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1077887021/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2437062391/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (539017111288062983/20480000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (422748979882460319/16000000000000000) := imul_nn (539017111288062983/20480000000000000) (422748979882460319/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1244083/1048576) (1351757/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2535/2048) (53837/1048576) (by norm_num) hx7
  have hc7r : (2779295871/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (187702649/500000000) := cos_encl2 _ (2535/2048) (isub (2779295871/10000000000) (187702649/500000000) (imul_nn (652904037/2000000000) (1634414333/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-242612157/5000000000) (242612157/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2317590207/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923695993/2000000000) := sin_encl2 _ (2535/2048) (iadd (2317590207/2500000000) (1923695993/2000000000) (imul_nn (4719096091/5000000000) (9450648611/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-83915677/5000000000) (83915677/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2779295871/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (187702649/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2317590207/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1923695993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (161454809/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (927014271/10000000000) := imul_nn (161454809/2500000000) (927014271/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2154134581/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (74223681/312500000) := imul_nn (2154134581/10000000000) (74223681/312500000) hp7 hs7 (by norm_num)
  have hS7 : (339941981/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (478287613/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1616010801/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4812220183/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (576005307045055577/20480000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1807034699720551763/64000000000000000) := imul_nn (576005307045055577/20480000000000000) (1807034699720551763/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3137879/1048576) (3252905/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6241/2048) (57513/1048576) (by norm_num) hx8
  have hc8r : (-2501811019/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977810941/2000000000) := cos_encl2 _ (6241/2048) (isub (-2501811019/2500000000) (-1977810941/2000000000) (imul_py (-1244454621/1250000000) (-9940661813/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-12901777/2500000000) (12901777/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (393431129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (297390667/2000000000) := sin_encl2 _ (6241/2048) (iadd (393431129/10000000000) (297390667/2000000000) (imul_nn (469742293/5000000000) (470449939/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-546053457/10000000000) (546053457/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2501811019/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1977810941/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (393431129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (297390667/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2245012827/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2078916367/10000000000) := imul_px (-2245012827/10000000000) (-2078916367/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (41354327/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (333581283/10000000000) := imul_nn (41354327/5000000000) (333581283/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1154406983/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2703959763/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (207170641/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2572900733/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-190122171/2500000000) (-57720349/2000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (5604127691/1250000000) (69870335531/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-2245012827/1250000000) (-2078916367/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (6528107557/2500000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (1059008057/200000000) := iadd (6528107557/2500000000) (1059008057/200000000) (iadd (11018133211/2500000000) (34790866893/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3122761077/2000000000) (36714703657/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-1447256663/10000000000) (-207170641/2500000000) hM hI8 (by norm_num)
  have f3 := icmul (41354327/625000000) (333581283/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (2754767537/2000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (2343768193/625000000) := isub (2754767537/2000000000) (2343768193/625000000) (isub (16442487949/10000000000) (59628063/15625000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (519729091/10000000000) (315704929/5000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (1118666853/10000000000) (4529408359/10000000000) hT hi8 (by norm_num)
  have hY := iadd (204799493/1250000000) (5160818217/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3810383099/1250000000) (-1405907797/500000000) hT hr8 (by norm_num)
  have v2 := imul_py (-11727467/1250000000) (-20677163/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-30462387629/10000000000) (-7006084051/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1845764160157/10000000000) (-457789697647/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (3698348999/625000000) (869/128) hT h2s (by norm_num)
  have g1 := imul_nx (23792662377/625000000) (414376421517/10000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (122354187/2500000000) (113235209/500000000) hwi hi8 (by norm_num)
  have hZ := iadd (19058600739/500000000) (416641125697/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3810383099/2500000000) (-12301693223/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-61571237667/10000000000) (-7572633941/5000000000) hw hi8 (by norm_num)
  have hZI := isub (-48132257/5000000000) (12317386111/2500000000) g3 g4 (by norm_num)
  have hPR2 : (27502562939/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (11294243321/2000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (27785003031/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (2129788373/400000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (27502562939/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (27785003031/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (23/32) (3/4) (869/64) (940945/4194304) (27502562939/10000000000) (27785003031/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (421/32) ≤ t) (h4 : t ≤ (3395/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (421/32) ≤ t ∧ t ≤ (3395/256) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp22 rp23 h1 h2
  have hx2r : (145907481507672447/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (235323467800403143/25600000000000000) := imul_nn (145907481507672447/16000000000000000) (235323467800403143/25600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1486869/524288) (1525227/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5883/2048) (19179/524288) (by norm_num) hx2
  have hc2r : (-19018581/19531250) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1907319643/2000000000) := cos_encl2 _ (5883/2048) (isub (-19018581/19531250) (-1907319643/2000000000) (imul_py (-4820140467/5000000000) (-9633830753/10000000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-48616269/5000000000) (48616269/5000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1151786871/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (3010655171/10000000000) := sin_encl2 _ (5883/2048) (iadd (1151786871/5000000000) (3010655171/10000000000) (imul_nn (2656225239/10000000000) (1329001837/5000000000) pt21.2 hd2.1 (by norm_num)) (imul_nx (-352651497/10000000000) (352651497/10000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-19018581/19531250) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1907319643/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1151786871/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3010655171/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1447490427/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1039973081/2000000000) := imul_px (-1447490427/2500000000) (-1039973081/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (314008023/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1790146757/10000000000) := imul_nn (314008023/2500000000) (1790146757/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1052509573/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (960026919/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (314008023/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1790146757/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3r : (231257886764440969/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (745957744006250321/51200000000000000) := imul_nn (231257886764440969/16000000000000000) (745957744006250321/51200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (247365/131072) (262587/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (249/128) (7611/131072) (by norm_num) hx3
  have hc3r : (-4198646513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1555815849/5000000000) := cos_encl2 _ (249/128) (isub (-4198646513/10000000000) (-1555815849/5000000000) (imul_py (-1829111409/5000000000) (-3652055393/10000000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-108084739/2000000000) (108084739/2000000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9078733573/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9519270457/10000000000) := sin_encl2 _ (249/128) (iadd (9078733573/10000000000) (9519270457/10000000000) (imul_nn (371646271/400000000) (1861369451/2000000000) pt24.2 hd3.1 (by norm_num)) (imul_nx (-106211601/5000000000) (106211601/5000000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4198646513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1555815849/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9078733573/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9519270457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-460477631/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-594945149/5000000000) := imul_px (-460477631/2500000000) (-594945149/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3471714537/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2088011503/5000000000) := imul_nn (3471714537/10000000000) (2088011503/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (296015971/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3610244297/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4727746629/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5966169763/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4r : (291814963015540659/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (47064693560050481/2560000000000000) := imul_nn (291814963015540659/16000000000000000) (47064693560050481/2560000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5947477/1048576) (6100907/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5883/1024) (76715/1048576) (by norm_num) hx4
  have hc4r : (4094543703/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8961937997/10000000000) := cos_encl2 _ (5883/1024) (isub (4094543703/5000000000) (8961937997/10000000000) (imul_nn (8564022109/10000000000) (4293501647/5000000000) pt27.1 hd4.1 (by norm_num)) (imul_nx (-374934703/10000000000) (374934703/10000000000) pt27.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5753015251/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4482830281/10000000000) := sin_encl2 _ (5883/1024) (iadd (-5753015251/10000000000) (-4482830281/10000000000) (imul_py (-1281195107/2500000000) (-319441569/625000000) pt27.2 hd4.1 (by norm_num)) (imul_px (-628234823/10000000000) (628234823/10000000000) pt27.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4094543703/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8961937997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5753015251/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4482830281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1217314599/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3168524847/10000000000) := imul_nn (1217314599/5000000000) (3168524847/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2033998871/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1332752839/10000000000) := imul_px (-2033998871/10000000000) (-1332752839/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2401378483/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (847346143/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1346873879/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1158354231/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp31 rp32 h1 h2
  have hx5r : (677573361134363307/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (109280834254335821/5120000000000000) := imul_nn (677573361134363307/32000000000000000) (109280834254335821/5120000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2437529/1048576) (2615911/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (4935/2048) (89191/1048576) (by norm_num) hx5
  have hc5r : (-800734773/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3421766009/5000000000) := cos_encl2 _ (4935/2048) (isub (-800734773/1000000000) (-3421766009/5000000000) (imul_py (-7438895091/10000000000) (-7411984657/10000000000) pt30.1 hd5.1 (by norm_num)) (imul_px (-568452639/10000000000) (568452639/10000000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (6026103981/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3657886231/5000000000) := sin_encl2 _ (4935/2048) (iadd (6026103981/10000000000) (3657886231/5000000000) (imul_nn (3329425097/5000000000) (6683026249/10000000000) pt30.2 hd5.1 (by norm_num)) (imul_nx (-632746213/10000000000) (632746213/10000000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-800734773/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3421766009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (6026103981/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3657886231/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2394756537/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-836857087/5000000000) := imul_px (-2394756537/10000000000) (-836857087/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1473796809/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2187927203/10000000000) := imul_nn (1473796809/10000000000) (2187927203/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2408000429/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (510505497/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4167544567/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6821344127/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp34 rp35 h1 h2
  have hx6r : (754330736544617941/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (243320935921290731/10240000000000000) := imul_nn (754330736544617941/32000000000000000) (243320935921290731/10240000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (4952715/1048576) (5151093/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (9867/2048) (99189/1048576) (by norm_num) hx6
  have hc6r : (26868301/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (996774277/5000000000) := cos_encl2 _ (9867/2048) (isub (26868301/2500000000) (996774277/5000000000) (imul_nn (104815561/1000000000) (263216537/2500000000) pt33.1 hd6.1 (by norm_num)) (imul_nx (-470341203/5000000000) (470341203/5000000000) pt33.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5022007003/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4900166451/5000000000) := sin_encl2 _ (9867/2048) (iadd (-5022007003/5000000000) (-4900166451/5000000000) (imul_py (-9944419183/10000000000) (-395997109/400000000) pt33.2 hd6.1 (by norm_num)) (imul_px (-99594823/10000000000) (99594823/10000000000) pt33.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (26868301/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (996774277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5022007003/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4900166451/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (11204371/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (260006147/5000000000) := imul_nn (11204371/5000000000) (260006147/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-327494579/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1021711127/5000000000) := imul_px (-327494579/1250000000) (-1021711127/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2430409171/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (21972919/39062500) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (309517587/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4777921873/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp37 rp38 h1 h2
  have hx7r : (819228172751893559/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (330318247802290629/12800000000000000) := imul_nn (819228172751893559/32000000000000000) (330318247802290629/12800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (122719/262144) (176545/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1169/2048) (26913/262144) (by norm_num) hx7
  have hc7r : (3907817537/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2242347677/2500000000) := cos_encl2 _ (1169/2048) (isub (3907817537/5000000000) (2242347677/2500000000) (imul_nn (8370340001/10000000000) (8414685781/10000000000) pt36.1 hd7.1 (by norm_num)) (imul_px (-554704927/10000000000) (554704927/10000000000) pt36.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4510692889/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6266953817/10000000000) := sin_encl2 _ (1169/2048) (iadd (4510692889/10000000000) (6266953817/10000000000) (imul_nn (1343646541/2500000000) (2701530271/5000000000) pt36.2 hd7.1 (by norm_num)) (imul_px (-34555731/400000000) (34555731/400000000) pt36.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3907817537/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2242347677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4510692889/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (6266953817/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (355994403/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2084201451/10000000000) := imul_nn (355994403/2500000000) (2084201451/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (102728787/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (364060243/2500000000) := imul_nn (102728787/1250000000) (364060243/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (3854386783/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1541853743/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2369418231/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1246832569/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1927317179/10000000000) (-481798347/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (31172658601/10000000000) (82675714293/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (2491960821/2500000000) (14589410157/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (19606592353/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (96783326103/10000000000) := iadd (19606592353/5000000000) (96783326103/10000000000) (iadd (14622670711/5000000000) (41096957973/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (50709276113/10000000000) (102238153467/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-194817589/1250000000) (-148088639/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (719101509/1250000000) (2548421701/2500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (40811766587/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (98043882107/10000000000) := isub (40811766587/10000000000) (98043882107/10000000000) (isub (51005453391/10000000000) (103796694179/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-521050363/10000000000) (-177997201/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (10812204831/10000000000) (19312258203/10000000000) hT hi7 (by norm_num)
  have hY := iadd (2572788617/2500000000) (9567130501/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (18734205457/10000000000) (13820046731/5000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-364060243/10000000000) (-102728787/10000000000) hM hi7 (by norm_num)
  have hYI := isub (4709233561/2500000000) (5600830741/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-880459671021/5000000000) (-177337/1024) hm hsq (by norm_num)
  have hwi := imul_nn (421/64) (10185/1024) hT h2s (by norm_num)
  have g1 := imul_py (-183505532389/5000000000) (-30825673557/1250000000) hw hr7 (by norm_num)
  have g2 := imul_nn (1081220483/2000000000) (14484193653/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-361604962363/10000000000) (-232121194803/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1170887841/1250000000) (20730070097/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-256432289427/10000000000) (-142325116407/10000000000) hw hi7 (by norm_num)
  have hZI := isub (30338443827/2000000000) (69290589881/2500000000) g3 g4 (by norm_num)
  have hPR2 : (3167654153/1250000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (2777325041/312500000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5723109897/2000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (18384993377/2000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3167654153/1250000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5723109897/2000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (3/4) (7/8) (3395/256) (974623/4194304) (3167654153/1250000000) (5723109897/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (3395/256) ≤ t) (h4 : t ≤ (1711/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3395/256) ≤ t ∧ t ≤ (1711/128) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (235323467799785253/25600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592987412969793487/64000000000000000) := imul_nn (235323467799785253/25600000000000000) (592987412969793487/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3050451/1048576) (3127341/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6033/2048) (38445/1048576) (by norm_num) hx2
  have hc2r : (-79042133/80000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1216377377/1250000000) := cos_encl2 _ (6033/2048) (isub (-79042133/80000000) (-1216377377/1250000000) (imul_py (-9808939237/10000000000) (-2450586601/2500000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-17831847/2500000000) (17831847/2500000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (792245387/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (92202737/400000000) := sin_encl2 _ (6033/2048) (iadd (792245387/5000000000) (92202737/400000000) (imul_nn (486031453/2500000000) (1945433387/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-179817519/5000000000) (179817519/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-79042133/80000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1216377377/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (792245387/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (92202737/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-45897213/78125000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5540785507/10000000000) := imul_px (-45897213/78125000) (-5540785507/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (902199811/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (274120451/2000000000) := imul_nn (902199811/10000000000) (274120451/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (32227787/78125000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4459214493/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (902199811/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (274120451/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (372978872002506931/25600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1879725625912657289/128000000000000000) := imul_nn (372978872002506931/25600000000000000) (1879725625912657289/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2100383/1048576) (2221921/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4221/2048) (60769/1048576) (by norm_num) hx3
  have hc3r : (-521964659/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4189178577/10000000000) := cos_encl2 _ (4221/2048) (isub (-521964659/1000000000) (-4189178577/10000000000) (imul_py (-4708366019/10000000000) (-1175114787/2500000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-511280571/10000000000) (511280571/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (426726057/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (568442013/625000000) := sin_encl2 _ (4221/2048) (iadd (426726057/500000000) (568442013/625000000) (imul_nn (4403694503/5000000000) (4411102171/5000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-136433933/5000000000) (136433933/5000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-521964659/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4189178577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (426726057/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (568442013/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-143113411/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-857901989/5000000000) := imul_px (-143113411/625000000) (-857901989/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3495569611/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3989930841/10000000000) := imul_nn (3495569611/10000000000) (3989930841/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (22941777/125000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (548682103/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2198884711/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (670066637/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (470646935599886241/25600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118597482593882729/6400000000000000) := imul_nn (470646935599886241/25600000000000000) (118597482593882729/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3050451/524288) (3127341/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (6033/1024) (38445/524288) (by norm_num) hx4
  have hc4r : (893834943/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (297591131/312500000) := cos_encl2 _ (6033/1024) (isub (893834943/1000000000) (297591131/312500000) (imul_nn (4609103917/5000000000) (2310764447/2500000000) pt45.1 hd4.1 (by norm_num)) (imul_nx (-69964601/2500000000) (69964601/2500000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2247151343/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3128491733/10000000000) := sin_encl2 _ (6033/1024) (iadd (-2247151343/5000000000) (-3128491733/10000000000) (imul_py (-477065947/1250000000) (-3806266843/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-67777511/1000000000) (67777511/1000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (893834943/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (297591131/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2247151343/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3128491733/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2897900031/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (336686067/1000000000) := imul_nn (2897900031/10000000000) (336686067/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (-397244149/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1014287521/10000000000) := imul_px (-397244149/2500000000) (-1014287521/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4733242191/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1222054237/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1404396413/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (173849823/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (1092808342542120393/51200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275374826817626789/12800000000000000) := imul_nn (1092808342542120393/51200000000000000) (275374826817626789/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1307625/524288) (1396759/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2641/1024) (44567/524288) (by norm_num) hx5
  have hc5r : (-2228154751/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-996925419/1250000000) := cos_encl2 _ (2641/1024) (isub (-2228154751/2500000000) (-996925419/1250000000) (imul_py (-1057411563/1250000000) (-2107182463/2500000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-906653/20000000) (906653/20000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4594603383/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (756503987/1250000000) := sin_encl2 _ (2641/1024) (iadd (4594603383/10000000000) (756503987/1250000000) (imul_nn (2656841953/5000000000) (5332951373/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-719080523/10000000000) (719080523/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2228154751/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-996925419/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4594603383/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (756503987/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2665495909/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2156945903/10000000000) := imul_px (-2665495909/10000000000) (-2156945903/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1242609371/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (904990231/5000000000) := imul_nn (1242609371/10000000000) (904990231/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1033873141/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1976662641/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4051402197/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6156226037/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (1216604679605215159/51200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (613140090370144979/25600000000000000) := imul_nn (1216604679605215159/51200000000000000) (613140090370144979/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5150869/1048576) (5349227/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5127/1024) (99179/1048576) (by norm_num) hx6
  have hc6r : (247998369/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (761448933/2000000000) := cos_encl2 _ (5127/1024) (isub (247998369/1250000000) (761448933/2000000000) (imul_nn (1444562543/5000000000) (2902106531/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-452569067/5000000000) (452569067/5000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-984412207/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9252327677/10000000000) := sin_encl2 _ (5127/1024) (iadd (-984412207/1000000000) (-9252327677/10000000000) (imul_py (-2392406969/2500000000) (-9526821871/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-137247097/5000000000) (137247097/5000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247998369/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (761448933/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-984412207/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9252327677/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (462690617/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (496555257/5000000000) := imul_nn (462690617/10000000000) (496555257/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2567815307/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2157758751/10000000000) := imul_px (-2567815307/10000000000) (-2157758751/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2530436899/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1236608949/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (148358689/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1999233643/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (1321272991207923341/51200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (832363066258791261/32000000000000000) := imul_nn (1321272991207923341/51200000000000000) (832363066258791261/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (352923/524288) (460645/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1589/2048) (53861/524288) (by norm_num) hx7
  have hc7r : (6380915867/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7857532771/10000000000) := cos_encl2 _ (1589/2048) (isub (6380915867/10000000000) (7857532771/10000000000) (imul_nn (887548863/1250000000) (3569028867/5000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-719475037/10000000000) (719475037/10000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1558293963/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3868370991/5000000000) := sin_encl2 _ (1589/2048) (iadd (1558293963/2500000000) (3868370991/5000000000) (imul_nn (1741620173/2500000000) (3501718571/5000000000) pt54.2 hd7.1 (by norm_num)) (imul_px (-18332621/250000000) (18332621/250000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (6380915867/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7857532771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1558293963/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3868370991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1312926993/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1825840989/10000000000) := imul_nn (1312926993/10000000000) (1825840989/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (256505649/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1797773047/10000000000) := imul_nn (256505649/2000000000) (1797773047/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (960840973/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1354455357/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (553223027/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5796240333/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1693069197/10000000000) (-720630729/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (733668819/200000000) (77479431327/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (9190488951/10000000000) (12780886923/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1380651897/312500000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (89539687521/10000000000) := iadd (1380651897/312500000) (89539687521/10000000000) (iadd (34990371753/10000000000) (38379400299/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (50969610989/10000000000) (90526293587/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-362265021/2500000000) (-518646587/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (1795539543/2000000000) (12584411329/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (38903846247/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (20749413989/2500000000) := isub (38903846247/10000000000) (20749413989/2500000000) (isub (6436032197/1250000000) (91975353671/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-57057531/1250000000) (-246173811/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (8504264437/5000000000) (12015584701/5000000000) hT hi7 (by norm_num)
  have hY := iadd (8276034313/5000000000) (23784995591/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (435291713/250000000) (12203179423/5000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-224721631/5000000000) (-48094809/2000000000) hM hi7 (by norm_num)
  have hYI := isub (3530428513/2000000000) (6213950527/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-894424133301/5000000000) (-1760138092041/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3395/512) (8555/1024) hT h2s (by norm_num)
  have g1 := imul_py (-326615248827/10000000000) (-57773320311/2500000000) hw hr7 (by norm_num)
  have g2 := imul_nn (8504264437/10000000000) (15019480877/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-31811098439/1000000000) (-216073800367/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (435291713/500000000) (15253974279/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-321594319887/10000000000) (-112871340907/5000000000) hw hi7 (by norm_num)
  have hZI := isub (117224258037/5000000000) (168424147083/5000000000) g3 g4 (by norm_num)
  have hPR2 : (28501327379/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (78691346061/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5853399791/2000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (15636336683/2000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (28501327379/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5853399791/2000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (3/4) (13/16) (1711/128) (974623/4194304) (28501327379/10000000000) (5853399791/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3395/256) ≤ t) (h4 : t ≤ (1711/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3395/256) ≤ t ∧ t ≤ (1711/128) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (235323467799785253/25600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592987412969793487/64000000000000000) := imul_nn (235323467799785253/25600000000000000) (592987412969793487/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3050451/1048576) (3127341/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6033/2048) (38445/1048576) (by norm_num) hx2
  have hc2r : (-79042133/80000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1216377377/1250000000) := cos_encl2 _ (6033/2048) (isub (-79042133/80000000) (-1216377377/1250000000) (imul_py (-9808939237/10000000000) (-2450586601/2500000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-17831847/2500000000) (17831847/2500000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (792245387/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (92202737/400000000) := sin_encl2 _ (6033/2048) (iadd (792245387/5000000000) (92202737/400000000) (imul_nn (486031453/2500000000) (1945433387/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-179817519/5000000000) (179817519/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-79042133/80000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1216377377/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (792245387/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (92202737/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1406442293/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1061174813/2000000000) := imul_px (-1406442293/2500000000) (-1061174813/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (863949447/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1312493213/10000000000) := imul_nn (863949447/10000000000) (1312493213/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1093557707/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (938825187/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (863949447/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1312493213/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (372978872002506931/25600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1879725625912657289/128000000000000000) := imul_nn (372978872002506931/25600000000000000) (1879725625912657289/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2100383/1048576) (2221921/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4221/2048) (60769/1048576) (by norm_num) hx3
  have hc3r : (-521964659/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4189178577/10000000000) := cos_encl2 _ (4221/2048) (isub (-521964659/1000000000) (-4189178577/10000000000) (imul_py (-4708366019/10000000000) (-1175114787/2500000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-511280571/10000000000) (511280571/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (426726057/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (568442013/625000000) := sin_encl2 _ (4221/2048) (iadd (426726057/500000000) (568442013/625000000) (imul_nn (4403694503/5000000000) (4411102171/5000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-136433933/5000000000) (136433933/5000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-521964659/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4189178577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (426726057/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (568442013/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2137864677/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-800972517/5000000000) := imul_px (-2137864677/10000000000) (-800972517/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1631803647/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1862581429/5000000000) := imul_nn (1631803647/5000000000) (1862581429/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2236366151/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3092180901/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4127556741/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5037656071/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (470646935599886241/25600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118597482593882729/6400000000000000) := imul_nn (470646935599886241/25600000000000000) (118597482593882729/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3050451/524288) (3127341/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (6033/1024) (38445/524288) (by norm_num) hx4
  have hc4r : (893834943/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (297591131/312500000) := cos_encl2 _ (6033/1024) (isub (893834943/1000000000) (297591131/312500000) (imul_nn (4609103917/5000000000) (2310764447/2500000000) pt45.1 hd4.1 (by norm_num)) (imul_nx (-69964601/2500000000) (69964601/2500000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2247151343/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3128491733/10000000000) := sin_encl2 _ (6033/1024) (iadd (-2247151343/5000000000) (-3128491733/10000000000) (imul_py (-477065947/1250000000) (-3806266843/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-67777511/1000000000) (67777511/1000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (893834943/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (297591131/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2247151343/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3128491733/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1328693017/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1543712557/5000000000) := imul_nn (1328693017/5000000000) (1543712557/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1457098089/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-465052877/5000000000) := imul_px (-1457098089/10000000000) (-465052877/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (978750437/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1235921203/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (667614663/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4107550317/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (1092808342542120393/51200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275374826817626789/12800000000000000) := imul_nn (1092808342542120393/51200000000000000) (275374826817626789/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1307625/524288) (1396759/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2641/1024) (44567/524288) (by norm_num) hx5
  have hc5r : (-2228154751/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-996925419/1250000000) := cos_encl2 _ (2641/1024) (isub (-2228154751/2500000000) (-996925419/1250000000) (imul_py (-1057411563/1250000000) (-2107182463/2500000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-906653/20000000) (906653/20000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4594603383/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (756503987/1250000000) := sin_encl2 _ (2641/1024) (iadd (4594603383/10000000000) (756503987/1250000000) (imul_nn (2656841953/5000000000) (5332951373/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-719080523/10000000000) (719080523/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2228154751/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-996925419/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4594603383/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (756503987/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1205209153/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1950534549/10000000000) := imul_px (-1205209153/5000000000) (-1950534549/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (44947859/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1636772363/10000000000) := imul_nn (44947859/400000000) (1636772363/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2483333879/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2114535733/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3794155127/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (143608067/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (1216604679605215159/51200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (613140090370144979/25600000000000000) := imul_nn (1216604679605215159/51200000000000000) (613140090370144979/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5150869/1048576) (5349227/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5127/1024) (99179/1048576) (by norm_num) hx6
  have hc6r : (247998369/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (761448933/2000000000) := cos_encl2 _ (5127/1024) (isub (247998369/1250000000) (761448933/2000000000) (imul_nn (1444562543/5000000000) (2902106531/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-452569067/5000000000) (452569067/5000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-984412207/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9252327677/10000000000) := sin_encl2 _ (5127/1024) (iadd (-984412207/1000000000) (-9252327677/10000000000) (imul_py (-2392406969/2500000000) (-9526821871/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-137247097/5000000000) (137247097/5000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247998369/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (761448933/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-984412207/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9252327677/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (413671977/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (443949149/5000000000) := imul_nn (413671977/10000000000) (443949149/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1147887777/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1929160209/10000000000) := imul_px (-1147887777/5000000000) (-1929160209/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (90531433/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1279242441/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1498379573/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3815162471/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-959431831/10000000000) (-90531433/2500000000) hM hS6 (by norm_num)
  have e2 := imul_nn (19871088477/10000000000) (50997992093/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (1241015931/5000000000) (1331847447/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (5348422127/2500000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (55963256149/10000000000) := iadd (5348422127/2500000000) (55963256149/10000000000) (iadd (9455828323/5000000000) (50635866361/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38419276879/10000000000) (17099873567/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-178835741/2500000000) (-93648723/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (-3443663331/2500000000) (-5787480627/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (50181535579/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (20722372639/2500000000) := isub (50181535579/10000000000) (20722372639/2500000000) (isub (1544262973/400000000) (4319677327/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-166480931/10000000000) (-51708997/10000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-30688062289/10000000000) (-5116796023/2000000000) hT hi6 (by norm_num)
  have hY := iadd (-1542727161/500000000) (-3204461139/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5486001413/10000000000) (11868703031/10000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (120572513/5000000000) (430457917/10000000000) hM hi6 (by norm_num)
  have hYI := isub (631942937/1250000000) (2325511601/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-894228820801/5000000000) (-1759747467041/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (82885742187/10000000000) (5133/512) hT h2s (by norm_num)
  have g1 := imul_py (-158796849603/10000000000) (-72795821371/10000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-23016046717/10000000000) (-3997496893/2500000000) hwi hi6 (by norm_num)
  have hZ := iadd (-568165301/31250000) (-88785808943/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3428750883/10000000000) (8901527273/10000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (33948347913/1000000000) (25661858331/625000000) hw hi6 (by norm_num)
  have hZI := isub (-407160982413/10000000000) (-330581951857/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7921588487/2500000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (17539347881/2500000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (38712742931/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (7577030281/1000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7921588487/2500000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (38712742931/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (13/16) (7/8) (1711/128) (1956331/8388608) (7921588487/2500000000) (38712742931/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (421/32) ≤ t) (h4 : t ≤ (3395/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (421/32) ≤ t ∧ t ≤ (3395/256) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2r : (145907481507672447/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (235323467800403143/25600000000000000) := imul_nn (145907481507672447/16000000000000000) (235323467800403143/25600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1486869/524288) (1525227/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5883/2048) (19179/524288) (by norm_num) hx2
  have hc2r : (-19018581/19531250) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1907319643/2000000000) := cos_encl2 _ (5883/2048) (isub (-19018581/19531250) (-1907319643/2000000000) (imul_py (-4820140467/5000000000) (-9633830753/10000000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-48616269/5000000000) (48616269/5000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1151786871/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (3010655171/10000000000) := sin_encl2 _ (5883/2048) (iadd (1151786871/5000000000) (3010655171/10000000000) (imul_nn (2656225239/10000000000) (1329001837/5000000000) pt21.2 hd2.1 (by norm_num)) (imul_nx (-352651497/10000000000) (352651497/10000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-19018581/19531250) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1907319643/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1151786871/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3010655171/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2654709047/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-476829797/1000000000) := imul_px (-2654709047/5000000000) (-476829797/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (287946649/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1641571751/10000000000) := imul_nn (287946649/2500000000) (1641571751/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2345290953/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (523170203/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (287946649/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1641571751/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3r : (231257886764440969/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (745957744006250321/51200000000000000) := imul_nn (231257886764440969/16000000000000000) (745957744006250321/51200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (247365/131072) (262587/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (249/128) (7611/131072) (by norm_num) hx3
  have hc3r : (-4198646513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1555815849/5000000000) := cos_encl2 _ (249/128) (isub (-4198646513/10000000000) (-1555815849/5000000000) (imul_py (-1829111409/5000000000) (-3652055393/10000000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-108084739/2000000000) (108084739/2000000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9078733573/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9519270457/10000000000) := sin_encl2 _ (249/128) (iadd (9078733573/10000000000) (9519270457/10000000000) (imul_nn (371646271/400000000) (1861369451/2000000000) pt24.2 hd3.1 (by norm_num)) (imul_nx (-106211601/5000000000) (106211601/5000000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4198646513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1555815849/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9078733573/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9519270457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-100347927/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1037210133/10000000000) := imul_px (-100347927/625000000) (-1037210133/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3026243261/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (364017901/1000000000) := imul_nn (3026243261/10000000000) (364017901/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (1542507537/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4194491897/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4178029857/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5281750761/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4r : (291814963015540659/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (47064693560050481/2560000000000000) := imul_nn (291814963015540659/16000000000000000) (47064693560050481/2560000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5947477/1048576) (6100907/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5883/1024) (76715/1048576) (by norm_num) hx4
  have hc4r : (4094543703/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8961937997/10000000000) := cos_encl2 _ (5883/1024) (isub (4094543703/5000000000) (8961937997/10000000000) (imul_nn (8564022109/10000000000) (4293501647/5000000000) pt27.1 hd4.1 (by norm_num)) (imul_nx (-374934703/10000000000) (374934703/10000000000) pt27.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5753015251/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4482830281/10000000000) := sin_encl2 _ (5883/1024) (iadd (-5753015251/10000000000) (-4482830281/10000000000) (imul_py (-1281195107/2500000000) (-319441569/625000000) pt27.2 hd4.1 (by norm_num)) (imul_px (-628234823/10000000000) (628234823/10000000000) pt27.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4094543703/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8961937997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5753015251/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4482830281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (16378167/80000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (21315213/80000000) := imul_nn (16378167/80000000) (21315213/80000000) hp4 hc4 (by norm_num)
  have hi4 : (-855191321/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-224141407/2000000000) := imul_px (-855191321/5000000000) (-224141407/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (5132285949/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3429446761/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (493529443/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2080521863/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (677573361134363307/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (109280834254335821/5120000000000000) := imul_nn (677573361134363307/32000000000000000) (109280834254335821/5120000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2437529/1048576) (2615911/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (4935/2048) (89191/1048576) (by norm_num) hx5
  have hc5r : (-800734773/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3421766009/5000000000) := cos_encl2 _ (4935/2048) (isub (-800734773/1000000000) (-3421766009/5000000000) (imul_py (-7438895091/10000000000) (-7411984657/10000000000) pt30.1 hd5.1 (by norm_num)) (imul_px (-568452639/10000000000) (568452639/10000000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (6026103981/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3657886231/5000000000) := sin_encl2 _ (4935/2048) (iadd (6026103981/10000000000) (3657886231/5000000000) (imul_nn (3329425097/5000000000) (6683026249/10000000000) pt30.2 hd5.1 (by norm_num)) (imul_nx (-632746213/10000000000) (632746213/10000000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-800734773/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3421766009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (6026103981/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3657886231/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1958349533/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-684352753/5000000000) := imul_px (-1958349533/10000000000) (-684352753/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (241044001/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (894605809/5000000000) := imul_nn (241044001/2000000000) (894605809/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (99185513/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (343136751/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (183643361/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (371890959/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-343136751/5000000000) (0) hM hS5 (by norm_num)
  have e2 := imul_nn (48321159363/10000000000) (78910612863/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-1958349533/2000000000) (-684352753/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (9460784549/2500000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (72067085333/10000000000) := iadd (9460784549/2500000000) (72067085333/10000000000) (iadd (47634885861/10000000000) (78910612863/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (41757100973/10000000000) (72809329353/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-371890959/5000000000) (0) hM hI5 (by norm_num)
  have f3 := icmul (241044001/400000000) (894605809/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (32811042883/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (33763505623/5000000000) := isub (32811042883/10000000000) (33763505623/5000000000) (isub (41757100973/10000000000) (73553111271/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (61198423/2500000000) hM hr5 (by norm_num)
  have u2 := imul_nn (1585617569/1000000000) (23728021263/10000000000) hT hi5 (by norm_num)
  have hY := iadd (1585617569/1000000000) (4794562991/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-25971080721/10000000000) (-18007031813/10000000000) hT hr5 (by norm_num)
  have v2 := imul_py (-223651453/10000000000) (0) hM hi5 (by norm_num)
  have hYI := isub (-25971080721/10000000000) (-444584509/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-879990921021/5000000000) (-177241/1024) hm hsq (by norm_num)
  have hwi := imul_nn (1263/128) (3395/256) hT h2s (by norm_num)
  have g1 := imul_nx (236905012293/10000000000) (172332980923/5000000000) hw hr5 (by norm_num)
  have g2 := imul_nn (1486516471/1250000000) (23728021263/10000000000) hwi hi5 (by norm_num)
  have hZ := iadd (248797144061/10000000000) (368393983109/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-25971080721/10000000000) (-13505273859/10000000000) hwi hr5 (by norm_num)
  have g4 := imul_py (-157448997963/5000000000) (-208607811431/10000000000) hw hi5 (by norm_num)
  have hZI := isub (18263673071/1000000000) (301392722067/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6000669957/2000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (70278897207/10000000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (22373339287/5000000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (42767881821/5000000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6000669957/2000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (22373339287/5000000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (7/8) (1) (3395/256) (1025797/4194304) (6000669957/2000000000) (22373339287/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3395/256) ≤ t) (h4 : t ≤ (1711/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3395/256) ≤ t ∧ t ≤ (1711/128) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2r : (235323467799785253/25600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592987412969793487/64000000000000000) := imul_nn (235323467799785253/25600000000000000) (592987412969793487/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3050451/1048576) (3127341/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6033/2048) (38445/1048576) (by norm_num) hx2
  have hc2r : (-79042133/80000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1216377377/1250000000) := cos_encl2 _ (6033/2048) (isub (-79042133/80000000) (-1216377377/1250000000) (imul_py (-9808939237/10000000000) (-2450586601/2500000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-17831847/2500000000) (17831847/2500000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (792245387/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (92202737/400000000) := sin_encl2 _ (6033/2048) (iadd (792245387/5000000000) (92202737/400000000) (imul_nn (486031453/2500000000) (1945433387/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-179817519/5000000000) (179817519/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-79042133/80000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1216377377/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (792245387/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (92202737/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5387254821/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4865508347/10000000000) := imul_px (-5387254821/10000000000) (-4865508347/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (396122599/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1256847761/10000000000) := imul_nn (396122599/5000000000) (1256847761/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4612745179/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5134491653/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (396122599/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1256847761/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3r : (372978872002506931/25600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1879725625912657289/128000000000000000) := imul_nn (372978872002506931/25600000000000000) (1879725625912657289/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2100383/1048576) (2221921/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4221/2048) (60769/1048576) (by norm_num) hx3
  have hc3r : (-521964659/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4189178577/10000000000) := cos_encl2 _ (4221/2048) (isub (-521964659/1000000000) (-4189178577/10000000000) (imul_py (-4708366019/10000000000) (-1175114787/2500000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-511280571/10000000000) (511280571/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (426726057/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (568442013/625000000) := sin_encl2 _ (4221/2048) (iadd (426726057/500000000) (568442013/625000000) (imul_nn (4403694503/5000000000) (4411102171/5000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-136433933/5000000000) (136433933/5000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-521964659/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4189178577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (426726057/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (568442013/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1995998333/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-349098069/2500000000) := imul_px (-1995998333/10000000000) (-349098069/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2844839193/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (695593031/2000000000) := imul_nn (2844839193/10000000000) (695593031/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (1308373423/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3738099377/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3637084391/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1183703229/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4r : (470646935599886241/25600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118597482593882729/6400000000000000) := imul_nn (470646935599886241/25600000000000000) (118597482593882729/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3050451/524288) (3127341/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (6033/1024) (38445/524288) (by norm_num) hx4
  have hc4r : (893834943/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (297591131/312500000) := cos_encl2 _ (6033/1024) (isub (893834943/1000000000) (297591131/312500000) (imul_nn (4609103917/5000000000) (2310764447/2500000000) pt45.1 hd4.1 (by norm_num)) (imul_nx (-69964601/2500000000) (69964601/2500000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2247151343/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3128491733/10000000000) := sin_encl2 _ (6033/1024) (iadd (-2247151343/5000000000) (-3128491733/10000000000) (imul_py (-477065947/1250000000) (-3806266843/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-67777511/1000000000) (67777511/1000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (893834943/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (297591131/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2247151343/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3128491733/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2234586291/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (88474423/312500000) := imul_nn (2234586291/10000000000) (88474423/312500000) hp4 hc4 (by norm_num)
  have hi4 : (-83510309/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2444133/31250000) := imul_px (-83510309/625000000) (-2444133/31250000) hp4 hs4 (by norm_num)
  have hS4 : (4851333137/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6569280913/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2300919447/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (988172589/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (1092808342542120393/51200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275374826817626789/12800000000000000) := imul_nn (1092808342542120393/51200000000000000) (275374826817626789/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1307625/524288) (1396759/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2641/1024) (44567/524288) (by norm_num) hx5
  have hc5r : (-2228154751/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-996925419/1250000000) := cos_encl2 _ (2641/1024) (isub (-2228154751/2500000000) (-996925419/1250000000) (imul_py (-1057411563/1250000000) (-2107182463/2500000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-906653/20000000) (906653/20000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4594603383/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (756503987/1250000000) := sin_encl2 _ (2641/1024) (iadd (4594603383/10000000000) (756503987/1250000000) (imul_nn (2656841953/5000000000) (5332951373/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-719080523/10000000000) (719080523/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2228154751/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-996925419/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4594603383/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (756503987/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2179750881/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-199384953/1250000000) := imul_px (-2179750881/10000000000) (-199384953/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (459460037/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (370034943/2500000000) := imul_nn (459460037/5000000000) (370034943/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (166973891/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4974201289/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3219839521/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (339551883/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6r : (1216604679605215159/51200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (613140090370144979/25600000000000000) := imul_nn (1216604679605215159/51200000000000000) (613140090370144979/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5150869/1048576) (5349227/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5127/1024) (99179/1048576) (by norm_num) hx6
  have hc6r : (247998369/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (761448933/2000000000) := cos_encl2 _ (5127/1024) (isub (247998369/1250000000) (761448933/2000000000) (imul_nn (1444562543/5000000000) (2902106531/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-452569067/5000000000) (452569067/5000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-984412207/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9252327677/10000000000) := sin_encl2 _ (5127/1024) (iadd (-984412207/1000000000) (-9252327677/10000000000) (imul_py (-2392406969/2500000000) (-9526821871/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-137247097/5000000000) (137247097/5000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247998369/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (761448933/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-984412207/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9252327677/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (20666511/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (793832177/10000000000) := imul_nn (20666511/625000000) (793832177/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1026277733/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-771026571/5000000000) := imul_px (-1026277733/5000000000) (-771026571/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (93820201/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2884016733/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (233456811/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1945388493/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-90125523/1250000000) (0) hM hS6 (by norm_num)
  have e2 := imul_nn (7740096419/5000000000) (52008745493/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (61999533/312500000) (2381496531/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1674317371/1000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (11354347711/2000000000) := iadd (1674317371/1000000000) (11354347711/2000000000) (iadd (7379594327/5000000000) (52008745493/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39814947799/10000000000) (77102384847/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-121586781/2500000000) (0) hM hI6 (by norm_num)
  have f3 := icmul (-3078833199/2500000000) (-2313079713/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (49067266651/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (89904064767/10000000000) := isub (49067266651/10000000000) (89904064767/10000000000) (isub (39814947799/10000000000) (77588731971/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-99229023/10000000000) (0) hM hr6 (by norm_num)
  have u2 := imul_px (-27436893769/10000000000) (-10225137533/5000000000) hT hi6 (by norm_num)
  have hY := iadd (-3442015349/1250000000) (-10225137533/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2192587651/5000000000) (5305651777/5000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (0) (128284717/5000000000) hM hi6 (by norm_num)
  have hYI := isub (1032151467/2500000000) (5305651777/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-894033508301/5000000000) (-1758731842041/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10185/1024) (1711/128) hT h2s (by norm_num)
  have g1 := imul_py (-70971256621/5000000000) (-11630992307/2000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-27436893769/10000000000) (-153377063/100000000) hwi hi6 (by norm_num)
  have hZ := iadd (-169379407011/10000000000) (-14698533567/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3288881477/10000000000) (5305651777/5000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (54241159259/2000000000) (367010672851/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-181860895687/5000000000) (-260594492741/10000000000) g3 g4 (by norm_num)
  have hPR2 : (12307909739/5000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (34759534227/5000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (38709923327/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (84220393879/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12307909739/5000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (38709923327/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (7/8) (1) (1711/128) (3498145/16777216) (12307909739/5000000000) (38709923327/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (1711/128) ≤ t) (h4 : t ≤ (3449/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1711/128) ≤ t ∧ t ≤ (3449/256) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (592987412968236477/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1195332312877158233/128000000000000000) := imul_nn (592987412968236477/64000000000000000) (1195332312877158233/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3126601/1048576) (3203767/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3091/1024) (38583/1048576) (by norm_num) hx2
  have hc2r : (-9969562173/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4936263441/5000000000) := cos_encl2 _ (3091/1024) (isub (-9969562173/10000000000) (-4936263441/5000000000) (imul_py (-4962201867/5000000000) (-9917685321/10000000000) pt77.1 hd2.1 (by norm_num)) (imul_px (-45158439/10000000000) (45158439/10000000000) pt77.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (861272323/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1592452243/10000000000) := sin_encl2 _ (3091/1024) (iadd (861272323/10000000000) (1592452243/10000000000) (imul_nn (613223437/5000000000) (306819423/2500000000) pt77.2 hd2.1 (by norm_num)) (imul_nx (-365174551/10000000000) (365174551/10000000000) pt77.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9969562173/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4936263441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (861272323/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1592452243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5927938729/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2810679631/5000000000) := imul_px (-5927938729/10000000000) (-2810679631/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (6130043/125000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (118359753/1250000000) := imul_nn (6130043/125000000) (118359753/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (4072061271/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2189320369/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (6130043/125000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (118359753/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (939862812954770779/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3789113783619377551/256000000000000000) := imul_nn (939862812954770779/64000000000000000) (3789113783619377551/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2221573/1048576) (2343419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2229/1024) (60923/1048576) (by norm_num) hx3
  have hc3r : (-1234617581/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-520835167/1000000000) := cos_encl2 _ (2229/1024) (isub (-1234617581/2000000000) (-520835167/1000000000) (imul_py (-5695526373/10000000000) (-2842956601/5000000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-119390383/2500000000) (119390383/2500000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7874761207/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4275231341/5000000000) := sin_encl2 _ (2229/1024) (iadd (7874761207/10000000000) (4275231341/5000000000) (imul_nn (8205675279/10000000000) (821954861/1000000000) pt78.2 hd3.1 (by norm_num)) (imul_nx (-41364259/1250000000) (41364259/1250000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1234617581/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-520835167/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7874761207/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4275231341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1354040587/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2133236947/10000000000) := imul_px (-1354040587/5000000000) (-2133236947/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3225345103/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3751015273/10000000000) := imul_nn (3225345103/10000000000) (3751015273/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1363980097/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2245403791/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3715748543/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4697893297/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (1185974825937268569/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239066462575278511/12800000000000000) := imul_nn (1185974825937268569/64000000000000000) (239066462575278511/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6254215/1048576) (6407545/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12365/2048) (76665/1048576) (by norm_num) hx4
  have hc4r : (379850489/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9877704259/10000000000) := cos_encl2 _ (12365/2048) (isub (379850489/400000000) (9877704259/10000000000) (imul_nn (9674020293/10000000000) (9699946191/10000000000) pt79.1 hd4.1 (by norm_num)) (imul_nx (-44439517/2500000000) (44439517/2500000000) pt79.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3140460299/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1715569147/10000000000) := sin_encl2 _ (12365/2048) (iadd (-3140460299/10000000000) (-1715569147/10000000000) (imul_py (-48625277/200000000) (-606191399/2500000000) pt79.2 hd4.1 (by norm_num)) (imul_px (-709196449/10000000000) (709196449/10000000000) pt79.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (379850489/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9877704259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3140460299/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1715569147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3078780799/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (698459449/2000000000) := imul_nn (3078780799/10000000000) (698459449/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-277580209/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-556204243/10000000000) := imul_px (-277580209/2500000000) (-556204243/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (69418139/156250000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1434425259/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2605427707/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2070844527/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (2753748268173148737/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (555095135998828051/25600000000000000) := imul_nn (2753748268173148737/128000000000000000) (555095135998828051/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2793511/1048576) (2971609/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2815/1024) (89049/1048576) (by norm_num) hx5
  have hc5r : (-9564179427/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2220271983/2500000000) := cos_encl2 _ (2815/1024) (isub (-9564179427/10000000000) (-2220271983/2500000000) (imul_py (-4619646111/5000000000) (-9205975137/10000000000) pt80.1 hd5.1 (by norm_num)) (imul_px (-64977441/2000000000) (64977441/2000000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (75680097/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (230513489/500000000) := sin_encl2 _ (2815/1024) (iadd (75680097/250000000) (230513489/500000000) (imul_nn (381183917/1000000000) (382563449/1000000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-78463529/1000000000) (78463529/1000000000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9564179427/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2220271983/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (75680097/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (230513489/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-357544751/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1200944039/5000000000) := imul_px (-357544751/1250000000) (-1200944039/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (163741311/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1378792837/10000000000) := imul_nn (163741311/2000000000) (1378792837/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (197800361/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1667906479/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1712067131/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5520481891/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (3065700451847604031/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1235955681874126261/51200000000000000) := imul_nn (3065700451847604031/128000000000000000) (1235955681874126261/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5349023/1048576) (5547361/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (10641/2048) (99169/1048576) (by norm_num) hx6
  have hc6r : (1894930233/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5485407227/10000000000) := cos_encl2 _ (10641/2048) (isub (1894930233/5000000000) (5485407227/10000000000) (imul_nn (1156810093/2500000000) (4648027321/10000000000) pt81.1 hd6.1 (by norm_num)) (imul_nx (-418689953/5000000000) (418689953/5000000000) pt81.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9293729499/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8374958223/10000000000) := sin_encl2 _ (10641/2048) (iadd (-9293729499/10000000000) (-8374958223/10000000000) (imul_py (-1106767831/1250000000) (-4407272537/5000000000) pt81.2 hd6.1 (by norm_num)) (imul_px (-439586851/10000000000) (439586851/10000000000) pt81.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1894930233/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5485407227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9293729499/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8374958223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (883842949/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (715427569/5000000000) := imul_nn (883842949/10000000000) (715427569/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2424246743/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-4882863/25000000) := imul_px (-2424246743/10000000000) (-4882863/25000000) hp6 hs6 (by norm_num)
  have hS6 : (2466245837/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (74479189/156250000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (999887519/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3567336691/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (3329452265032042469/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1677861026023711899/64000000000000000) := imul_nn (3329452265032042469/128000000000000000) (1677861026023711899/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (14395/16384) (17765/16384) hx7r (by norm_num)
  have hd7 := dtrig _ (1005/1024) (1685/16384) (by norm_num) hx7
  have hc7r : (292117259/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1282632429/2000000000) := cos_encl2 _ (1005/1024) (isub (292117259/625000000) (1282632429/2000000000) (imul_nn (5528821917/10000000000) (1389554093/2500000000) pt82.1 hd7.1 (by norm_num)) (imul_px (-854945773/10000000000) (854945773/10000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (7697422091/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4442323137/5000000000) := sin_encl2 _ (1005/1024) (iadd (7697422091/10000000000) (4442323137/5000000000) (imul_nn (413452631/500000000) (1662603149/2000000000) pt82.2 hd7.1 (by norm_num)) (imul_px (-571630529/10000000000) (571630529/10000000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (292117259/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1282632429/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (7697422091/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4442323137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (961689243/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (745107571/5000000000) := imul_nn (961689243/10000000000) (745107571/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (791904599/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2064509537/10000000000) := imul_nn (791904599/5000000000) (2064509537/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (85698377/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3128441619/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2583696717/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1407961557/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp84 rp85 h1 h2
  have hx8r : (3557924477812599611/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7171993877256827423/256000000000000000) := imul_nn (3557924477812599611/128000000000000000) (7171993877256827423/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2792925/1048576) (3023395/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (355/128) (115235/1048576) (by norm_num) hx8
  have hc8r : (-9725441219/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8878076389/10000000000) := cos_encl2 _ (355/128) (isub (-9725441219/10000000000) (-8878076389/10000000000) (imul_py (-2332482209/2500000000) (-2318397193/2500000000) pt83.1 hd8.1 (by norm_num)) (imul_px (-395512383/10000000000) (395512383/10000000000) pt83.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2551887407/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (924855237/2000000000) := sin_encl2 _ (355/128) (iadd (2551887407/10000000000) (924855237/2000000000) (imul_nn (3577215423/10000000000) (3598948169/10000000000) pt83.2 hd8.1 (by norm_num)) (imul_nx (-64083001/625000000) (64083001/625000000) pt83.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9725441219/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8878076389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2551887407/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (924855237/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2044523789/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1638920379/10000000000) := imul_px (-2044523789/10000000000) (-1638920379/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (471086313/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (97213509/1000000000) := imul_nn (471086313/10000000000) (97213509/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (1383411291/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4617962859/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (305478303/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3301990659/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp87 rp88 h1 h2
  have hx9r : (939862812955167731/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7578227567235695839/256000000000000000) := imul_nn (939862812955167731/32000000000000000) (7578227567235695839/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (555479/131072) (585897/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (8917/2048) (15209/131072) (by norm_num) hx9
  have hc9r : (-459425461/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2397379077/10000000000) := cos_encl2 _ (8917/2048) (isub (-459425461/1000000000) (-2397379077/10000000000) (imul_py (-1753811853/5000000000) (-3484009981/10000000000) pt86.1 hd9.1 (by norm_num)) (imul_nx (-135828863/1250000000) (135828863/1250000000) pt86.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4885826867/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8894592401/10000000000) := sin_encl2 _ (8917/2048) (iadd (-4885826867/5000000000) (-8894592401/10000000000) (imul_py (-4682322499/5000000000) (-9301601137/10000000000) pt86.2 hd9.1 (by norm_num)) (imul_nx (-12719023/312500000) (12719023/312500000) pt86.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-459425461/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2397379077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4885826867/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8894592401/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-110520667/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-402174203/10000000000) := imul_px (-110520667/1250000000) (-402174203/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-470139241/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1492119309/10000000000) := imul_px (-470139241/2500000000) (-1492119309/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (99849191/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (263486791/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (587113033/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5111862009/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-263486791/2500000000) (-11701077/1250000000) hM hS9 (by norm_num)
  have e2 := imul_nn (15696099991/10000000000) (13774071929/2000000000) hT hI9 (by norm_num)
  have e3 := icmul (-994686003/1250000000) (-3619567827/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (6684664803/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (32578591601/5000000000) := iadd (6684664803/10000000000) (32578591601/5000000000) (iadd (14642152827/10000000000) (68776751029/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6673514289/10000000000) (11359574277/2000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1277965503/10000000000) (-220167387/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-4231253169/2500000000) (-13429073781/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (20322755457/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (18750212391/2500000000) := isub (20322755457/10000000000) (18750212391/2500000000) (isub (1723420419/2500000000) (7259479611/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (75407663/10000000000) (110520667/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-5067219507/2000000000) (-797817543/400000000) hT hi9 (by norm_num)
  have hY := iadd (-1578793117/625000000) (-19724397241/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11912055641/10000000000) (-5375937979/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (27977237/1000000000) (470139241/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-6191097441/5000000000) (-5655710349/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1817155914307/10000000000) (-1788223266601/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1711/256) (84204101563/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (71917726703/10000000000) (80333313477/5000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-98969131/62500000) (-9972719287/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (56082665743/10000000000) (150693907667/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-930629347/1250000000) (-2687968989/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (266824246489/10000000000) (341726520933/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-349171555709/10000000000) (-134756107739/5000000000) g3 g4 (by norm_num)
  have hPR2 : (3413229473/2000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (39591421049/5000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1991754067/1000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (78696463529/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3413229473/2000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1991754067/1000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (3/4) (13/16) (3449/256) (3228779/16777216) (3413229473/2000000000) (1991754067/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (1711/128) ≤ t) (h4 : t ≤ (3449/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1711/128) ≤ t ∧ t ≤ (3449/256) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (592987412968236477/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1195332312877158233/128000000000000000) := imul_nn (592987412968236477/64000000000000000) (1195332312877158233/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3126601/1048576) (3203767/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3091/1024) (38583/1048576) (by norm_num) hx2
  have hc2r : (-9969562173/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4936263441/5000000000) := cos_encl2 _ (3091/1024) (isub (-9969562173/10000000000) (-4936263441/5000000000) (imul_py (-4962201867/5000000000) (-9917685321/10000000000) pt77.1 hd2.1 (by norm_num)) (imul_px (-45158439/10000000000) (45158439/10000000000) pt77.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (861272323/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1592452243/10000000000) := sin_encl2 _ (3091/1024) (iadd (861272323/10000000000) (1592452243/10000000000) (imul_nn (613223437/5000000000) (306819423/2500000000) pt77.2 hd2.1 (by norm_num)) (imul_nx (-365174551/10000000000) (365174551/10000000000) pt77.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9969562173/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4936263441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (861272323/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1592452243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5676613563/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-672878969/1250000000) := imul_px (-5676613563/10000000000) (-672878969/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (93922383/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1813467/20000000) := imul_nn (93922383/2000000000) (1813467/20000000) hp2 hs2 (by norm_num)
  have hS2 : (4323386437/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (577121031/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (93922383/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1813467/20000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (939862812954770779/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3789113783619377551/256000000000000000) := imul_nn (939862812954770779/64000000000000000) (3789113783619377551/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2221573/1048576) (2343419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2229/1024) (60923/1048576) (by norm_num) hx3
  have hc3r : (-1234617581/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-520835167/1000000000) := cos_encl2 _ (2229/1024) (isub (-1234617581/2000000000) (-520835167/1000000000) (imul_py (-5695526373/10000000000) (-2842956601/5000000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-119390383/2500000000) (119390383/2500000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7874761207/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4275231341/5000000000) := sin_encl2 _ (2229/1024) (iadd (7874761207/10000000000) (4275231341/5000000000) (imul_nn (8205675279/10000000000) (821954861/1000000000) pt78.2 hd3.1 (by norm_num)) (imul_nx (-41364259/1250000000) (41364259/1250000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1234617581/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-520835167/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7874761207/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4275231341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-505675101/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-199167759/1000000000) := imul_px (-505675101/2000000000) (-199167759/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (15056573/50000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1751050749/5000000000) := imul_nn (15056573/50000000) (1751050749/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (448752733/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1312645329/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (696185303/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2204417499/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (1185974825937268569/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239066462575278511/12800000000000000) := imul_nn (1185974825937268569/64000000000000000) (239066462575278511/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6254215/1048576) (6407545/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12365/2048) (76665/1048576) (by norm_num) hx4
  have hc4r : (379850489/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9877704259/10000000000) := cos_encl2 _ (12365/2048) (isub (379850489/400000000) (9877704259/10000000000) (imul_nn (9674020293/10000000000) (9699946191/10000000000) pt79.1 hd4.1 (by norm_num)) (imul_nx (-44439517/2500000000) (44439517/2500000000) pt79.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3140460299/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1715569147/10000000000) := sin_encl2 _ (12365/2048) (iadd (-3140460299/10000000000) (-1715569147/10000000000) (imul_py (-48625277/200000000) (-606191399/2500000000) pt79.2 hd4.1 (by norm_num)) (imul_px (-709196449/10000000000) (709196449/10000000000) pt79.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (379850489/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9877704259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3140460299/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1715569147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (705813607/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (320245097/1000000000) := imul_nn (705813607/2500000000) (320245097/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (-63635549/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-255020769/5000000000) := imul_px (-63635549/625000000) (-255020769/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (57728317/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1456935407/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2462757731/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (194939673/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (2753748268173148737/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (555095135998828051/25600000000000000) := imul_nn (2753748268173148737/128000000000000000) (555095135998828051/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2793511/1048576) (2971609/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2815/1024) (89049/1048576) (by norm_num) hx5
  have hc5r : (-9564179427/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2220271983/2500000000) := cos_encl2 _ (2815/1024) (isub (-9564179427/10000000000) (-2220271983/2500000000) (imul_py (-4619646111/5000000000) (-9205975137/10000000000) pt80.1 hd5.1 (by norm_num)) (imul_px (-64977441/2000000000) (64977441/2000000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (75680097/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (230513489/500000000) := sin_encl2 _ (2815/1024) (iadd (75680097/250000000) (230513489/500000000) (imul_nn (381183917/1000000000) (382563449/1000000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-78463529/1000000000) (78463529/1000000000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9564179427/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2220271983/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (75680097/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (230513489/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1293316429/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-543009177/2500000000) := imul_px (-1293316429/5000000000) (-543009177/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (370179757/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1246847719/10000000000) := imul_nn (370179757/5000000000) (1246847719/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1015816251/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (91392623/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (640623449/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5145641179/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (3065700451847604031/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1235955681874126261/51200000000000000) := imul_nn (3065700451847604031/128000000000000000) (1235955681874126261/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5349023/1048576) (5547361/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (10641/2048) (99169/1048576) (by norm_num) hx6
  have hc6r : (1894930233/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5485407227/10000000000) := cos_encl2 _ (10641/2048) (isub (1894930233/5000000000) (5485407227/10000000000) (imul_nn (1156810093/2500000000) (4648027321/10000000000) pt81.1 hd6.1 (by norm_num)) (imul_nx (-418689953/5000000000) (418689953/5000000000) pt81.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9293729499/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8374958223/10000000000) := sin_encl2 _ (10641/2048) (iadd (-9293729499/10000000000) (-8374958223/10000000000) (imul_py (-1106767831/1250000000) (-4407272537/5000000000) pt81.2 hd6.1 (by norm_num)) (imul_px (-439586851/10000000000) (439586851/10000000000) pt81.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1894930233/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5485407227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9293729499/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8374958223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (395103171/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (159908417/1250000000) := imul_nn (395103171/5000000000) (159908417/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1083708473/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1746223947/10000000000) := imul_px (-1083708473/5000000000) (-1746223947/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (705459711/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (154217883/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1035700299/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (212463577/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7r : (3329452265032042469/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1677861026023711899/64000000000000000) := imul_nn (3329452265032042469/128000000000000000) (1677861026023711899/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (14395/16384) (17765/16384) hx7r (by norm_num)
  have hd7 := dtrig _ (1005/1024) (1685/16384) (by norm_num) hx7
  have hc7r : (292117259/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1282632429/2000000000) := cos_encl2 _ (1005/1024) (isub (292117259/625000000) (1282632429/2000000000) (imul_nn (5528821917/10000000000) (1389554093/2500000000) pt82.1 hd7.1 (by norm_num)) (imul_px (-854945773/10000000000) (854945773/10000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (7697422091/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4442323137/5000000000) := sin_encl2 _ (1005/1024) (iadd (7697422091/10000000000) (4442323137/5000000000) (imul_nn (413452631/500000000) (1662603149/2000000000) pt82.2 hd7.1 (by norm_num)) (imul_px (-571630529/10000000000) (571630529/10000000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (292117259/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1282632429/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (7697422091/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4442323137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (212890409/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (164945481/1250000000) := imul_nn (212890409/2500000000) (164945481/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1402439677/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (914046593/5000000000) := imul_nn (1402439677/10000000000) (914046593/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (22958753/62500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (781817013/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (304767497/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2613755209/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-14659069/125000000) (-22958753/500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (3259107421/1000000000) (35214225453/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (1490232863/2500000000) (1154618367/1250000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (18689640071/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (39603111391/5000000000) := iadd (18689640071/5000000000) (39603111391/5000000000) (iadd (3141834869/1000000000) (34984637923/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (24551516489/5000000000) (84265214933/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-245039551/2500000000) (-304767497/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (9817077739/10000000000) (6398326151/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (36611148173/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (37714147699/5000000000) := isub (36611148173/10000000000) (37714147699/5000000000) (isub (1976312019/400000000) (85245373137/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-123709111/5000000000) (-26611301/2500000000) hM hr7 (by norm_num)
  have u2 := imul_nn (18746674119/10000000000) (1539329443/625000000) hT hi7 (by norm_num)
  have hY := iadd (18499255897/10000000000) (6130706471/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1422873007/1250000000) (142224241/80000000) hT hr7 (by norm_num)
  have v2 := imul_py (-342767473/10000000000) (-175304959/10000000000) hM hi7 (by norm_num)
  have hYI := isub (2311657803/2000000000) (9060398799/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1816765289307/10000000000) (-1787832641601/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8555/1024) (10347/1024) hT h2s (by norm_num)
  have g1 := imul_py (-29966722451/1250000000) (-152244968917/10000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (2929167831/2500000000) (4617988329/2500000000) hwi hi7 (by norm_num)
  have hZ := iadd (-57004277071/2500000000) (-133773015601/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1422873007/2000000000) (6666761297/5000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-66424324919/2000000000) (-250732743241/10000000000) hw hi7 (by norm_num)
  have hZI := isub (64461777069/2500000000) (345455147189/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4480675563/2000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (34182029467/5000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6124071561/2000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (9220214021/1250000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4480675563/2000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6124071561/2000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (13/16) (7/8) (3449/256) (1726029/8388608) (4480675563/2000000000) (6124071561/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (3449/256) ≤ t) (h4 : t ≤ (6925/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3449/256) ≤ t ∧ t ≤ (6925/512) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (1195332312874019643/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (96000884507675509/10240000000000000) := imul_nn (1195332312874019643/128000000000000000) (96000884507675509/10240000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (800941/262144) (810579/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6295/2048) (4819/262144) (by norm_num) hx2
  have hc2r : (-4994724003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9962831113/10000000000) := cos_encl2 _ (6295/2048) (isub (-4994724003/5000000000) (-9962831113/10000000000) (imul_py (-1995396491/2000000000) (-1246912083/1250000000) pt91.1 hd2.1 (by norm_num)) (imul_px (-12465551/10000000000) (12465551/10000000000) pt91.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (247289693/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (34460329/400000000) := sin_encl2 _ (6295/2048) (iadd (247289693/5000000000) (34460329/400000000) (imul_nn (169496629/2500000000) (135620219/2000000000) pt91.2 hd2.1 (by norm_num)) (imul_nx (-18340713/1000000000) (18340713/1000000000) pt91.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4994724003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9962831113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (247289693/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (34460329/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5939762919/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1418194491/2500000000) := imul_px (-5939762919/10000000000) (-1418194491/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (281610619/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (256127997/5000000000) := imul_nn (281610619/10000000000) (256127997/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (4060237081/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1081805509/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (281610619/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (256127997/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (1894556891806548461/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (304315603961312723/20480000000000000) := imul_nn (1894556891806548461/128000000000000000) (304315603961312723/20480000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (292887/131072) (300521/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1159/512) (3817/131072) (by norm_num) hx3
  have hc3r : (-6611586691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6160750871/10000000000) := cos_encl2 _ (1159/512) (isub (-6611586691/10000000000) (-6160750871/10000000000) (imul_py (-3193761513/5000000000) (-798101817/1250000000) pt92.1 hd3.1 (by norm_num)) (imul_px (-44812733/2000000000) (44812733/2000000000) pt92.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (234526507/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7880137963/10000000000) := sin_encl2 _ (1159/512) (iadd (234526507/312500000) (7880137963/10000000000) (imul_nn (7690861831/10000000000) (1923531089/2500000000) pt92.2 hd3.1 (by norm_num)) (imul_nx (-186013607/10000000000) (186013607/10000000000) pt92.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6611586691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6160750871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (234526507/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7880137963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2900446863/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2523320661/10000000000) := imul_px (-2900446863/10000000000) (-2523320661/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (24590689/80000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3456949519/10000000000) := imul_nn (24590689/80000000) (3456949519/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (579895109/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (14431211/80000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (419430843/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3969205513/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (2390664625749643071/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (19200176901522803/1024000000000000) := imul_nn (2390664625749643071/128000000000000000) (19200176901522803/1024000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (800941/131072) (810579/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (6295/1024) (4819/131072) (by norm_num) hx4
  have hc4r : (615724487/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9957783213/10000000000) := cos_encl2 _ (6295/1024) (isub (615724487/625000000) (9957783213/10000000000) (imul_nn (9901339223/10000000000) (4954017891/5000000000) pt93.1 hd4.1 (by norm_num)) (imul_nx (-49747431/10000000000) (49747431/10000000000) pt93.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-429339977/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493943337/5000000000) := sin_encl2 _ (6295/1024) (iadd (-429339977/2500000000) (-493943337/5000000000) (imul_py (-676540273/5000000000) (-338041509/2500000000) pt93.2 hd4.1 (by norm_num)) (imul_px (-182139681/5000000000) (182139681/5000000000) pt93.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (615724487/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9957783213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-429339977/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-493943337/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3193982109/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1760304721/5000000000) := imul_nn (3193982109/10000000000) (1760304721/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-75897333/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-320282491/10000000000) := imul_px (-75897333/1250000000) (-320282491/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4353772327/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5324510817/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (34353351/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1824461511/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (5550951359981992983/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (44581430174449223/2048000000000000) := imul_nn (5550951359981992983/256000000000000000) (44581430174449223/2048000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1485751/524288) (1530441/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5891/2048) (22345/524288) (by norm_num) hx5
  have hc5r : (-9762267713/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47650739/50000000) := cos_encl2 _ (5891/2048) (isub (-9762267713/10000000000) (-47650739/50000000) (imul_py (-1930118037/2000000000) (-602614083/625000000) pt94.1 hd5.1 (by norm_num)) (imul_px (-13959691/1250000000) (13959691/1250000000) pt94.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1103320501/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3031631453/10000000000) := sin_encl2 _ (5891/2048) (iadd (1103320501/5000000000) (3031631453/10000000000) (imul_nn (2617946311/10000000000) (10235649/39062500) pt94.2 hd5.1 (by norm_num)) (imul_nx (-411305309/10000000000) (411305309/10000000000) pt94.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9762267713/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-47650739/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1103320501/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3031631453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-364950031/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1288713081/5000000000) := imul_px (-364950031/1250000000) (-1288713081/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (149196381/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (45333483/500000000) := imul_nn (149196381/2500000000) (45333483/500000000) hp5 hs5 (by norm_num)
  have hS5 : (1434172079/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (549416931/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (836263401/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2277796341/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (6179778409364340329/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (99263474595283553/4096000000000000) := imul_nn (6179778409364340329/256000000000000000) (99263474595283553/4096000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2773541/524288) (2823131/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10931/2048) (24795/524288) (by norm_num) hx6
  have hc6r : (54610151/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246920767/2000000000) := cos_encl2 _ (10931/2048) (isub (54610151/100000000) (1246920767/2000000000) (imul_nn (2922268917/5000000000) (5851081101/10000000000) pt95.1 hd6.1 (by norm_num)) (imul_nx (-191761367/5000000000) (191761367/5000000000) pt95.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2096566621/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1955942653/2500000000) := sin_encl2 _ (10931/2048) (iadd (-2096566621/2500000000) (-1955942653/2500000000) (imul_py (-4054776503/5000000000) (-810048409/1000000000) pt95.2 hd6.1 (by norm_num)) (imul_px (-138356739/5000000000) (138356739/5000000000) pt95.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (54610151/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1246920767/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2096566621/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1955942653/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1273577151/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1626281251/10000000000) := imul_nn (1273577151/10000000000) (1626281251/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1093768611/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1824601343/10000000000) := imul_px (-1093768611/5000000000) (-1824601343/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (270774923/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2186682953/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (578758191/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2730991339/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (6711444104088553171/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (134754277822142127/5120000000000000) := imul_nn (6711444104088553171/256000000000000000) (134754277822142127/5120000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (568241/524288) (622159/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2325/2048) (26959/524288) (by norm_num) hx7
  have hc7r : (1873623961/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2342609667/5000000000) := cos_encl2 _ (2325/2048) (isub (1873623961/5000000000) (2342609667/5000000000) (imul_nn (4213444813/10000000000) (4219022443/10000000000) pt96.1 hd7.1 (by norm_num)) (imul_px (-466196891/10000000000) (466196891/10000000000) pt96.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (552342767/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9283356301/10000000000) := sin_encl2 _ (2325/2048) (iadd (552342767/625000000) (9283356301/10000000000) (imul_nn (90544273/100000000) (9066413273/10000000000) pt96.2 hd7.1 (by norm_num)) (imul_px (-54235757/2500000000) (54235757/2500000000) pt96.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1873623961/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2342609667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (552342767/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9283356301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (771027709/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (17010877/156250000) := imul_nn (771027709/10000000000) (17010877/156250000) hp7 hc7 (by norm_num)
  have hi7 : (2841229/15625000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (53928927/250000000) := imul_nn (2841229/15625000) (53928927/250000000) hp7 hs7 (by norm_num)
  have hS7 : (3478776939/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2731031017/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1487951471/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4888148419/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1365515509/10000000000) (-163067669/2500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (4009331737/1000000000) (41321323/6250000) hT hI7 (by norm_num)
  have e3 := icmul (5397193963/10000000000) (119076139/156250000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (2757812239/625000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (3654135951/500000000) := iadd (2757812239/625000000) (3654135951/500000000) (iadd (38727801861/10000000000) (16365461531/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (46868365869/10000000000) (18469130657/2500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-244407421/2000000000) (-557981801/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (19888603/15625000) (377502489/250000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (3232624811/1000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (62369853813/10000000000) := isub (3232624811/1000000000) (62369853813/10000000000) (isub (4742634767/1000000000) (75098559733/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-17010877/625000000) (-28913539/2000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (6124624263/2500000000) (29176392147/10000000000) hT hi7 (by norm_num)
  have hY := iadd (1211316151/500000000) (7257956113/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5193895641/5000000000) (3681260101/2500000000) hT hr7 (by norm_num)
  have v2 := imul_py (-53928927/1000000000) (-8523687/250000000) hM hi7 (by norm_num)
  have hYI := isub (5364369381/5000000000) (7632164837/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1831393165589/10000000000) (-908265457153/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3449/512) (84533691407/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-199383064823/10000000000) (-70029783459/5000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (6124624263/5000000000) (4558811273/2500000000) hwi hi7 (by norm_num)
  have hZ := iadd (-187133816297/10000000000) (-60912160913/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5193895641/10000000000) (9203150253/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-197530136671/5000000000) (-330315540039/10000000000) hw hi7 (by norm_num)
  have hZI := isub (2096933973/62500000) (80852684719/2000000000) g3 g4 (by norm_num)
  have hPR2 : (2738130007/1000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (11903853593/2000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (28688243221/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (61818144237/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2738130007/1000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (28688243221/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (3/4) (13/16) (6925/512) (974623/4194304) (2738130007/1000000000) (28688243221/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (6925/512) ≤ t) (h4 : t ≤ (869/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6925/512) ≤ t ∧ t ≤ (869/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (96000884507423439/10240000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (301172449953682373/32000000000000000) := imul_nn (96000884507423439/10240000000000000) (301172449953682373/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (810523/262144) (820197/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3185/1024) (4837/262144) (by norm_num) hx2
  have hc2r : (-10000883941/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4993827651/5000000000) := cos_encl2 _ (3185/1024) (isub (-10000883941/10000000000) (-4993827651/5000000000) (imul_py (-9995120369/10000000000) (-4996709437/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1440893/2500000000) (1440893/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2557601/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (99357393/2000000000) := sin_encl2 _ (3185/1024) (iadd (2557601/200000000) (99357393/2000000000) (imul_nn (7807673/250000000) (62472019/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-18442687/1000000000) (18442687/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000883941/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4993827651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2557601/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (99357393/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-371660173/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5686912713/10000000000) := imul_px (-371660173/625000000) (-5686912713/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (14562831/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (295391377/10000000000) := imul_nn (14562831/2000000000) (295391377/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (253339827/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4313087287/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (14562831/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (295391377/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (152157801980404153/10240000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (954694078853360131/64000000000000000) := imul_nn (152157801980404153/10240000000000000) (954694078853360131/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1202081/524288) (1232479/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4755/2048) (15199/524288) (by norm_num) hx3
  have hc3r : (-1407096687/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6608773897/10000000000) := cos_encl2 _ (4755/2048) (isub (-1407096687/2000000000) (-6608773897/10000000000) (imul_py (-6823562311/10000000000) (-6820695021/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-52980281/2500000000) (52980281/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (28437251/40000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (750801183/1000000000) := sin_encl2 _ (4755/2048) (iadd (28437251/40000000) (750801183/1000000000) (imul_nn (3653563201/5000000000) (3655099089/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-49453413/2500000000) (49453413/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1407096687/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6608773897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (28437251/40000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (750801183/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-77160169/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-541364391/2000000000) := imul_px (-77160169/250000000) (-541364391/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (582366537/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3293700949/10000000000) := imul_nn (582366537/2000000000) (3293700949/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (120878809/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (401566333/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (74616171/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1794546163/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (192001769014975683/10240000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (60234489990697891/3200000000000000) := imul_nn (192001769014975683/10240000000000000) (60234489990697891/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3241945/524288) (3280423/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12739/2048) (19239/524288) (by norm_num) hx4
  have hc4r : (497518433/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003272201/10000000000) := cos_encl2 _ (12739/2048) (isub (497518433/500000000) (10003272201/10000000000) (imul_nn (4986730353/5000000000) (1996036031/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-11546023/5000000000) (11546023/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-995516063/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-52527473/2000000000) := sin_encl2 _ (12739/2048) (iadd (-995516063/10000000000) (-52527473/2000000000) (imul_py (-314644279/5000000000) (-62886487/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-73245501/2000000000) (73245501/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (497518433/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10003272201/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-995516063/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-52527473/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (806501633/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1768346117/5000000000) := imul_nn (806501633/2500000000) (1768346117/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-175984111/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-42574797/5000000000) := imul_px (-175984111/5000000000) (-42574797/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1048259251/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2571478783/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1316339309/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (875985683/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (445814301743987259/20480000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (139860154590600631/6400000000000000) := imul_nn (445814301743987259/20480000000000000) (139860154590600631/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (765009/262144) (787375/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (379/128) (11183/262144) (by norm_num) hx5
  have hc5r : (-9913910439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-121895777/125000000) := cos_encl2 _ (379/128) (isub (-9913910439/10000000000) (-121895777/125000000) (imul_py (-4918630949/5000000000) (-9828310701/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-76648541/10000000000) (76648541/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (171931363/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (277049533/1250000000) := sin_encl2 _ (379/128) (iadd (171931363/1250000000) (277049533/1250000000) (imul_nn (1795106131/10000000000) (1796741037/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-419655227/10000000000) (419655227/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9913910439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-121895777/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (171931363/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (277049533/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-148247601/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2637334667/10000000000) := imul_px (-148247601/500000000) (-2637334667/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (371990363/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (82857171/1250000000) := imul_nn (371990363/10000000000) (82857171/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (153510623/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2505622899/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3004668981/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (41668001/100000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (496317372975912517/20480000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (311407795751990641/12800000000000000) := imul_nn (496317372975912517/20480000000000000) (311407795751990641/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5646255/1048576) (5745745/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11125/2048) (49745/1048576) (by norm_num) hx6
  have hc6r : (3113865709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6948633203/10000000000) := cos_encl2 _ (11125/2048) (isub (3113865709/5000000000) (6948633203/10000000000) (imul_nn (205764793/312500000) (1318378249/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-178370979/5000000000) (178370979/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3916247367/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1439717421/2000000000) := sin_encl2 _ (11125/2048) (iadd (-3916247367/5000000000) (-1439717421/2000000000) (imul_py (-7519771927/10000000000) (-938913739/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-312722807/10000000000) (312722807/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3113865709/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6948633203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3916247367/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1439717421/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1452385003/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (453133519/2500000000) := imul_nn (1452385003/10000000000) (453133519/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-2043087207/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-335760143/2000000000) := imul_px (-2043087207/10000000000) (-335760143/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2680469987/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (172726279/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (480790887/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (497599877/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (539017111288062983/20480000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (422748979882460319/16000000000000000) := imul_nn (539017111288062983/20480000000000000) (422748979882460319/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1244083/1048576) (1351757/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2535/2048) (53837/1048576) (by norm_num) hx7
  have hc7r : (2779295871/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (187702649/500000000) := cos_encl2 _ (2535/2048) (isub (2779295871/10000000000) (187702649/500000000) (imul_nn (652904037/2000000000) (1634414333/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-242612157/5000000000) (242612157/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2317590207/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923695993/2000000000) := sin_encl2 _ (2535/2048) (iadd (2317590207/2500000000) (1923695993/2000000000) (imul_nn (4719096091/5000000000) (9450648611/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-83915677/5000000000) (83915677/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2779295871/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (187702649/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2317590207/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1923695993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (571863451/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (17446453/200000000) := imul_nn (571863451/10000000000) (17446453/200000000) hp7 hc7 (by norm_num)
  have hi7 : (119215909/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2235029173/10000000000) := imul_nn (119215909/625000000) (2235029173/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1626166719/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (41523837/80000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1434518159/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2361514279/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp84 rp85 h1 h2
  have hx8r : (576005307045055577/20480000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1807034699720551763/64000000000000000) := imul_nn (576005307045055577/20480000000000000) (1807034699720551763/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3137879/1048576) (3252905/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6241/2048) (57513/1048576) (by norm_num) hx8
  have hc8r : (-2501811019/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977810941/2000000000) := cos_encl2 _ (6241/2048) (isub (-2501811019/2500000000) (-1977810941/2000000000) (imul_py (-1244454621/1250000000) (-9940661813/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-12901777/2500000000) (12901777/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (393431129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (297390667/2000000000) := sin_encl2 _ (6241/2048) (iadd (393431129/10000000000) (297390667/2000000000) (imul_nn (469742293/5000000000) (470449939/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-546053457/10000000000) (546053457/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2501811019/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1977810941/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (393431129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (297390667/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2103765589/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-365110021/2000000000) := imul_px (-2103765589/10000000000) (-365110021/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (18157151/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (312593681/10000000000) := imul_nn (18157151/2500000000) (312593681/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1148567849/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (42061619/125000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1470832461/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5035622239/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-42061619/500000000) (-215356471/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (39787167157/10000000000) (34187154107/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-2103765589/1250000000) (-365110021/250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (4423162013/2000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (53554550903/10000000000) := iadd (4423162013/2000000000) (53554550903/10000000000) (iadd (38945934777/10000000000) (68158951743/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15534828817/10000000000) (45689433639/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-31472639/250000000) (-137890543/2500000000) hM hI8 (by norm_num)
  have f3 := icmul (18157151/312500000) (312593681/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (13585641541/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (46367310367/10000000000) := isub (13585641541/10000000000) (46367310367/10000000000) (isub (16086390989/10000000000) (46948339199/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (85572661/2500000000) (262970699/5000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (982330239/10000000000) (169777443/400000000) hT hi8 (by norm_num)
  have hY := iadd (1324620883/10000000000) (4770377473/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-28565192139/10000000000) (-987651131/400000000) hT hr8 (by norm_num)
  have v2 := imul_py (-78148421/10000000000) (-13617863/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-7137893569/2500000000) (-12306564927/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1845686035157/10000000000) (-457692041397/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (6925/1024) (4345/512) hT h2s (by norm_num)
  have g1 := imul_nx (334215901691/10000000000) (388289076887/10000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (491165119/10000000000) (2652772547/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (33470706681/1000000000) (195470924717/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-17853245087/10000000000) (-12345639137/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-57694979171/10000000000) (-13296613611/10000000000) hw hi8 (by norm_num)
  have hZI := isub (-1139157869/2500000000) (22674670017/5000000000) g3 g4 (by norm_num)
  have hPR2 : (23217153273/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (28482275697/5000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6461185389/2500000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (238732369/39062500) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23217153273/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6461185389/2500000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (3/4) (13/16) (869/64) (1763489/8388608) (23217153273/10000000000) (6461185389/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

end RB2_H_c11
end EM

#print axioms EM.RB2_H_c11.tile0
#print axioms EM.RB2_H_c11.tile1
#print axioms EM.RB2_H_c11.tile2
#print axioms EM.RB2_H_c11.tile3
#print axioms EM.RB2_H_c11.tile4
#print axioms EM.RB2_H_c11.tile5
#print axioms EM.RB2_H_c11.tile6
#print axioms EM.RB2_H_c11.tile7
#print axioms EM.RB2_H_c11.tile8
#print axioms EM.RB2_H_c11.tile9
