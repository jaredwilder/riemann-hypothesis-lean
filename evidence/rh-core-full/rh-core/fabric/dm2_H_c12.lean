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
namespace RB2_H_c12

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

theorem pt0 : ((-624225279/625000000) ≤ Real.cos (1583/512) ∧ Real.cos (1583/512) ≤ (-9987604463/10000000000)) ∧ ((24887601/500000000) ≤ Real.sin (1583/512) ∧ Real.sin (1583/512) ≤ (497752021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 14 16 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 13 16 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-132203271/200000000) ≤ Real.cos (587/256) ∧ Real.cos (587/256) ≤ (-6610163549/10000000000)) ∧ ((937964367/1250000000) ≤ Real.sin (587/256) ∧ Real.sin (587/256) ≤ (7503714937/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 14 16 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 13 16 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1990089717/2000000000) ≤ Real.cos (1583/256) ∧ Real.cos (1583/256) ≤ (4975224293/5000000000)) ∧ ((-994270061/10000000000) ≤ Real.sin (1583/256) ∧ Real.sin (1583/256) ≤ (-49713503/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 14 16 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 13 16 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9753163021/10000000000) ≤ Real.cos (2989/1024) ∧ Real.cos (2989/1024) ≤ (-487658151/500000000)) ∧ ((2208123887/10000000000) ≤ Real.sin (2989/1024) ∧ Real.sin (2989/1024) ≤ (138007743/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 14 16 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 13 16 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((622847097/1000000000) ≤ Real.cos (2757/512) ∧ Real.cos (2757/512) ≤ (6228470971/10000000000)) ∧ ((-3911717953/5000000000) ≤ Real.sin (2757/512) ∧ Real.sin (2757/512) ≤ (-1564687181/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 14 16 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 13 16 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((937212881/2500000000) ≤ Real.cos (1215/1024) ∧ Real.cos (1215/1024) ≤ (149954061/400000000)) ∧ ((9270712607/10000000000) ≤ Real.sin (1215/1024) ∧ Real.sin (1215/1024) ≤ (289709769/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 14 16 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 13 16 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1977864717/2000000000) ≤ Real.cos (6129/2048) ∧ Real.cos (6129/2048) ≤ (-154520681/156250000)) ∧ ((1483670797/10000000000) ≤ Real.sin (6129/2048) ∧ Real.sin (6129/2048) ≤ (741835399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 14 16 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 8 (by norm_num) (13/16) 13 16 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-4962201867/5000000000) ≤ Real.cos (3091/1024) ∧ Real.cos (3091/1024) ≤ (-9924403733/10000000000)) ∧ ((1227277691/10000000000) ≤ Real.sin (3091/1024) ∧ Real.sin (3091/1024) ≤ (306819423/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-5695526373/10000000000) ≤ Real.cos (2229/1024) ∧ Real.cos (2229/1024) ≤ (-1423881593/2500000000)) ∧ ((8219548609/10000000000) ≤ Real.sin (2229/1024) ∧ Real.sin (2229/1024) ≤ (821954861/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((969994619/1000000000) ≤ Real.cos (12365/2048) ∧ Real.cos (12365/2048) ≤ (9699946191/10000000000)) ∧ ((-48625277/200000000) ≤ Real.sin (12365/2048) ∧ Real.sin (12365/2048) ≤ (-2431263849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4619646111/5000000000) ≤ Real.cos (2815/1024) ∧ Real.cos (2815/1024) ≤ (-9239292221/10000000000)) ∧ ((3825634489/10000000000) ≤ Real.sin (2815/1024) ∧ Real.sin (2815/1024) ≤ (382563449/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((116200683/250000000) ≤ Real.cos (10641/2048) ∧ Real.cos (10641/2048) ≤ (4648027321/10000000000)) ∧ ((-1106767831/1250000000) ≤ Real.sin (10641/2048) ∧ Real.sin (10641/2048) ≤ (-8854142647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 8 8 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((7:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3056747/16777216) :=
  rpow_hi 7 (by norm_num) (7/8) 7 8 (3056747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt38 : ((-4999962027/5000000000) ≤ Real.cos (3213/1024) ∧ Real.cos (3213/1024) ≤ (-9999924053/10000000000)) ∧ ((304479/78125000) ≤ Real.sin (3213/1024) ∧ Real.sin (3213/1024) ≤ (38973313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp39 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt41 : ((-356734983/500000000) ≤ Real.cos (1211/512) ∧ Real.cos (1211/512) ≤ (-7134699659/10000000000)) ∧ ((7006858123/10000000000) ≤ Real.sin (1211/512) ∧ Real.sin (1211/512) ≤ (1751714531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp42 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt44 : ((1249962027/1250000000) ≤ Real.cos (3213/512) ∧ Real.cos (3213/512) ≤ (9999696217/10000000000)) ∧ ((-77946033/10000000000) ≤ Real.sin (3213/512) ∧ Real.sin (3213/512) ≤ (-4871627/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt47 : ((-9931994079/10000000000) ≤ Real.cos (6195/2048) ∧ Real.cos (6195/2048) ≤ (-4965997039/5000000000)) ∧ ((582128343/5000000000) ≤ Real.sin (6195/2048) ∧ Real.sin (6195/2048) ≤ (1164256687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp48 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((7107337427/10000000000) ≤ Real.cos (5635/1024) ∧ Real.cos (5635/1024) ≤ (1776834357/2500000000)) ∧ ((-3517305599/5000000000) ≤ Real.sin (5635/1024) ∧ Real.sin (5635/1024) ≤ (-7034611197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((506145183/2000000000) ≤ Real.cos (2693/2048) ∧ Real.cos (2693/2048) ≤ (632681479/2500000000)) ∧ ((9674472923/10000000000) ≤ Real.sin (2693/2048) ∧ Real.sin (2693/2048) ≤ (2418618231/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-9999256039/10000000000) ≤ Real.cos (6409/2048) ∧ Real.cos (6409/2048) ≤ (-4999628019/5000000000)) ∧ ((60989099/5000000000) ≤ Real.sin (6409/2048) ∧ Real.sin (6409/2048) ≤ (121978199/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((90393923/5000000000) ≤ Real.cos (1211/256) ∧ Real.cos (1211/256) ≤ (180787847/10000000000)) ∧ ((-1999673131/2000000000) ≤ Real.sin (1211/256) ∧ Real.sin (1211/256) ≤ (-4999182827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((4963690577/5000000000) ≤ Real.cos (12621/2048) ∧ Real.cos (12621/2048) ≤ (1985476231/2000000000)) ∧ ((-300739029/2500000000) ≤ Real.sin (12621/2048) ∧ Real.sin (12621/2048) ≤ (-240591223/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((3857232791/10000000000) ≤ Real.cos (1203/1024) ∧ Real.cos (1203/1024) ≤ (482154099/1250000000)) ∧ ((2306536299/2500000000) ≤ Real.sin (1203/1024) ∧ Real.sin (1203/1024) ≤ (9226145197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-1415948281/2000000000) ≤ Real.cos (1207/512) ∧ Real.cos (1207/512) ≤ (-1769935351/2500000000)) ∧ ((3531191783/5000000000) ≤ Real.sin (1207/512) ∧ Real.sin (1207/512) ≤ (7062383567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((-9542305923/10000000000) ≤ Real.cos (441/128) ∧ Real.cos (441/128) ≤ (-4771152961/5000000000)) ∧ ((-2990718589/10000000000) ≤ Real.sin (441/128) ∧ Real.sin (441/128) ≤ (-747679647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 17 32 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 16 32 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-2573130027/10000000000) ≤ Real.cos (4559/1024) ∧ Real.cos (4559/1024) ≤ (-1286565013/5000000000)) ∧ ((-9663281113/10000000000) ≤ Real.sin (4559/1024) ∧ Real.sin (4559/1024) ≤ (-1207910139/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 17 32 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 16 32 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((3135200667/5000000000) ≤ Real.cos (11039/2048) ∧ Real.cos (11039/2048) ≤ (1254080267/2000000000)) ∧ ((-3894934759/5000000000) ≤ Real.sin (11039/2048) ∧ Real.sin (11039/2048) ≤ (-7789869517/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 17 32 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 16 32 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((2499676177/2500000000) ≤ Real.cos (12835/2048) ∧ Real.cos (12835/2048) ≤ (9998704709/10000000000)) ∧ ((-32189537/2000000000) ≤ Real.sin (12835/2048) ∧ Real.sin (12835/2048) ≤ (-40236921/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 17 32 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 16 32 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((-1999799241/2000000000) ≤ Real.cos (6463/2048) ∧ Real.cos (6463/2048) ≤ (-2499749051/2500000000)) ∧ ((-141685911/10000000000) ≤ Real.sin (6463/2048) ∧ Real.sin (6463/2048) ≤ (-14168591/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-1466713801/2000000000) ≤ Real.cos (4903/2048) ∧ Real.cos (4903/2048) ≤ (-1833392251/2500000000)) ∧ ((6798438471/10000000000) ≤ Real.sin (4903/2048) ∧ Real.sin (4903/2048) ≤ (849804809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((9995990067/10000000000) ≤ Real.cos (29/1024) ∧ Real.cos (29/1024) ≤ (2498997517/2500000000)) ∧ ((283165269/10000000000) ≤ Real.sin (29/1024) ∧ Real.sin (29/1024) ≤ (28316527/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((-2493119283/2500000000) ≤ Real.cos (3141/1024) ∧ Real.cos (3141/1024) ≤ (-9972477131/10000000000)) ∧ ((741417463/10000000000) ≤ Real.sin (3141/1024) ∧ Real.sin (3141/1024) ≤ (92677183/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((3714578579/5000000000) ≤ Real.cos (5683/1024) ∧ Real.cos (5683/1024) ≤ (7429157159/10000000000)) ∧ ((-1673462427/2500000000) ≤ Real.sin (5683/1024) ∧ Real.sin (5683/1024) ≤ (-6693849707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((507903033/2500000000) ≤ Real.cos (1399/1024) ∧ Real.cos (1399/1024) ≤ (2031612133/10000000000)) ∧ ((4895726507/5000000000) ≤ Real.sin (1399/1024) ∧ Real.sin (1399/1024) ≤ (1958290603/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((-4995383013/5000000000) ≤ Real.cos (3261/1024) ∧ Real.cos (3261/1024) ≤ (-399630641/400000000)) ∧ ((-429644297/10000000000) ≤ Real.sin (3261/1024) ∧ Real.sin (3261/1024) ≤ (-53705537/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((95139451/1250000000) ≤ Real.cos (9807/2048) ∧ Real.cos (9807/2048) ≤ (761115609/10000000000)) ∧ ((-4985496541/5000000000) ≤ Real.sin (9807/2048) ∧ Real.sin (9807/2048) ≤ (-9970993081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 33 64 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 32 64 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((499099047/500000000) ≤ Real.cos (12745/2048) ∧ Real.cos (12745/2048) ≤ (9981980941/10000000000)) ∧ ((-60004709/1000000000) ≤ Real.sin (12745/2048) ∧ Real.sin (12745/2048) ≤ (-600047089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 33 64 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 32 64 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((653765733/2000000000) ≤ Real.cos (2535/2048) ∧ Real.cos (2535/2048) ≤ (1634414333/5000000000)) ∧ ((945064861/1000000000) ≤ Real.sin (2535/2048) ∧ Real.sin (2535/2048) ≤ (9450648611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 33 64 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 32 64 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((-1505270477/2000000000) ≤ Real.cos (2481/1024) ∧ Real.cos (2481/1024) ≤ (-14699907/19531250)) ∧ ((6584376947/10000000000) ≤ Real.sin (2481/1024) ∧ Real.sin (2481/1024) ≤ (1646094237/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 33 64 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 32 64 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((-1863856081/2000000000) ≤ Real.cos (3597/1024) ∧ Real.cos (3597/1024) ≤ (-2329820101/2500000000)) ∧ ((-362643251/1000000000) ≤ Real.sin (3597/1024) ∧ Real.sin (3597/1024) ≤ (-3626432509/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 33 64 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 32 64 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 34 64 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 33 64 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 34 64 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 33 64 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 18 32 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 17 32 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-1892677107/10000000000) ≤ Real.cos (9261/2048) ∧ Real.cos (9261/2048) ≤ (-946338553/5000000000)) ∧ ((-2454813809/2500000000) ≤ Real.sin (9261/2048) ∧ Real.sin (9261/2048) ≤ (-1963851047/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 18 32 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 17 32 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((3404668409/5000000000) ≤ Real.cos (11185/2048) ∧ Real.cos (11185/2048) ≤ (6809336819/10000000000)) ∧ ((-7323450833/10000000000) ≤ Real.sin (11185/2048) ∧ Real.sin (11185/2048) ≤ (-457715677/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 18 32 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 17 32 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((4991842939/5000000000) ≤ Real.cos (117/2048) ∧ Real.cos (117/2048) ≤ (9983685879/10000000000)) ∧ ((570978359/10000000000) ≤ Real.sin (117/2048) ∧ Real.sin (117/2048) ≤ (14274459/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 18 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 17 32 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((-4997323129/5000000000) ≤ Real.cos (6501/2048) ∧ Real.cos (6501/2048) ≤ (-9994646257/10000000000)) ∧ ((-327179127/10000000000) ≤ Real.sin (6501/2048) ∧ Real.sin (6501/2048) ≤ (-163589563/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((-1505913303/2000000000) ≤ Real.cos (4963/2048) ∧ Real.cos (4963/2048) ≤ (-3764783257/5000000000)) ∧ ((3290350593/5000000000) ≤ Real.sin (4963/2048) ∧ Real.sin (4963/2048) ≤ (6580701187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((4989460239/5000000000) ≤ Real.cos (133/2048) ∧ Real.cos (133/2048) ≤ (9978920479/10000000000)) ∧ ((648957687/10000000000) ≤ Real.sin (133/2048) ∧ Real.sin (133/2048) ≤ (81119711/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((-9994966657/10000000000) ≤ Real.cos (6369/2048) ∧ Real.cos (6369/2048) ≤ (-78085677/78125000)) ∧ ((158620243/5000000000) ≤ Real.sin (6369/2048) ∧ Real.sin (6369/2048) ≤ (317240487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((3868875019/5000000000) ≤ Real.cos (11463/2048) ∧ Real.cos (11463/2048) ≤ (7737750039/10000000000)) ∧ ((-6334605303/10000000000) ≤ Real.sin (11463/2048) ∧ Real.sin (11463/2048) ≤ (-3167302651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((763579647/5000000000) ≤ Real.cos (2903/2048) ∧ Real.cos (2903/2048) ≤ (305431859/2000000000)) ∧ ((4941350637/5000000000) ≤ Real.sin (2903/2048) ∧ Real.sin (2903/2048) ≤ (395308051/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt180 : ((-4976172741/5000000000) ≤ Real.cos (3317/1024) ∧ Real.cos (3317/1024) ≤ (-9952345481/10000000000)) ∧ ((-975099701/10000000000) ≤ Real.sin (3317/1024) ∧ Real.sin (3317/1024) ≤ (-9750997/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt181 : ((1334035369/10000000000) ≤ Real.cos (9925/2048) ∧ Real.cos (9925/2048) ≤ (133403537/1000000000)) ∧ ((-396424721/400000000) ≤ Real.sin (9925/2048) ∧ Real.sin (9925/2048) ≤ (-1238827253/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((9999998719/10000000000) ≤ Real.cos (12869/2048) ∧ Real.cos (12869/2048) ≤ (7812499/7812500)) ∧ ((506099/1000000000) ≤ Real.sin (12869/2048) ∧ Real.sin (12869/2048) ≤ (5060991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((2662753461/10000000000) ≤ Real.cos (2665/2048) ∧ Real.cos (2665/2048) ≤ (1331376731/5000000000)) ∧ ((9638970069/10000000000) ≤ Real.sin (2665/2048) ∧ Real.sin (2665/2048) ≤ (963897007/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((-7940754211/10000000000) ≤ Real.cos (637/256) ∧ Real.cos (637/256) ≤ (-794075421/1000000000)) ∧ ((759774047/1250000000) ≤ Real.sin (637/256) ∧ Real.sin (637/256) ≤ (6078192377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((-452594153/500000000) ≤ Real.cos (7333/2048) ∧ Real.cos (7333/2048) ≤ (-9051883059/10000000000)) ∧ ((-212505371/500000000) ≤ Real.sin (7333/2048) ∧ Real.sin (7333/2048) ≤ (-4250107419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((-150980943/1250000000) ≤ Real.cos (9403/2048) ∧ Real.cos (9403/2048) ≤ (-1207847543/10000000000)) ∧ ((-992678721/1000000000) ≤ Real.sin (9403/2048) ∧ Real.sin (9403/2048) ≤ (-9926787209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 33 64 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 32 64 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 34 64 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 33 64 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3449/256) ≤ t) (h4 : t ≤ (869/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3449/256) ≤ t ∧ t ≤ (869/64) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1195332312874019643/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (301172449953682373/32000000000000000) := imul_nn (1195332312874019643/128000000000000000) (301172449953682373/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3203545/1048576) (3280423/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1583/512) (38439/1048576) (by norm_num) hx2
  have hc2r : (-10005851201/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245330863/1250000000) := cos_encl2 _ (1583/512) (isub (-10005851201/10000000000) (-1245330863/1250000000) (imul_py (-624225279/625000000) (-9980893641/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-18246737/10000000000) (18246737/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1312891/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (863880493/10000000000) := sin_encl2 _ (1583/512) (iadd (1312891/100000000) (863880493/10000000000) (imul_nn (124354393/2500000000) (497752021/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-45766059/1250000000) (45766059/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10005851201/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1245330863/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1312891/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (863880493/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1139455267/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2716085013/5000000000) := imul_px (-1139455267/2000000000) (-2716085013/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (35792933/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (19675551/400000000) := imul_nn (35792933/5000000000) (19675551/400000000) hp2 hs2 (by norm_num)
  have hS2 : (860544733/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2283914987/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (35792933/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (19675551/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1894556891806548461/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (954694078853360131/64000000000000000) := imul_nn (1894556891806548461/128000000000000000) (954694078853360131/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2343413/1048576) (2465291/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (587/256) (60939/1048576) (by norm_num) hx3
  have hc3r : (-7046249141/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-154072879/250000000) := cos_encl2 _ (587/256) (isub (-7046249141/10000000000) (-154072879/250000000) (imul_py (-132203271/200000000) (-6599000751/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-436085591/10000000000) (436085591/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3553443587/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1971967733/2500000000) := sin_encl2 _ (587/256) (iadd (3553443587/5000000000) (1971967733/2500000000) (imul_nn (7491043169/10000000000) (7503714937/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-76831199/2000000000) (76831199/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7046249141/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-154072879/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3553443587/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1971967733/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2886005189/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1178351693/5000000000) := imul_px (-2886005189/10000000000) (-1178351693/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2717678993/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3230716937/10000000000) := imul_nn (2717678993/10000000000) (3230716937/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (354179619/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (552781647/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2789264859/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (232662857/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2390664625749643071/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (60234489990697891/3200000000000000) := imul_nn (2390664625749643071/128000000000000000) (60234489990697891/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3203545/524288) (3280423/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1583/256) (38439/524288) (by norm_num) hx4
  have hc4r : (9850808687/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10023345061/10000000000) := cos_encl2 _ (1583/256) (isub (9850808687/10000000000) (10023345061/10000000000) (imul_nn (4961852581/5000000000) (4975224293/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-2915859/400000000) (2915859/400000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1723802863/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-131032499/5000000000) := sin_encl2 _ (1583/256) (iadd (-1723802863/10000000000) (-131032499/5000000000) (imul_py (-994270061/10000000000) (-4957989/50000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-364766401/5000000000) (364766401/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9850808687/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10023345061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1723802863/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-131032499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (732165419/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3249669181/10000000000) := imul_nn (732165419/2500000000) (3249669181/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-558874209/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-19478089/2500000000) := imul_px (-558874209/10000000000) (-19478089/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (543172519/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5460795769/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (44607813/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (911173339/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5550951359981992983/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (139860154590600631/6400000000000000) := imul_nn (5550951359981992983/256000000000000000) (139860154590600631/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1485751/524288) (1574985/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2989/1024) (44617/524288) (by norm_num) hx5
  have hc5r : (-2485268687/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-595620931/625000000) := cos_encl2 _ (2989/1024) (isub (-2485268687/2500000000) (-595620931/625000000) (imul_py (-9753163021/10000000000) (-9717846623/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-187911727/10000000000) (187911727/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (342533089/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519059879/5000000000) := sin_encl2 _ (2989/1024) (iadd (342533089/2500000000) (1519059879/5000000000) (imul_nn (1100064113/5000000000) (138007743/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-82999587/1000000000) (82999587/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2485268687/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-595620931/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (342533089/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1519059879/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2688564219/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2330724409/10000000000) := imul_px (-2688564219/10000000000) (-2330724409/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (167545789/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (410829829/5000000000) := imul_nn (167545789/5000000000) (410829829/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1656815933/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9781473/31250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (641370557/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2233176507/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6179778409364340329/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (311407795751990641/12800000000000000) := imul_nn (6179778409364340329/256000000000000000) (311407795751990641/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2773589/524288) (2872747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2757/512) (49579/524288) (by norm_num) hx6
  have hc6r : (5460803309/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (696828979/1000000000) := cos_encl2 _ (2757/512) (isub (5460803309/10000000000) (696828979/1000000000) (imul_nn (387538883/625000000) (6228470971/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-739818819/10000000000) (739818819/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8412427763/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1799865943/2500000000) := sin_encl2 _ (2757/512) (iadd (-8412427763/10000000000) (-1799865943/2500000000) (imul_py (-3911717953/5000000000) (-7788455629/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-588991857/10000000000) (588991857/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5460803309/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (696828979/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8412427763/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1799865943/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (569303467/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1625094573/10000000000) := imul_nn (569303467/5000000000) (1625094573/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-78475443/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-187640877/1250000000) := imul_px (-78475443/400000000) (-187640877/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2795422867/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4755165933/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (603596153/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1482612999/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6711444104088553171/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (422748979882460319/16000000000000000) := imul_nn (6711444104088553171/256000000000000000) (422748979882460319/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (568241/524288) (675919/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1215/1024) (53839/524288) (by norm_num) hx7
  have hc7r : (347134783/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4700858621/10000000000) := cos_encl2 _ (1215/1024) (isub (347134783/1250000000) (4700858621/10000000000) (imul_nn (46613567/125000000) (149954061/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-119000887/1250000000) (119000887/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2209215831/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1206960151/1250000000) := sin_encl2 _ (1215/1024) (iadd (2209215831/2500000000) (1206960151/1250000000) (imul_nn (2305457981/2500000000) (289709769/312500000) pt15.2 hd7.1 (by norm_num)) (imul_px (-1924843/50000000) (1924843/50000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (347134783/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4700858621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2209215831/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1206960151/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (505972609/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (241810629/2500000000) := imul_nn (505972609/10000000000) (241810629/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (201255167/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (79469613/400000000) := imul_nn (201255167/1250000000) (79469613/400000000) hp7 hs7 (by norm_num)
  have hS7 : (825348869/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5722408449/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2213637489/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4951966323/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7171993877250529549/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1807034699720551763/64000000000000000) := imul_nn (7171993877250529549/256000000000000000) (1807034699720551763/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1511447/524288) (1626601/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6129/2048) (57577/524288) (by norm_num) hx8
  have hc8r : (-125653243/125000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1208344201/1250000000) := cos_encl2 _ (6129/2048) (isub (-125653243/125000000) (-1208344201/1250000000) (imul_py (-1977864717/2000000000) (-9829689463/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-32587171/2000000000) (32587171/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (388684333/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284855251/5000000000) := sin_encl2 _ (6129/2048) (iadd (388684333/10000000000) (1284855251/5000000000) (imul_nn (1474724037/10000000000) (741835399/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-135754963/1250000000) (135754963/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-125653243/125000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1208344201/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (388684333/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1284855251/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1855681201/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1567027019/10000000000) := imul_px (-1855681201/10000000000) (-1567027019/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (6300759/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (237188639/5000000000) := imul_nn (6300759/1000000000) (237188639/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (57828571/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (415538143/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2276645079/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5426343601/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-779134019/10000000000) (-45178571/2500000000) hM hS8 (by norm_num)
  have e2 := imul_nn (3834057069/1250000000) (18419892927/2500000000) hT hI8 (by norm_num)
  have e3 := icmul (-1855681201/1250000000) (-1567027019/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (601914917/400000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (7620330159/1250000000) := iadd (601914917/400000000) (7620330159/1250000000) (iadd (29893322533/10000000000) (4593678589/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9738805731/5000000000) (352639303/62500000) hT hS8 (by norm_num)
  have f2 := imul_py (-508719713/5000000000) (-142290317/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (6300759/125000000) (237188639/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (997948367/625000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (28467833593/5000000000) := isub (997948367/625000000) (28467833593/5000000000) (isub (617568503/312500000) (28719863953/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (195878377/10000000000) (173970113/5000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (848879601/10000000000) (3220576989/5000000000) hT hi8 (by norm_num)
  have hY := iadd (522378989/5000000000) (1697273551/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6299167827/2500000000) (-21112016361/10000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-4447287/500000000) (-1968987/2500000000) hM hi8 (by norm_num)
  have hYI := isub (-157429971/62500000) (-21023070621/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1845295410157/10000000000) (-908070144653/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (42102050781/5000000000) (2607/256) hT h2s (by norm_num)
  have g1 := imul_nx (284594090363/10000000000) (85607000073/2500000000) hw hr8 (by norm_num)
  have g2 := imul_nn (2122199/40000000) (1207716371/2500000000) hwi hi8 (by norm_num)
  have hZ := iadd (285124640113/10000000000) (21703679111/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-18897503481/10000000000) (-527800409/400000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-43768310689/5000000000) (-11443062273/10000000000) hw hi8 (by norm_num)
  have hZI := isub (-931805151/1250000000) (74341611153/10000000000) g3 g4 (by norm_num)
  have hPR2 : (14623374157/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (12811508427/2000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (412516543/156250000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (70304456649/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14623374157/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (412516543/156250000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (13/16) (7/8) (869/64) (3097131/16777216) (14623374157/10000000000) (412516543/156250000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (1711/128) ≤ t) (h4 : t ≤ (3449/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1711/128) ≤ t ∧ t ≤ (3449/256) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp22 rp23 h1 h2
  have hx2r : (592987412968236477/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1195332312877158233/128000000000000000) := imul_nn (592987412968236477/64000000000000000) (1195332312877158233/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3126601/1048576) (3203767/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3091/1024) (38583/1048576) (by norm_num) hx2
  have hc2r : (-9969562173/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4936263441/5000000000) := cos_encl2 _ (3091/1024) (isub (-9969562173/10000000000) (-4936263441/5000000000) (imul_py (-4962201867/5000000000) (-9917685321/10000000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-45158439/10000000000) (45158439/10000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (861272323/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1592452243/10000000000) := sin_encl2 _ (3091/1024) (iadd (861272323/10000000000) (1592452243/10000000000) (imul_nn (613223437/5000000000) (306819423/2500000000) pt21.2 hd2.1 (by norm_num)) (imul_nx (-365174551/10000000000) (365174551/10000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9969562173/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4936263441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (861272323/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1592452243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-217437743/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-617032783/1250000000) := imul_px (-217437743/400000000) (-617032783/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (215318029/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (868290943/10000000000) := imul_nn (215318029/5000000000) (868290943/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (182562257/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (632967217/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (215318029/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (868290943/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3r : (939862812954770779/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3789113783619377551/256000000000000000) := imul_nn (939862812954770779/64000000000000000) (3789113783619377551/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2221573/1048576) (2343419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2229/1024) (60923/1048576) (by norm_num) hx3
  have hc3r : (-1234617581/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-520835167/1000000000) := cos_encl2 _ (2229/1024) (isub (-1234617581/2000000000) (-520835167/1000000000) (imul_py (-5695526373/10000000000) (-2842956601/5000000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-119390383/2500000000) (119390383/2500000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7874761207/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4275231341/5000000000) := sin_encl2 _ (2229/1024) (iadd (7874761207/10000000000) (4275231341/5000000000) (imul_nn (8205675279/10000000000) (821954861/1000000000) pt24.2 hd3.1 (by norm_num)) (imul_nx (-41364259/1250000000) (41364259/1250000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1234617581/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-520835167/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7874761207/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4275231341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-590148823/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-868058249/5000000000) := imul_px (-590148823/2500000000) (-868058249/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2624919307/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3269705901/10000000000) := imul_nn (2624919307/10000000000) (3269705901/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2203461133/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1663810619/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (611111073/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1034499211/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4r : (1185974825937268569/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239066462575278511/12800000000000000) := imul_nn (1185974825937268569/64000000000000000) (239066462575278511/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6254215/1048576) (6407545/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12365/2048) (76665/1048576) (by norm_num) hx4
  have hc4r : (379850489/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9877704259/10000000000) := cos_encl2 _ (12365/2048) (isub (379850489/400000000) (9877704259/10000000000) (imul_nn (9674020293/10000000000) (9699946191/10000000000) pt27.1 hd4.1 (by norm_num)) (imul_nx (-44439517/2500000000) (44439517/2500000000) pt27.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3140460299/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1715569147/10000000000) := sin_encl2 _ (12365/2048) (iadd (-3140460299/10000000000) (-1715569147/10000000000) (imul_py (-48625277/200000000) (-606191399/2500000000) pt27.2 hd4.1 (by norm_num)) (imul_px (-709196449/10000000000) (709196449/10000000000) pt27.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (379850489/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9877704259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3140460299/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1715569147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (296758053/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2936660719/10000000000) := imul_nn (296758053/1250000000) (2936660719/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-186732993/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-214446041/5000000000) := imul_px (-186732993/2000000000) (-214446041/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4577525557/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6264281957/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2652363/12500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1854552381/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp31 rp32 h1 h2
  have hx5r : (2753748268173148737/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (555095135998828051/25600000000000000) := imul_nn (2753748268173148737/128000000000000000) (555095135998828051/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2793511/1048576) (2971609/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2815/1024) (89049/1048576) (by norm_num) hx5
  have hc5r : (-9564179427/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2220271983/2500000000) := cos_encl2 _ (2815/1024) (isub (-9564179427/10000000000) (-2220271983/2500000000) (imul_py (-4619646111/5000000000) (-9205975137/10000000000) pt30.1 hd5.1 (by norm_num)) (imul_px (-64977441/2000000000) (64977441/2000000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (75680097/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (230513489/500000000) := sin_encl2 _ (2815/1024) (iadd (75680097/250000000) (230513489/500000000) (imul_nn (381183917/1000000000) (382563449/1000000000) pt30.2 hd5.1 (by norm_num)) (imul_nx (-78463529/1000000000) (78463529/1000000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9564179427/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2220271983/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (75680097/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (230513489/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2339102403/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1776216421/10000000000) := imul_px (-2339102403/10000000000) (-1776216421/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (605440379/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (563764681/5000000000) := imul_nn (605440379/10000000000) (563764681/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1119211577/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8765753/19531250) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2727330779/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1209158531/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp34 rp35 h1 h2
  have hx6r : (3065700451847604031/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1235955681874126261/51200000000000000) := imul_nn (3065700451847604031/128000000000000000) (1235955681874126261/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5349023/1048576) (5547361/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (10641/2048) (99169/1048576) (by norm_num) hx6
  have hc6r : (1894930233/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5485407227/10000000000) := cos_encl2 _ (10641/2048) (isub (1894930233/5000000000) (5485407227/10000000000) (imul_nn (1156810093/2500000000) (4648027321/10000000000) pt33.1 hd6.1 (by norm_num)) (imul_nx (-418689953/5000000000) (418689953/5000000000) pt33.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9293729499/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8374958223/10000000000) := sin_encl2 _ (10641/2048) (iadd (-9293729499/10000000000) (-8374958223/10000000000) (imul_py (-1106767831/1250000000) (-4407272537/5000000000) pt33.2 hd6.1 (by norm_num)) (imul_px (-439586851/10000000000) (439586851/10000000000) pt33.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1894930233/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5485407227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9293729499/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8374958223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (78955351/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (57186931/500000000) := imul_nn (78955351/1250000000) (57186931/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1937795483/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1395825039/10000000000) := imul_px (-1937795483/10000000000) (-1395825039/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1435032981/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1407951039/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (12336489/156250000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (688161817/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-4399847/62500000) (0) hM hS6 (by norm_num)
  have e2 := imul_nn (10553866339/10000000000) (1854273521/400000000) hT hI6 (by norm_num)
  have e3 := icmul (236866053/625000000) (171560793/250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (13639747667/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (10643853949/2000000000) := iadd (13639747667/10000000000) (10643853949/2000000000) (iadd (9849890819/10000000000) (1854273521/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38364709851/10000000000) (37937680731/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-26881321/625000000) (0) hM hI6 (by norm_num)
  have f3 := icmul (-5813386449/5000000000) (-4187475117/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (9347932017/2000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (10991529437/1250000000) := isub (9347932017/2000000000) (10991529437/1250000000) (isub (38364709851/10000000000) (38152731299/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-4467729/312500000) (0) hM hr6 (by norm_num)
  have u2 := imul_px (-13053626213/5000000000) (-18658255013/10000000000) hT hi6 (by norm_num)
  have hY := iadd (-13125109877/5000000000) (-18658255013/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8443287847/10000000000) (3852299317/2500000000) hT hr6 (by norm_num)
  have v2 := imul_nx (0) (60556109/2500000000) hM hi6 (by norm_num)
  have hYI := isub (8201063411/10000000000) (3852299317/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1816374664307/10000000000) (-1786817016601/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5133/512) (3449/256) hT h2s (by norm_num)
  have g1 := imul_py (-51936446299/2500000000) (-56431505887/5000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-13053626213/5000000000) (-699684563/500000000) hwi hi6 (by norm_num)
  have hZ := iadd (-116926518811/5000000000) (-63428351517/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1266493177/2000000000) (3852299317/2500000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (62352098297/2500000000) (351976261993/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-86410949027/2500000000) (-2924989949/125000000) g3 g4 (by norm_num)
  have hPR2 : (19720916317/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (64582480969/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (34234453171/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (80581714959/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19720916317/10000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (34234453171/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (7/8) (1) (3449/256) (3498145/16777216) (19720916317/10000000000) (34234453171/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3449/256) ≤ t) (h4 : t ≤ (869/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3449/256) ≤ t ∧ t ≤ (869/64) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp22 rp23 h1 h2
  have hx2r : (1195332312874019643/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (301172449953682373/32000000000000000) := imul_nn (1195332312874019643/128000000000000000) (301172449953682373/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3203545/1048576) (3280423/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1583/512) (38439/1048576) (by norm_num) hx2
  have hc2r : (-10005851201/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245330863/1250000000) := cos_encl2 _ (1583/512) (isub (-10005851201/10000000000) (-1245330863/1250000000) (imul_py (-624225279/625000000) (-9980893641/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-18246737/10000000000) (18246737/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1312891/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (863880493/10000000000) := sin_encl2 _ (1583/512) (iadd (1312891/100000000) (863880493/10000000000) (imul_nn (124354393/2500000000) (497752021/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-45766059/1250000000) (45766059/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10005851201/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1245330863/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1312891/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (863880493/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-681966289/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-622665283/1250000000) := imul_px (-681966289/1250000000) (-622665283/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (32822267/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (29439643/625000000) := imul_nn (32822267/5000000000) (29439643/625000000) hp2 hs2 (by norm_num)
  have hS2 : (568033711/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (627334717/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (32822267/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (29439643/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3r : (1894556891806548461/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (954694078853360131/64000000000000000) := imul_nn (1894556891806548461/128000000000000000) (954694078853360131/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2343413/1048576) (2465291/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (587/256) (60939/1048576) (by norm_num) hx3
  have hc3r : (-7046249141/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-154072879/250000000) := cos_encl2 _ (587/256) (isub (-7046249141/10000000000) (-154072879/250000000) (imul_py (-132203271/200000000) (-6599000751/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-436085591/10000000000) (436085591/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3553443587/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1971967733/2500000000) := sin_encl2 _ (587/256) (iadd (3553443587/5000000000) (1971967733/2500000000) (imul_nn (7491043169/10000000000) (7503714937/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-76831199/2000000000) (76831199/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7046249141/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-154072879/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3553443587/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1971967733/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-336811633/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-513576049/2500000000) := imul_px (-336811633/1250000000) (-513576049/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1184480701/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (75408253/250000000) := imul_nn (1184480701/5000000000) (75408253/250000000) hp3 hs3 (by norm_num)
  have hS3 : (115611039/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (148218677/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (152162871/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (435920551/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4r : (2390664625749643071/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (60234489990697891/3200000000000000) := imul_nn (2390664625749643071/128000000000000000) (60234489990697891/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3203545/524288) (3280423/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1583/256) (38439/524288) (by norm_num) hx4
  have hc4r : (9850808687/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10023345061/10000000000) := cos_encl2 _ (1583/256) (isub (9850808687/10000000000) (10023345061/10000000000) (imul_nn (4961852581/5000000000) (4975224293/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-2915859/400000000) (2915859/400000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1723802863/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-131032499/5000000000) := sin_encl2 _ (1583/256) (iadd (-1723802863/10000000000) (-131032499/5000000000) (imul_py (-994270061/10000000000) (-4957989/50000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-364766401/5000000000) (364766401/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9850808687/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10023345061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1723802863/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-131032499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2462700997/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2979960013/10000000000) := imul_nn (2462700997/10000000000) (2979960013/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-10249799/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-32758109/5000000000) := imul_px (-10249799/200000000) (-32758109/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4312477621/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5944333553/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (961057993/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (342184819/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp31 rp32 h1 h2
  have hx5r : (5550951359981992983/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (139860154590600631/6400000000000000) := imul_nn (5550951359981992983/256000000000000000) (139860154590600631/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1485751/524288) (1574985/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2989/1024) (44617/524288) (by norm_num) hx5
  have hc5r : (-2485268687/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-595620931/625000000) := cos_encl2 _ (2989/1024) (isub (-2485268687/2500000000) (-595620931/625000000) (imul_py (-9753163021/10000000000) (-9717846623/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-187911727/10000000000) (187911727/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (342533089/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519059879/5000000000) := sin_encl2 _ (2989/1024) (iadd (342533089/2500000000) (1519059879/5000000000) (imul_nn (1100064113/5000000000) (138007743/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-82999587/1000000000) (82999587/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2485268687/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-595620931/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (342533089/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1519059879/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2431279339/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1905985729/10000000000) := imul_px (-2431279339/10000000000) (-1905985729/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (274026291/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (92878763/1250000000) := imul_nn (274026291/10000000000) (92878763/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (940599141/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (252396739/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2196142277/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2082439147/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp34 rp35 h1 h2
  have hx6r : (6179778409364340329/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (311407795751990641/12800000000000000) := imul_nn (6179778409364340329/256000000000000000) (311407795751990641/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2773589/524288) (2872747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2757/512) (49579/524288) (by norm_num) hx6
  have hc6r : (5460803309/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (696828979/1000000000) := cos_encl2 _ (2757/512) (isub (5460803309/10000000000) (696828979/1000000000) (imul_nn (387538883/625000000) (6228470971/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-739818819/10000000000) (739818819/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8412427763/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1799865943/2500000000) := sin_encl2 _ (2757/512) (iadd (-8412427763/10000000000) (-1799865943/2500000000) (imul_py (-3911717953/5000000000) (-7788455629/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-588991857/10000000000) (588991857/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5460803309/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (696828979/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8412427763/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1799865943/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (113766627/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (181616009/1250000000) := imul_nn (113766627/1250000000) (181616009/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1754039057/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-299977371/2500000000) := imul_px (-1754039057/10000000000) (-299977371/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1395665649/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (686409487/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22105161/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (296496881/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp36 rp37 h1 h2
  have hx7r : (6711444104088553171/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (422748979882460319/16000000000000000) := imul_nn (6711444104088553171/256000000000000000) (422748979882460319/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (568241/524288) (675919/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1215/1024) (53839/524288) (by norm_num) hx7
  have hc7r : (347134783/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4700858621/10000000000) := cos_encl2 _ (1215/1024) (isub (347134783/1250000000) (4700858621/10000000000) (imul_nn (46613567/125000000) (149954061/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-119000887/1250000000) (119000887/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2209215831/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1206960151/1250000000) := sin_encl2 _ (1215/1024) (iadd (2209215831/2500000000) (1206960151/1250000000) (imul_nn (2305457981/2500000000) (289709769/312500000) pt15.2 hd7.1 (by norm_num)) (imul_px (-1924843/50000000) (1924843/50000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (347134783/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4700858621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2209215831/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1206960151/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (396725111/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (428239569/5000000000) := imul_nn (396725111/10000000000) (428239569/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1262407917/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (70369183/400000000) := imul_nn (1262407917/10000000000) (70369183/400000000) hp7 hs7 (by norm_num)
  have hS7 : (3188056409/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3173877517/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1704511137/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (944839677/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-39673469/500000000) (0) hM hS7 (by norm_num)
  have e2 := imul_nn (22964292623/10000000000) (64145756197/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (2777075777/10000000000) (2997676983/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1247394951/500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (70141110163/10000000000) := iadd (1247394951/500000000) (70141110163/10000000000) (iadd (22170823243/10000000000) (64145756197/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5368948513/1250000000) (43095305661/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-590524799/10000000000) (0) hM hI7 (by norm_num)
  have f3 := icmul (8836855419/10000000000) (492584281/400000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (30636981079/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (38972140351/5000000000) := isub (30636981079/10000000000) (38972140351/5000000000) (isub (5368948513/1250000000) (86781136121/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-107059893/10000000000) (0) hM hr7 (by norm_num)
  have u2 := imul_nn (17007987913/10000000000) (11943519537/5000000000) hT hi7 (by norm_num)
  have hY := iadd (845046401/500000000) (11943519537/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2672470523/5000000000) (2907345199/2500000000) hT hr7 (by norm_num)
  have v2 := imul_py (-219903697/10000000000) (0) hM hi7 (by norm_num)
  have hYI := isub (2672470523/5000000000) (11849284493/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1844904785157/10000000000) (-907562332153/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10347/1024) (869/64) hT h2s (by norm_num)
  have g1 := imul_py (-158012246009/10000000000) (-4500659587/625000000) hw hr7 (by norm_num)
  have g2 := imul_nn (6377995467/5000000000) (11943519537/5000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-5810250203/400000000) (-24061757159/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (501088223/1250000000) (2907345199/2500000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-324561106111/10000000000) (-1790177927/78125000) hw hi7 (by norm_num)
  have hZI := isub (5828787011/250000000) (336190486907/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11275138351/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (30558873587/5000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13743975847/5000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (79274077881/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11275138351/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13743975847/5000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (7/8) (1) (869/64) (3056747/16777216) (11275138351/10000000000) (13743975847/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (869/64) ≤ t) (h4 : t ≤ (13931/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (869/64) ≤ t ∧ t ≤ (13931/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2r : (301172449952891583/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4828116686196489227/512000000000000000) := imul_nn (301172449952891583/32000000000000000) (4828116686196489227/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (820105/262144) (824951/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3213/1024) (2423/262144) (by norm_num) hx2
  have hc2r : (-2000056857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999568329/5000000000) := cos_encl2 _ (3213/1024) (isub (-2000056857/2000000000) (-4999568329/5000000000) (imul_py (-4999962027/5000000000) (-9999496889/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-360231/10000000000) (360231/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-26728883/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (65701363/5000000000) := sin_encl2 _ (3213/1024) (iadd (-26728883/5000000000) (65701363/5000000000) (imul_nn (38971647/10000000000) (38973313/10000000000) pt38.2 hd2.1 (by norm_num)) (imul_nx (-92429413/10000000000) (92429413/10000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2000056857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4999568329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-26728883/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (65701363/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7071270499/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6918950521/10000000000) := imul_px (-7071270499/10000000000) (-6918950521/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-18900179/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (92915781/10000000000) := imul_px (-18900179/5000000000) (92915781/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2928729501/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3081049479/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-18900179/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (92915781/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp42 rp43 h1 h2
  have hx3r : (477347039425888841/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15304767793447825069/1024000000000000000) := imul_nn (477347039425888841/32000000000000000) (15304767793447825069/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2464911/1048576) (2495345/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1211/512) (15217/1048576) (by norm_num) hx3
  have hc3r : (-7236383621/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3516132207/5000000000) := cos_encl2 _ (1211/512) (isub (-7236383621/10000000000) (-3516132207/5000000000) (imul_py (-356734983/500000000) (-57071587/80000000) pt41.1 hd3.1 (by norm_num)) (imul_px (-101683961/10000000000) (101683961/10000000000) pt41.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (862822637/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7110397329/10000000000) := sin_encl2 _ (1211/512) (iadd (862822637/1250000000) (7110397329/10000000000) (imul_nn (7006120301/10000000000) (1751714531/2500000000) pt41.2 hd3.1 (by norm_num)) (imul_nx (-20707841/2000000000) (20707841/2000000000) pt41.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7236383621/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3516132207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (862822637/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7110397329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4177929251/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3923055191/10000000000) := imul_px (-4177929251/10000000000) (-3923055191/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (962677347/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (410519101/1000000000) := imul_nn (962677347/2500000000) (410519101/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-4996799/40000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-52625357/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (381290903/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4198106791/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp45 rp46 h1 h2
  have hx4r : (602344899906187251/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (965623337238679309/51200000000000000) := imul_nn (602344899906187251/32000000000000000) (965623337238679309/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6560841/1048576) (6599607/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3213/512) (19383/1048576) (by norm_num) hx4
  have hc4r : (499827347/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000227411/2000000000) := cos_encl2 _ (3213/512) (isub (499827347/500000000) (2000227411/2000000000) (imul_nn (4998993889/5000000000) (9999696217/10000000000) pt44.1 hd4.1 (by norm_num)) (imul_nx (-720419/5000000000) (720419/5000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-262791111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (106912363/10000000000) := sin_encl2 _ (3213/512) (iadd (-262791111/10000000000) (106912363/10000000000) (imul_py (-77946033/10000000000) (-15586543/2000000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-92422539/5000000000) (92422539/5000000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (499827347/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2000227411/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-262791111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (106912363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2393180779/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (125014243/250000000) := imul_nn (2393180779/5000000000) (125014243/250000000) hp4 hc4 (by norm_num)
  have hi4 : (-131395587/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (10691239/2000000000) := imul_px (-131395587/10000000000) (10691239/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (221072613/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (519820501/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3681513443/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2125781493/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp48 rp49 h1 h2
  have hx5r : (1398601545904422123/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2242107955813184569/102400000000000000) := imul_nn (1398601545904422123/64000000000000000) (2242107955813184569/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3149493/1048576) (3194187/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6195/2048) (22347/1048576) (by norm_num) hx5
  have hc5r : (-9956806439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4952463103/5000000000) := cos_encl2 _ (6195/2048) (isub (-9956806439/10000000000) (-4952463103/5000000000) (imul_py (-9931994079/10000000000) (-4964869283/5000000000) pt47.1 hd5.1 (by norm_num)) (imul_px (-620309/250000000) (620309/250000000) pt47.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (476162007/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1375924961/10000000000) := sin_encl2 _ (6195/2048) (iadd (476162007/5000000000) (1375924961/10000000000) (imul_nn (36374759/312500000) (1164256687/10000000000) pt47.2 hd5.1 (by norm_num)) (imul_nx (-105834137/5000000000) (105834137/5000000000) pt47.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9956806439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4952463103/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (476162007/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1375924961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-890564187/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-421233843/1000000000) := imul_px (-890564187/2000000000) (-421233843/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (50625201/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (153833147/2500000000) := imul_nn (50625201/1250000000) (153833147/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-915659127/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-26887211/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4086515051/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2433447787/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp51 rp52 h1 h2
  have hx6r : (1557038978758368149/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4992200233165686559/204800000000000000) := imul_nn (1557038978758368149/64000000000000000) (4992200233165686559/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1436333/262144) (1448787/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5635/1024) (6227/262144) (by norm_num) hx6
  have hc6r : (3469115621/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3637219213/5000000000) := cos_encl2 _ (5635/1024) (isub (3469115621/5000000000) (3637219213/5000000000) (imul_nn (88816653/125000000) (1776834357/2500000000) pt50.1 hd6.1 (by norm_num)) (imul_nx (-83550499/5000000000) (83550499/5000000000) pt50.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-56276873/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3431898991/5000000000) := sin_encl2 _ (5635/1024) (iadd (-56276873/78125000) (-3431898991/5000000000) (imul_py (-3517305599/5000000000) (-219769579/312500000) pt50.2 hd6.1 (by norm_num)) (imul_px (-84414273/5000000000) (84414273/5000000000) pt50.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3469115621/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3637219213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-56276873/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3431898991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2678278687/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2969778027/10000000000) := imul_nn (2678278687/10000000000) (2969778027/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2940792927/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1324773073/5000000000) := imul_px (-2940792927/10000000000) (-1324773073/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (44065489/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (583200721/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (286430531/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (554337357/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp54 rp55 h1 h2
  have hx7r : (1690995919528255351/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6777118571625494481/256000000000000000) := imul_nn (1690995919528255351/64000000000000000) (6777118571625494481/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (337921/262144) (351487/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2693/2048) (6783/262144) (by norm_num) hx7
  have hc7r : (455910171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2781053789/10000000000) := cos_encl2 _ (2693/2048) (isub (455910171/2000000000) (2781053789/10000000000) (imul_nn (316234841/1250000000) (632681479/2500000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-250327873/10000000000) (250327873/10000000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9605751529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9739955689/10000000000) := sin_encl2 _ (2693/2048) (iadd (9605751529/10000000000) (9739955689/10000000000) (imul_nn (4835617147/5000000000) (2418618231/2500000000) pt53.2 hd7.1 (by norm_num)) (imul_px (-13096553/2000000000) (13096553/2000000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (455910171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2781053789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9605751529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9739955689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (405378531/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1051139927/10000000000) := imul_nn (405378531/5000000000) (1051139927/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3416432177/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3681358611/10000000000) := imul_nn (3416432177/10000000000) (3681358611/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1286688311/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (991785883/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4562154301/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5898708039/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8r : (1807034699718964969/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28968700117154207837/1024000000000000000) := imul_nn (1807034699718964969/64000000000000000) (28968700117154207837/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1626225/524288) (1655183/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6409/2048) (14479/524288) (by norm_num) hx8
  have hc8r : (-10002624651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4996037177/5000000000) := cos_encl2 _ (6409/2048) (isub (-10002624651/10000000000) (-4996037177/5000000000) (imul_py (-9999256039/10000000000) (-4997721483/5000000000) pt56.1 hd8.1 (by norm_num)) (imul_px (-842153/2500000000) (842153/2500000000) pt56.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7710639/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (199061331/5000000000) := sin_encl2 _ (6409/2048) (iadd (-7710639/500000000) (199061331/5000000000) (imul_nn (121931683/10000000000) (121978199/10000000000) pt56.2 hd8.1 (by norm_num)) (imul_nx (-276144463/10000000000) (276144463/10000000000) pt56.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10002624651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4996037177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7710639/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (199061331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3536463291/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3310464367/10000000000) := imul_px (-3536463291/10000000000) (-3310464367/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-27261237/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (70378837/5000000000) := imul_px (-27261237/5000000000) (70378837/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-963086669/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (131335833/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4507631827/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6039465713/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp60 rp61 h1 h2
  have hx9r : (477347039426090449/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30609535586883293341/1024000000000000000) := imul_nn (477347039426090449/16000000000000000) (30609535586883293341/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4929823/1048576) (4990689/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1211/256) (30433/1048576) (by norm_num) hx9
  have hc9r : (-13684071/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (235486059/5000000000) := cos_encl2 _ (1211/256) (isub (-13684071/1250000000) (235486059/5000000000) (imul_nn (180711703/10000000000) (180787847/10000000000) pt59.1 hd9.1 (by norm_num)) (imul_nx (-290184271/10000000000) (290184271/10000000000) pt59.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2500903173/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988907583/10000000000) := sin_encl2 _ (1211/256) (iadd (-2500903173/2500000000) (-9988907583/10000000000) (imul_py (-1999673131/2000000000) (-499707731/500000000) pt59.2 hd9.1 (by norm_num)) (imul_px (-5247037/10000000000) (5247037/10000000000) pt59.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-13684071/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (235486059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2500903173/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9988907583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-18245437/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (156990781/10000000000) := imul_px (-18245437/5000000000) (156990781/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-666907831/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3108682823/10000000000) := imul_px (-666907831/2000000000) (-3108682823/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-999577543/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (406834973/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (18329573/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (293078289/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp63 rp64 h1 h2
  have hx10r : (200094644581101259/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16038656465256240639/512000000000000000) := imul_nn (200094644581101259/6400000000000000) (16038656465256240639/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (3214957/524288) (3246995/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (12621/2048) (16019/524288) (by norm_num) hx10
  have hc10r : (9885992469/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964136057/10000000000) := cos_encl2 _ (12621/2048) (isub (9885992469/10000000000) (9964136057/10000000000) (imul_nn (9922747371/10000000000) (1985476231/2000000000) pt62.1 hd10.1 (by norm_num)) (imul_nx (-18377451/5000000000) (18377451/5000000000) pt62.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1506275511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-449537609/5000000000) := sin_encl2 _ (12621/2048) (iadd (-1506275511/10000000000) (-449537609/5000000000) (imul_py (-300739029/2500000000) (-1202394613/10000000000) pt62.2 hd10.1 (by norm_num)) (imul_px (-60663879/2000000000) (60663879/2000000000) pt62.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9885992469/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9964136057/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1506275511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-449537609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1454588067/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (63018759/200000000) := imul_nn (1454588067/5000000000) (63018759/200000000) hp10 hc10 (by norm_num)
  have hi10 : (-238163181/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-264573149/10000000000) := imul_px (-238163181/5000000000) (-264573149/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1909598591/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (495575987/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (69676631/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2666209741/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11r : (1041885496030485073/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33405079045366532853/1024000000000000000) := imul_nn (1041885496030485073/32000000000000000) (33405079045366532853/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1198513/1048576) (1265231/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1203/1024) (33359/1048576) (by norm_num) hx11
  have hc11r : (3561763733/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1037687471/2500000000) := cos_encl2 _ (1203/1024) (isub (3561763733/10000000000) (1037687471/2500000000) (imul_nn (154211233/400000000) (482154099/1250000000) pt65.1 hd11.1 (by norm_num)) (imul_px (-73379273/2500000000) (73379273/2500000000) pt65.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (909876373/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4674428871/5000000000) := sin_encl2 _ (1203/1024) (iadd (909876373/1000000000) (4674428871/5000000000) (imul_nn (368859051/400000000) (9226145197/10000000000) pt65.2 hd11.1 (by norm_num)) (imul_px (-24542509/2000000000) (24542509/2000000000) pt65.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (3561763733/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1037687471/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (909876373/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4674428871/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (498190007/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (250299737/2000000000) := imul_nn (498190007/5000000000) (250299737/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2545319401/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (88087119/312500000) := imul_nn (2545319401/10000000000) (88087119/312500000) hp11 hs11 (by norm_num)
  have hS11 : (581195721/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5216106581/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3242085711/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5484997549/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp69 rp70 h1 h2
  have hx12r : (2159383878664957747/64000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34617234538209068383/1024000000000000000) := imul_nn (2159383878664957747/64000000000000000) (34617234538209068383/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2437355/1048576) (2506517/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1207/512) (34581/1048576) (by norm_num) hx12
  have hc12r : (-1462530367/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1710745239/2500000000) := cos_encl2 _ (1207/512) (isub (-1462530367/2000000000) (-1710745239/2500000000) (imul_py (-1415948281/2000000000) (-3537945693/5000000000) pt68.1 hd12.1 (by norm_num)) (imul_px (-23291043/1000000000) (23291043/1000000000) pt68.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3412530057/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7295866441/10000000000) := sin_encl2 _ (1207/512) (iadd (3412530057/5000000000) (7295866441/10000000000) (imul_nn (1764635747/2500000000) (7062383567/10000000000) pt68.2 hd12.1 (by norm_num)) (imul_nx (-116741437/5000000000) (116741437/5000000000) pt68.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1462530367/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1710745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3412530057/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (7295866441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2110982023/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-913902867/5000000000) := imul_px (-2110982023/10000000000) (-913902867/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (911509479/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1053068247/5000000000) := imul_nn (911509479/5000000000) (1053068247/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (397498291/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3388300847/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5065104669/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7591134043/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp72 rp73 h1 h2
  have hx13r : (2228940991633260531/64000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3573230949880911233/102400000000000000) := imul_nn (2228940991633260531/64000000000000000) (3573230949880911233/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1788489/524288) (1824183/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (441/128) (17847/524288) (by norm_num) hx13
  have hc13r : (-9644111333/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9434971927/10000000000) := cos_encl2 _ (441/128) (isub (-9644111333/10000000000) (-9434971927/10000000000) (imul_py (-9542305923/10000000000) (-9536777337/10000000000) pt71.1 hd13.1 (by norm_num)) (imul_nx (-10180541/1000000000) (10180541/1000000000) pt71.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3315542987/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1332080719/5000000000) := sin_encl2 _ (441/128) (iadd (-3315542987/10000000000) (-1332080719/5000000000) (imul_py (-2990718589/10000000000) (-747246459/2500000000) pt71.2 hd13.1 (by norm_num)) (imul_nx (-162412199/5000000000) (162412199/5000000000) pt71.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-9644111333/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9434971927/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3315542987/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1332080719/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-133739833/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1207613619/5000000000) := imul_px (-133739833/500000000) (-1207613619/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-919566667/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-681989869/10000000000) := imul_px (-919566667/10000000000) (-681989869/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-939900039/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (973073609/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2072769001/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3454572087/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp75 rp76 h1 h2
  have hx14r : (28666760242935551/800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4595588457360326689/128000000000000000) := imul_nn (28666760242935551/800000000000000) (4595588457360326689/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4631751/1048576) (4705081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (4559/1024) (36665/1048576) (by norm_num) hx14
  have hc14r : (-582204169/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-279208273/1250000000) := cos_encl2 _ (4559/1024) (isub (-582204169/2000000000) (-279208273/1250000000) (imul_py (-2573130027/10000000000) (-1285778501/5000000000) pt74.1 hd14.1 (by norm_num)) (imul_nx (-168945409/5000000000) (168945409/5000000000) pt74.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-609578399/625000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-298981263/312500000) := sin_encl2 _ (4559/1024) (iadd (-609578399/625000000) (-298981263/312500000) (imul_py (-9663281113/10000000000) (-9657373687/10000000000) pt74.2 hd14.1 (by norm_num)) (imul_nx (-89973271/10000000000) (89973271/10000000000) pt74.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-582204169/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-279208273/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-609578399/625000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-298981263/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-389001733/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-137428713/2500000000) := imul_px (-389001733/5000000000) (-137428713/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-651667071/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1177289191/5000000000) := imul_px (-651667071/2500000000) (-1177289191/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-332225443/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (423358757/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (769434859/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (142330181/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp78 rp79 h1 h2
  have hx15r : (2353295624757004499/64000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (147366591217059929/4000000000000000) := imul_nn (2353295624757004499/64000000000000000) (147366591217059929/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (5614405/1048576) (5689531/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (11039/2048) (37563/1048576) (by norm_num) hx15
  have hc15r : (5987322529/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3274728403/5000000000) := cos_encl2 _ (11039/2048) (isub (5987322529/10000000000) (3274728403/5000000000) (imul_nn (3133189/5000000) (1254080267/2000000000) pt77.1 hd15.1 (by norm_num)) (imul_nx (-279055471/10000000000) (279055471/10000000000) pt77.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-50090583/62500000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7560247471/10000000000) := sin_encl2 _ (11039/2048) (iadd (-50090583/62500000) (-7560247471/10000000000) (imul_py (-3894934759/5000000000) (-7784871233/10000000000) pt77.2 hd15.1 (by norm_num)) (imul_px (-112311881/5000000000) (112311881/5000000000) pt77.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (5987322529/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (3274728403/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-50090583/62500000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-7560247471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1420476033/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (338212687/2000000000) := imul_nn (1420476033/10000000000) (338212687/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-51733361/250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-179364821/1000000000) := imul_px (-51733361/250000000) (-179364821/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1237327511/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (132151387/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-265232361/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1380458791/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp81 rp82 h1 h2
  have hx16r : (1204689799812776849/32000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9656233372383714339/256000000000000000) := imul_nn (1204689799812776849/32000000000000000) (9656233372383714339/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 5 (6533087/1048576) (6609953/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (12835/2048) (38433/1048576) (by norm_num) hx16
  have hc16r : (9986089379/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000920771/2000000000) := cos_encl2 _ (12835/2048) (isub (9986089379/10000000000) (2000920771/2000000000) (imul_nn (399679541/400000000) (9998704709/10000000000) pt80.1 hd16.1 (by norm_num)) (imul_nx (-2949573/5000000000) (2949573/5000000000) pt80.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-26371293/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (205638601/10000000000) := sin_encl2 _ (12835/2048) (iadd (-26371293/500000000) (205638601/10000000000) (imul_py (-32189537/2000000000) (-80419787/5000000000) pt80.2 hd16.1 (by norm_num)) (imul_px (-14659127/400000000) (14659127/400000000) pt80.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (9986089379/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2000920771/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-26371293/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (205638601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2289319461/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2501152157/10000000000) := imul_nn (2289319461/10000000000) (2501152157/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-8241033/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2056387/400000000) := imul_px (-8241033/625000000) (2056387/400000000) hp16 hs16 (by norm_num)
  have hS16 : (21039839/200000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4615574349/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-529857/8000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (2812327257/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-92311487/400000000) (-246560613/5000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-563159017/625000000) (38260284197/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (2289319461/625000000) (2501152157/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (25310779929/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (77785597483/10000000000) := iadd (25310779929/10000000000) (77785597483/10000000000) (iadd (-11318331447/10000000000) (37767162971/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3571019549/2500000000) (15698136293/2500000000) hT hS16 (by norm_num)
  have f2 := imul_nx (-1406163629/10000000000) (529857/16000000) hM hI16 (by norm_num)
  have f3 := icmul (-8241033/39062500) (2056387/25000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (13130362771/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (66308413249/10000000000) := isub (13130362771/10000000000) (66308413249/10000000000) (isub (13952917571/10000000000) (64198708801/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1250576079/10000000000) (-1073118497/10000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-896920553/5000000000) (349701261/5000000000) hT hi16 (by norm_num)
  have hY := iadd (-608883437/2000000000) (-14948639/400000000) u1 u2 (by norm_num)
  have v1 := imul_nn (15542332903/5000000000) (1701345249/500000000) hT hr16 (by norm_num)
  have v2 := imul_nx (-12852419/5000000000) (8241033/1250000000) hM hi16 (by norm_num)
  have hYI := isub (15509368771/5000000000) (17026304909/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-926739163399/5000000000) (-461499633789/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4251403809/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-463583131503/10000000000) (-422608037151/10000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-11211507/1000000000) (21856329/5000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-463695246573/10000000000) (-422564324493/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (1063340781/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (-9528671841/10000000000) (2443932169/1000000000) hw hi16 (by norm_num)
  have hZI := isub (-2443932169/1000000000) (11655353403/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11541279253/5000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (3855347511/500000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-62862973/156250000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (12714937361/2500000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11541279253/5000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 16 σ t (1/2) (17/32) (13931/1024) (2097153/8388608) (11541279253/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (13931/1024) ≤ t) (h4 : t ≤ (6979/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13931/1024) ≤ t ∧ t ≤ (6979/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp84 rp85 h1 h2
  have hx2r : (4828116686183812017/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2418737086567030243/256000000000000000) := imul_nn (4828116686183812017/512000000000000000) (2418737086567030243/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (103105/32768) (103711/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (6463/2048) (303/32768) (by norm_num) hx2
  have hc2r : (-200006127/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998629291/5000000000) := cos_encl2 _ (6463/2048) (isub (-200006127/200000000) (-4998629291/5000000000) (imul_py (-1999799241/2000000000) (-9998568727/10000000000) pt83.1 hd2.1 (by norm_num)) (imul_nx (-262029/2000000000) (262029/2000000000) pt83.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-234144891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6152609/1250000000) := sin_encl2 _ (6463/2048) (iadd (-234144891/10000000000) (-6152609/1250000000) (imul_py (-141685911/10000000000) (-35419963/2500000000) pt83.2 hd2.1 (by norm_num)) (imul_nx (-4622949/500000000) (4622949/500000000) pt83.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-200006127/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998629291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-234144891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6152609/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3535643051/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6992979533/10000000000) := imul_px (-3535643051/5000000000) (-6992979533/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4139137/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-34429493/10000000000) := imul_px (-4139137/250000000) (-34429493/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1464356949/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3007020467/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4139137/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-34429493/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp87 rp88 h1 h2
  have hx3r : (7652383896711228359/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7667215162620944021/512000000000000000) := imul_nn (7652383896711228359/512000000000000000) (7667215162620944021/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2495007/1048576) (2525665/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4903/2048) (15329/1048576) (by norm_num) hx3
  have hc3r : (-3716477259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7233399857/10000000000) := cos_encl2 _ (4903/2048) (isub (-3716477259/5000000000) (-7233399857/10000000000) (imul_py (-1466713801/2000000000) (-733278537/1000000000) pt86.1 hd3.1 (by norm_num)) (imul_px (-99385513/10000000000) (99385513/10000000000) pt86.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6690503499/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6905646991/10000000000) := sin_encl2 _ (4903/2048) (iadd (6690503499/10000000000) (6905646991/10000000000) (imul_nn (3398856009/5000000000) (849804809/1250000000) pt86.2 hd3.1 (by norm_num)) (imul_nx (-107208519/10000000000) (107208519/10000000000) pt86.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3716477259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7233399857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6690503499/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6905646991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-536427443/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-821025627/2000000000) := imul_px (-536427443/1250000000) (-821025627/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1898510707/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3986978313/10000000000) := imul_nn (1898510707/5000000000) (3986978313/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-681352823/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-274526917/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1815727967/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (197627441/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp90 rp91 h1 h2
  have hx4r : (9656233372374101949/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (483747417313096181/25600000000000000) := imul_nn (9656233372374101949/512000000000000000) (483747417313096181/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (10285/1048576) (49107/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (29/1024) (19411/1048576) (by norm_num) hx4
  have hc4r : (4994517717/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10001231959/10000000000) := cos_encl2 _ (29/1024) (isub (4994517717/5000000000) (10001231959/10000000000) (imul_nn (399771093/400000000) (2498997517/2500000000) pt89.1 hd4.1 (by norm_num)) (imul_px (-5241891/10000000000) (5241891/10000000000) pt89.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (98073259/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (468208761/10000000000) := sin_encl2 _ (29/1024) (iadd (98073259/10000000000) (468208761/10000000000) (imul_nn (1132467/40000000) (28316527/1000000000) pt89.2 hd4.1 (by norm_num)) (imul_px (-185043491/10000000000) (185043491/10000000000) pt89.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4994517717/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10001231959/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (98073259/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (468208761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (977498811/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1250154293/2500000000) := imul_nn (977498811/2000000000) (1250154293/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (47985861/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (234104437/10000000000) := imul_nn (47985861/10000000000) (234104437/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3524788409/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (60976711/156250000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (735888359/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4186653257/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp93 rp94 h1 h2
  have hx5r : (22421079558106449477/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1123226719088379521/51200000000000000) := imul_nn (22421079558106449477/1024000000000000000) (1123226719088379521/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3193991/1048576) (3238777/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3141/1024) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9988310569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990873931/2000000000) := cos_encl2 _ (3141/1024) (isub (-9988310569/10000000000) (-1990873931/2000000000) (imul_py (-2493119283/2500000000) (-2492550773/2500000000) pt92.1 hd5.1 (by norm_num)) (imul_px (-15833437/10000000000) (15833437/10000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (264139937/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477192993/5000000000) := sin_encl2 _ (3141/1024) (iadd (264139937/5000000000) (477192993/5000000000) (imul_nn (185312099/2500000000) (92677183/1250000000) pt92.2 hd5.1 (by norm_num)) (imul_nx (-106484261/5000000000) (106484261/5000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9988310569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1990873931/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (264139937/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (477192993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-69795469/156250000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4341174239/10000000000) := imul_px (-69795469/156250000) (-4341174239/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (5759669/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (213407277/5000000000) := imul_nn (5759669/250000000) (213407277/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-942121607/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-87732947/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (781965711/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4613467811/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp96 rp97 h1 h2
  have hx6r : (24961001165803022651/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2500937867149761431/102400000000000000) := imul_nn (24961001165803022651/1024000000000000000) (2500937867149761431/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (90537/16384) (91319/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (5683/1024) (391/16384) (by norm_num) hx6
  have hc6r : (908411823/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7588904183/10000000000) := cos_encl2 _ (5683/1024) (isub (908411823/1250000000) (7588904183/10000000000) (imul_nn (928380201/1250000000) (7429157159/10000000000) pt95.1 hd6.1 (by norm_num)) (imul_nx (-9984189/625000000) (9984189/625000000) pt95.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3435572329/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1302929719/2000000000) := sin_encl2 _ (5683/1024) (iadd (-3435572329/5000000000) (-1302929719/2000000000) (imul_py (-1673462427/2500000000) (-1338388709/2000000000) pt95.2 hd6.1 (by norm_num)) (imul_px (-3545899/200000000) (3545899/200000000) pt95.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (908411823/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7588904183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3435572329/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1302929719/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (721237647/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3098158177/10000000000) := imul_nn (721237647/2500000000) (3098158177/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1402566991/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-323270907/1250000000) := imul_px (-1402566991/5000000000) (-323270907/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1942828981/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1329746721/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1104694573/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (405460111/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp99 rp100 h1 h2
  have hx7r : (27108474286476553849/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3395126732565811929/128000000000000000) := imul_nn (27108474286476553849/1024000000000000000) (3395126732565811929/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1405485/1048576) (1459667/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1399/1024) (27091/1048576) (by norm_num) hx7
  have hc7r : (1777962191/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (91383361/400000000) := cos_encl2 _ (1399/1024) (isub (1777962191/10000000000) (91383361/400000000) (imul_nn (2030934083/10000000000) (2031612133/10000000000) pt98.1 hd7.1 (by norm_num)) (imul_px (-63242973/2500000000) (63242973/2500000000) pt98.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9735696411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (307623179/312500000) := sin_encl2 _ (1399/1024) (iadd (9735696411/10000000000) (307623179/312500000) (imul_nn (2447046281/2500000000) (1958290603/2000000000) pt98.2 hd7.1 (by norm_num)) (imul_px (-52488713/10000000000) (52488713/10000000000) pt98.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1777962191/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (91383361/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9735696411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (307623179/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (130376309/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (215872981/2500000000) := imul_nn (130376309/2000000000) (215872981/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3569547683/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1860330827/5000000000) := imul_nn (3569547683/10000000000) (1860330827/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1297355263/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1761492683/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (292140141/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5747962209/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp102 rp103 h1 h2
  have hx8r : (28968700117128769831/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14512422519389793733/512000000000000000) := imul_nn (28968700117128769831/1024000000000000000) (14512422519389793733/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (827589/262144) (842043/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (3261/1024) (7227/262144) (by norm_num) hx8
  have hc8r : (-2500652703/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9975124549/10000000000) := cos_encl2 _ (3261/1024) (isub (-2500652703/2500000000) (-9975124549/10000000000) (imul_py (-4995383013/5000000000) (-1997393867/2000000000) pt101.1 hd8.1 (by norm_num)) (imul_nx (-5922393/5000000000) (5922393/5000000000) pt101.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-705077899/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7702371/500000000) := sin_encl2 _ (3261/1024) (iadd (-705077899/10000000000) (-7702371/500000000) (imul_py (-429644297/10000000000) (-214740511/5000000000) pt101.2 hd8.1 (by norm_num)) (imul_nx (-137716801/5000000000) (137716801/5000000000) pt101.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2500652703/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9975124549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-705077899/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7702371/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1768229199/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-853497757/2500000000) := imul_px (-1768229199/5000000000) (-853497757/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-249282783/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-52722801/10000000000) := imul_px (-249282783/10000000000) (-52722801/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-29429621/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (54497169/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4424959473/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (355952463/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp105 rp106 h1 h2
  have hx9r : (7652383896714460351/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15334430325235697669/512000000000000000) := imul_nn (7652383896714460351/256000000000000000) (15334430325235697669/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1247643/262144) (1262949/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (9807/2048) (7653/262144) (by norm_num) hx9
  have hc9r : (469699307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1052207567/10000000000) := cos_encl2 _ (9807/2048) (isub (469699307/10000000000) (1052207567/10000000000) (imul_nn (152158253/2000000000) (761115609/10000000000) pt104.1 hd9.1 (by norm_num)) (imul_nx (-145545979/5000000000) (145545979/5000000000) pt104.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9993212999/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-621532757/625000000) := sin_encl2 _ (9807/2048) (iadd (-9993212999/10000000000) (-621532757/625000000) (imul_py (-4985496541/5000000000) (-9966744029/10000000000) pt104.2 hd9.1 (by norm_num)) (imul_px (-22219917/10000000000) (22219917/10000000000) pt104.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (469699307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1052207567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9993212999/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-621532757/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (37820603/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (350736023/10000000000) := imul_nn (37820603/2500000000) (350736023/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3331072589/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1601483729/5000000000) := imul_px (-3331072589/10000000000) (-1601483729/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-39523273/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (459730361/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (273471721/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (49845439/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp108 rp109 h1 h2
  have hx10r : (3207731293048701541/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8034870682005836151/256000000000000000) := imul_nn (3207731293048701541/102400000000000000) (8034870682005836151/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (811697/131072) (819663/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (12745/2048) (3983/131072) (by norm_num) hx10
  have hc10r : (155611531/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (100002151/100000000) := cos_encl2 _ (12745/2048) (isub (155611531/156250000) (100002151/100000000) (imul_nn (9977372143/10000000000) (9981980941/10000000000) pt107.1 hd10.1 (by norm_num)) (imul_nx (-18234159/10000000000) (18234159/10000000000) pt107.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-451689157/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9263713/312500000) := sin_encl2 _ (12745/2048) (iadd (-451689157/5000000000) (-9263713/312500000) (imul_py (-60004709/1000000000) (-14994251/250000000) pt107.2 hd10.1 (by norm_num)) (imul_px (-37916403/1250000000) (37916403/1250000000) pt107.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (155611531/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (100002151/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-451689157/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9263713/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1519030657/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (63246943/200000000) := imul_nn (1519030657/5000000000) (63246943/200000000) hp10 hc10 (by norm_num)
  have hi10 : (-285673439/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-45214721/5000000000) := imul_px (-285673439/10000000000) (-45214721/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1123797927/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3622077511/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (161642689/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (600460627/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp111 rp112 h1 h2
  have hx11r : (16702539522670526527/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16734911108866056477/512000000000000000) := imul_nn (16702539522670526527/512000000000000000) (16734911108866056477/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1264721/1048576) (1331119/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2535/2048) (33199/1048576) (by norm_num) hx11
  have hc11r : (2967972989/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (356804597/1000000000) := cos_encl2 _ (2535/2048) (isub (2967972989/10000000000) (356804597/1000000000) (imul_nn (3267190293/10000000000) (1634414333/5000000000) pt110.1 hd11.1 (by norm_num)) (imul_px (-37402163/1250000000) (37402163/1250000000) pt110.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (186848347/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4777071553/5000000000) := sin_encl2 _ (2535/2048) (iadd (186848347/200000000) (4777071553/5000000000) (imul_nn (1889182369/2000000000) (9450648611/10000000000) pt110.2 hd11.1 (by norm_num)) (imul_px (-20698899/2000000000) (20698899/2000000000) pt110.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2967972989/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (356804597/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (186848347/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4777071553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (861968963/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (1075806773/10000000000) := imul_nn (861968963/10000000000) (1075806773/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (169578569/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (28806837/100000000) := imul_nn (169578569/625000000) (28806837/100000000) hp11 hs11 (by norm_num)
  have hS11 : (3109564817/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1174471071/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3521470549/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5158717/9765625) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp114 rp115 h1 h2
  have hx12r : (34617234538183574653/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17342163508876684247/512000000000000000) := imul_nn (34617234538183574653/1024000000000000000) (17342163508876684247/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2506057/1048576) (2575031/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2481/1024) (34487/1048576) (by norm_num) hx12
  have hc12r : (-774290837/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826431433/2500000000) := cos_encl2 _ (2481/1024) (isub (-774290837/1000000000) (-1826431433/2500000000) (imul_py (-1505270477/2000000000) (-7522281717/10000000000) pt113.1 hd12.1 (by norm_num)) (imul_px (-43311197/2000000000) (43311197/2000000000) pt113.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (791659849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1707978477/2500000000) := sin_encl2 _ (2481/1024) (iadd (791659849/1250000000) (1707978477/2500000000) (imul_nn (822601969/1250000000) (1646094237/2500000000) pt113.2 hd12.1 (by norm_num)) (imul_nx (-773553/31250000) (773553/31250000) pt113.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-774290837/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1826431433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (791659849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1707978477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2235186461/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-101433233/500000000) := imul_px (-2235186461/10000000000) (-101433233/500000000) hp12 hc12 (by norm_num)
  have hi12 : (439658541/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (986102427/5000000000) := imul_nn (439658541/2500000000) (986102427/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (218594589/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (333652453/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5280104713/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3627365531/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp117 rp118 h1 h2
  have hx13r : (35732309498783604669/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1790078156573029897/51200000000000000) := imul_nn (35732309498783604669/1024000000000000000) (1790078156573029897/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3647835/1048576) (3718821/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3597/1024) (35493/1048576) (by norm_num) hx13
  have hc13r : (-4721015329/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459559571/500000000) := cos_encl2 _ (3597/1024) (isub (-4721015329/5000000000) (-459559571/500000000) (imul_py (-1863856081/2000000000) (-9313941673/10000000000) pt116.1 hd13.1 (by norm_num)) (imul_nx (-122750253/10000000000) (122750253/10000000000) pt116.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-197093931/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1654454463/5000000000) := sin_encl2 _ (3597/1024) (iadd (-197093931/500000000) (-1654454463/5000000000) (imul_py (-362643251/1000000000) (-906088759/2500000000) pt116.2 hd13.1 (by norm_num)) (imul_nx (-31544611/1000000000) (31544611/1000000000) pt116.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4721015329/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-459559571/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-197093931/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1654454463/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-523749907/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1224516143/5000000000) := imul_px (-523749907/2000000000) (-1224516143/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1093281009/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-881672943/10000000000) := imul_px (-1093281009/10000000000) (-881672943/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1744371179/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (110093669/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (523352963/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6373058119/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-110093669/10000000000) (87218559/1000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (56959610371/10000000000) (86870259009/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-6808748791/2000000000) (-15918709859/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (22805772747/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (55905024881/10000000000) := iadd (22805772747/10000000000) (55905024881/10000000000) (iadd (28424758351/5000000000) (87742444599/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-23777278239/10000000000) (3001342641/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-159326453/500000000) (-2027992731/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-14212653117/10000000000) (-11461748259/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-10287537249/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (10200262409/5000000000) := isub (-10287537249/10000000000) (10200262409/5000000000) (isub (-5437321377/2500000000) (6187871701/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1186250013/10000000000) (81835923/625000000) hM hr13 (by norm_num)
  have u2 := imul_px (-3725589923/2500000000) (-1499339083/1250000000) hT hi13 (by norm_num)
  have hY := iadd (-13716109679/10000000000) (-1335667237/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-713916133/200000000) (-33317840601/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (427060331/10000000000) (109328101/2000000000) hM hi13 (by norm_num)
  have hYI := isub (-7248489431/2000000000) (-8436225233/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1860581398011/10000000000) (-1853243951797/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (851928711/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (226932713589/5000000000) (30452479193/625000000) hw hr13 (by norm_num)
  have g2 := imul_px (-465698741/10000000000) (0) hwi hi13 (by norm_num)
  have hZ := iadd (453399728437/10000000000) (30452479193/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-557746979/5000000000) (0) hwi hr13 (by norm_num)
  have g4 := imul_nx (163395504907/10000000000) (40682766163/2000000000) hw hi13 (by norm_num)
  have hZI := isub (-204529324773/10000000000) (-163395504907/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3105485021/1000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (65886410921/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5273827801/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (18737170657/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3105485021/1000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5273827801/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (1/2) (33/64) (6979/512) (4653165/16777216) (3105485021/1000000000) (5273827801/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (13931/1024) ≤ t) (h4 : t ≤ (6979/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13931/1024) ≤ t ∧ t ≤ (6979/512) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp119 rp120 h1 h2
  have hx2r : (4828116686183812017/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2418737086567030243/256000000000000000) := imul_nn (4828116686183812017/512000000000000000) (2418737086567030243/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (103105/32768) (103711/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (6463/2048) (303/32768) (by norm_num) hx2
  have hc2r : (-200006127/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998629291/5000000000) := cos_encl2 _ (6463/2048) (isub (-200006127/200000000) (-4998629291/5000000000) (imul_py (-1999799241/2000000000) (-9998568727/10000000000) pt83.1 hd2.1 (by norm_num)) (imul_nx (-262029/2000000000) (262029/2000000000) pt83.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-234144891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6152609/1250000000) := sin_encl2 _ (6463/2048) (iadd (-234144891/10000000000) (-6152609/1250000000) (imul_py (-141685911/10000000000) (-35419963/2500000000) pt83.2 hd2.1 (by norm_num)) (imul_nx (-4622949/500000000) (4622949/500000000) pt83.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-200006127/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998629291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-234144891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6152609/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6995114397/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3458825489/5000000000) := imul_px (-6995114397/10000000000) (-3458825489/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-163782013/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-17029309/5000000000) := imul_px (-163782013/10000000000) (-17029309/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3004885603/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1541174511/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-163782013/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-17029309/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp121 rp122 h1 h2
  have hx3r : (7652383896711228359/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7667215162620944021/512000000000000000) := imul_nn (7652383896711228359/512000000000000000) (7667215162620944021/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2495007/1048576) (2525665/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4903/2048) (15329/1048576) (by norm_num) hx3
  have hc3r : (-3716477259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7233399857/10000000000) := cos_encl2 _ (4903/2048) (isub (-3716477259/5000000000) (-7233399857/10000000000) (imul_py (-1466713801/2000000000) (-733278537/1000000000) pt86.1 hd3.1 (by norm_num)) (imul_px (-99385513/10000000000) (99385513/10000000000) pt86.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6690503499/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6905646991/10000000000) := sin_encl2 _ (4903/2048) (iadd (6690503499/10000000000) (6905646991/10000000000) (imul_nn (3398856009/5000000000) (849804809/1250000000) pt86.2 hd3.1 (by norm_num)) (imul_nx (-107208519/10000000000) (107208519/10000000000) pt86.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3716477259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7233399857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6690503499/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6905646991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2109191207/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1008815411/2500000000) := imul_px (-2109191207/5000000000) (-1008815411/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (373239869/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3919122571/10000000000) := imul_nn (373239869/1000000000) (3919122571/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1213496811/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-476456311/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3568616677/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3885063953/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp123 rp124 h1 h2
  have hx4r : (9656233372374101949/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (483747417313096181/25600000000000000) := imul_nn (9656233372374101949/512000000000000000) (483747417313096181/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (10285/1048576) (49107/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (29/1024) (19411/1048576) (by norm_num) hx4
  have hc4r : (4994517717/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10001231959/10000000000) := cos_encl2 _ (29/1024) (isub (4994517717/5000000000) (10001231959/10000000000) (imul_nn (399771093/400000000) (2498997517/2500000000) pt89.1 hd4.1 (by norm_num)) (imul_px (-5241891/10000000000) (5241891/10000000000) pt89.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (98073259/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (468208761/10000000000) := sin_encl2 _ (29/1024) (iadd (98073259/10000000000) (468208761/10000000000) (imul_nn (1132467/40000000) (28316527/1000000000) pt89.2 hd4.1 (by norm_num)) (imul_px (-185043491/10000000000) (185043491/10000000000) pt89.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4994517717/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10001231959/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (98073259/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (468208761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2391382519/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (305841539/625000000) := imul_nn (2391382519/5000000000) (305841539/625000000) hp4 hc4 (by norm_num)
  have hi4 : (23478811/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (229088079/10000000000) := imul_nn (23478811/5000000000) (229088079/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3569268227/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1970276001/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3615574299/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (128567251/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp125 rp126 h1 h2
  have hx5r : (22421079558106449477/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1123226719088379521/51200000000000000) := imul_nn (22421079558106449477/1024000000000000000) (1123226719088379521/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3193991/1048576) (3238777/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3141/1024) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9988310569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990873931/2000000000) := cos_encl2 _ (3141/1024) (isub (-9988310569/10000000000) (-1990873931/2000000000) (imul_py (-2493119283/2500000000) (-2492550773/2500000000) pt92.1 hd5.1 (by norm_num)) (imul_px (-15833437/10000000000) (15833437/10000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (264139937/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477192993/5000000000) := sin_encl2 _ (3141/1024) (iadd (264139937/5000000000) (477192993/5000000000) (imul_nn (185312099/2500000000) (92677183/1250000000) pt92.2 hd5.1 (by norm_num)) (imul_nx (-106484261/5000000000) (106484261/5000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9988310569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1990873931/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (264139937/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (477192993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4355979101/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4233365597/10000000000) := imul_px (-4355979101/10000000000) (-4233365597/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (11233267/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (416215073/10000000000) := imul_nn (11233267/500000000) (416215073/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-393355437/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-58562719/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3840239639/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (906073421/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp127 rp128 h1 h2
  have hx6r : (24961001165803022651/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2500937867149761431/102400000000000000) := imul_nn (24961001165803022651/1024000000000000000) (2500937867149761431/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (90537/16384) (91319/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (5683/1024) (391/16384) (by norm_num) hx6
  have hc6r : (908411823/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7588904183/10000000000) := cos_encl2 _ (5683/1024) (isub (908411823/1250000000) (7588904183/10000000000) (imul_nn (928380201/1250000000) (7429157159/10000000000) pt95.1 hd6.1 (by norm_num)) (imul_nx (-9984189/625000000) (9984189/625000000) pt95.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3435572329/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1302929719/2000000000) := sin_encl2 _ (5683/1024) (iadd (-3435572329/5000000000) (-1302929719/2000000000) (imul_py (-1673462427/2500000000) (-1338388709/2000000000) pt95.2 hd6.1 (by norm_num)) (imul_px (-3545899/200000000) (3545899/200000000) pt95.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (908411823/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7588904183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3435572329/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1302929719/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (175331431/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3012624543/10000000000) := imul_nn (175331431/625000000) (3012624543/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-272769013/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-628692093/2500000000) := imul_px (-272769013/1000000000) (-628692093/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1009296011/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (679952737/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1112549509/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2015598733/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp129 rp130 h1 h2
  have hx7r : (27108474286476553849/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3395126732565811929/128000000000000000) := imul_nn (27108474286476553849/1024000000000000000) (3395126732565811929/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1405485/1048576) (1459667/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1399/1024) (27091/1048576) (by norm_num) hx7
  have hc7r : (1777962191/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (91383361/400000000) := cos_encl2 _ (1399/1024) (isub (1777962191/10000000000) (91383361/400000000) (imul_nn (2030934083/10000000000) (2031612133/10000000000) pt98.1 hd7.1 (by norm_num)) (imul_px (-63242973/2500000000) (63242973/2500000000) pt98.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9735696411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (307623179/312500000) := sin_encl2 _ (1399/1024) (iadd (9735696411/10000000000) (307623179/312500000) (imul_nn (2447046281/2500000000) (1958290603/2000000000) pt98.2 hd7.1 (by norm_num)) (imul_px (-52488713/10000000000) (52488713/10000000000) pt98.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1777962191/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (91383361/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9735696411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (307623179/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (158089849/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (837632759/10000000000) := imul_nn (158089849/2500000000) (837632759/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1731324529/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1804619129/5000000000) := imul_nn (1731324529/5000000000) (1804619129/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1325475709/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3557443707/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4575198567/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5624836991/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp131 rp132 h1 h2
  have hx8r : (28968700117128769831/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14512422519389793733/512000000000000000) := imul_nn (28968700117128769831/1024000000000000000) (14512422519389793733/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (827589/262144) (842043/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (3261/1024) (7227/262144) (by norm_num) hx8
  have hc8r : (-2500652703/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9975124549/10000000000) := cos_encl2 _ (3261/1024) (isub (-2500652703/2500000000) (-9975124549/10000000000) (imul_py (-4995383013/5000000000) (-1997393867/2000000000) pt101.1 hd8.1 (by norm_num)) (imul_nx (-5922393/5000000000) (5922393/5000000000) pt101.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-705077899/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7702371/500000000) := sin_encl2 _ (3261/1024) (iadd (-705077899/10000000000) (-7702371/500000000) (imul_py (-429644297/10000000000) (-214740511/5000000000) pt101.2 hd8.1 (by norm_num)) (imul_nx (-137716801/5000000000) (137716801/5000000000) pt101.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2500652703/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9975124549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-705077899/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7702371/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3423401197/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3304848743/10000000000) := imul_px (-3423401197/10000000000) (-3304848743/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-4826269/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-51037299/10000000000) := imul_px (-4826269/200000000) (-51037299/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-772449779/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (63148741/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4333885117/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1393449923/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp133 rp134 h1 h2
  have hx9r : (7652383896714460351/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15334430325235697669/512000000000000000) := imul_nn (7652383896714460351/256000000000000000) (15334430325235697669/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1247643/262144) (1262949/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (9807/2048) (7653/262144) (by norm_num) hx9
  have hc9r : (469699307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1052207567/10000000000) := cos_encl2 _ (9807/2048) (isub (469699307/10000000000) (1052207567/10000000000) (imul_nn (152158253/2000000000) (761115609/10000000000) pt104.1 hd9.1 (by norm_num)) (imul_nx (-145545979/5000000000) (145545979/5000000000) pt104.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9993212999/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-621532757/625000000) := sin_encl2 _ (9807/2048) (iadd (-9993212999/10000000000) (-621532757/625000000) (imul_py (-4985496541/5000000000) (-9966744029/10000000000) pt104.2 hd9.1 (by norm_num)) (imul_px (-22219917/10000000000) (22219917/10000000000) pt104.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (469699307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1052207567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9993212999/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-621532757/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (73088381/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (67779809/2000000000) := imul_nn (73088381/5000000000) (67779809/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1609326163/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-386858761/1250000000) := imul_px (-1609326163/5000000000) (-386858761/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (-626273017/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (591494009/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1115232791/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (619732401/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp135 rp136 h1 h2
  have hx10r : (3207731293048701541/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8034870682005836151/256000000000000000) := imul_nn (3207731293048701541/102400000000000000) (8034870682005836151/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (811697/131072) (819663/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (12745/2048) (3983/131072) (by norm_num) hx10
  have hc10r : (155611531/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (100002151/100000000) := cos_encl2 _ (12745/2048) (isub (155611531/156250000) (100002151/100000000) (imul_nn (9977372143/10000000000) (9981980941/10000000000) pt107.1 hd10.1 (by norm_num)) (imul_nx (-18234159/10000000000) (18234159/10000000000) pt107.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-451689157/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9263713/312500000) := sin_encl2 _ (12745/2048) (iadd (-451689157/5000000000) (-9263713/312500000) (imul_py (-60004709/1000000000) (-14994251/250000000) pt107.2 hd10.1 (by norm_num)) (imul_px (-37916403/1250000000) (37916403/1250000000) pt107.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (155611531/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (100002151/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-451689157/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9263713/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (58614017/200000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1525297489/5000000000) := imul_nn (58614017/200000000) (1525297489/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-8611819/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-87233803/10000000000) := imul_px (-8611819/312500000) (-87233803/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2304427833/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3642088987/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (839654583/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2391695801/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp137 rp138 h1 h2
  have hx11r : (16702539522670526527/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16734911108866056477/512000000000000000) := imul_nn (16702539522670526527/512000000000000000) (16734911108866056477/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1264721/1048576) (1331119/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2535/2048) (33199/1048576) (by norm_num) hx11
  have hc11r : (2967972989/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (356804597/1000000000) := cos_encl2 _ (2535/2048) (isub (2967972989/10000000000) (356804597/1000000000) (imul_nn (3267190293/10000000000) (1634414333/5000000000) pt110.1 hd11.1 (by norm_num)) (imul_px (-37402163/1250000000) (37402163/1250000000) pt110.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (186848347/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4777071553/5000000000) := sin_encl2 _ (2535/2048) (iadd (186848347/200000000) (4777071553/5000000000) (imul_nn (1889182369/2000000000) (9450648611/10000000000) pt110.2 hd11.1 (by norm_num)) (imul_px (-20698899/2000000000) (20698899/2000000000) pt110.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2967972989/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (356804597/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (186848347/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4777071553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (103783869/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (518122647/5000000000) := imul_nn (103783869/1250000000) (518122647/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2613479901/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1387375039/5000000000) := imul_nn (2613479901/10000000000) (1387375039/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (626939757/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4678334281/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (863283621/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5166445879/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp139 rp140 h1 h2
  have hx12r : (34617234538183574653/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17342163508876684247/512000000000000000) := imul_nn (34617234538183574653/1024000000000000000) (17342163508876684247/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2506057/1048576) (2575031/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2481/1024) (34487/1048576) (by norm_num) hx12
  have hc12r : (-774290837/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826431433/2500000000) := cos_encl2 _ (2481/1024) (isub (-774290837/1000000000) (-1826431433/2500000000) (imul_py (-1505270477/2000000000) (-7522281717/10000000000) pt113.1 hd12.1 (by norm_num)) (imul_px (-43311197/2000000000) (43311197/2000000000) pt113.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (791659849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1707978477/2500000000) := sin_encl2 _ (2481/1024) (iadd (791659849/1250000000) (1707978477/2500000000) (imul_nn (822601969/1250000000) (1646094237/2500000000) pt113.2 hd12.1 (by norm_num)) (imul_nx (-773553/31250000) (773553/31250000) pt113.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-774290837/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1826431433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (791659849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1707978477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1075032243/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-975703971/5000000000) := imul_px (-1075032243/5000000000) (-975703971/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (338332179/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1897097933/10000000000) := imul_nn (338332179/2000000000) (1897097933/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (984634299/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2726926339/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5144795379/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1765885953/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-660427473/5000000000) (-461547327/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (69992328539/10000000000) (96282172391/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-3225096729/1250000000) (-2927111913/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (42870699761/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (452523311/62500000) := iadd (42870699761/10000000000) (452523311/62500000) (iadd (68671473593/10000000000) (11977578133/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3348862407/2500000000) (37170349453/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1710702017/5000000000) (-2411622833/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (1014996537/500000000) (5691293799/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-1391620547/2000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (20291822747/10000000000) := isub (-1391620547/2000000000) (20291822747/10000000000) (isub (15807072461/10000000000) (40591753487/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (114340309/1250000000) (520718743/5000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (23014187429/10000000000) (12929537573/5000000000) hT hi12 (by norm_num)
  have hY := iadd (23928909901/10000000000) (3362564079/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-915850833/312500000) (-26547914101/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-229726703/2500000000) (-198241511/2500000000) hM hi12 (by norm_num)
  have hYI := isub (-7128565153/2500000000) (-25629007289/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1860576515199/10000000000) (-231654883623/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (132856369/312500000) (851928711/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (90410635941/2500000000) (200017974441/5000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (719193357/10000000000) (1616192197/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (362361737121/10000000000) (401652141079/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1831701667/10000000000) (-165924463/2000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-176484793059/5000000000) (-4898518847/156250000) hw hi12 (by norm_num)
  have hZI := isub (311673504541/10000000000) (352139963803/10000000000) g3 g4 (by norm_num)
  have hPR2 : (31936844397/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (6322852579/1000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4010400123/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (36994369469/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (31936844397/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4010400123/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (33/64) (17/32) (6979/512) (4658727/16777216) (31936844397/10000000000) (4010400123/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (869/64) ≤ t) (h4 : t ≤ (13931/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (869/64) ≤ t ∧ t ≤ (13931/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (301172449952891583/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4828116686196489227/512000000000000000) := imul_nn (301172449952891583/32000000000000000) (4828116686196489227/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (820105/262144) (824951/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3213/1024) (2423/262144) (by norm_num) hx2
  have hc2r : (-2000056857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999568329/5000000000) := cos_encl2 _ (3213/1024) (isub (-2000056857/2000000000) (-4999568329/5000000000) (imul_py (-4999962027/5000000000) (-9999496889/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-360231/10000000000) (360231/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-26728883/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (65701363/5000000000) := sin_encl2 _ (3213/1024) (iadd (-26728883/5000000000) (65701363/5000000000) (imul_nn (38971647/10000000000) (38973313/10000000000) pt38.2 hd2.1 (by norm_num)) (imul_nx (-92429413/10000000000) (92429413/10000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2000056857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4999568329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-26728883/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (65701363/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6919747609/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1692672851/2500000000) := imul_px (-6919747609/10000000000) (-1692672851/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-18495187/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (45462393/5000000000) := imul_px (-18495187/5000000000) (45462393/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3080252391/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (807327149/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-18495187/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (45462393/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp143 rp144 h1 h2
  have hx3r : (477347039425888841/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15304767793447825069/1024000000000000000) := imul_nn (477347039425888841/32000000000000000) (15304767793447825069/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2464911/1048576) (2495345/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1211/512) (15217/1048576) (by norm_num) hx3
  have hc3r : (-7236383621/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3516132207/5000000000) := cos_encl2 _ (1211/512) (isub (-7236383621/10000000000) (-3516132207/5000000000) (imul_py (-356734983/500000000) (-57071587/80000000) pt41.1 hd3.1 (by norm_num)) (imul_px (-101683961/10000000000) (101683961/10000000000) pt41.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (862822637/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7110397329/10000000000) := sin_encl2 _ (1211/512) (iadd (862822637/1250000000) (7110397329/10000000000) (imul_nn (7006120301/10000000000) (1751714531/2500000000) pt41.2 hd3.1 (by norm_num)) (imul_nx (-20707841/2000000000) (20707841/2000000000) pt41.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7236383621/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3516132207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (862822637/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7110397329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4036928339/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1895328043/5000000000) := imul_px (-4036928339/10000000000) (-1895328043/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (93018797/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3966644941/10000000000) := imul_nn (93018797/250000000) (3966644941/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-239168987/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-56134749/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1841880753/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4057569727/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp145 rp146 h1 h2
  have hx4r : (602344899906187251/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (965623337238679309/51200000000000000) := imul_nn (602344899906187251/32000000000000000) (965623337238679309/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6560841/1048576) (6599607/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3213/512) (19383/1048576) (by norm_num) hx4
  have hc4r : (499827347/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000227411/2000000000) := cos_encl2 _ (3213/512) (isub (499827347/500000000) (2000227411/2000000000) (imul_nn (4998993889/5000000000) (9999696217/10000000000) pt44.1 hd4.1 (by norm_num)) (imul_nx (-720419/5000000000) (720419/5000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-262791111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (106912363/10000000000) := sin_encl2 _ (3213/512) (iadd (-262791111/10000000000) (106912363/10000000000) (imul_py (-77946033/10000000000) (-15586543/2000000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-92422539/5000000000) (92422539/5000000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (499827347/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2000227411/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-262791111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (106912363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4583435519/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4788562293/10000000000) := imul_nn (4583435519/10000000000) (4788562293/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-62912427/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (51189831/10000000000) := imul_px (-62912427/5000000000) (51189831/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3626759571/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4227214803/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (889484163/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2054379779/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp147 rp148 h1 h2
  have hx5r : (1398601545904422123/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2242107955813184569/102400000000000000) := imul_nn (1398601545904422123/64000000000000000) (2242107955813184569/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3149493/1048576) (3194187/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6195/2048) (22347/1048576) (by norm_num) hx5
  have hc5r : (-9956806439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4952463103/5000000000) := cos_encl2 _ (6195/2048) (isub (-9956806439/10000000000) (-4952463103/5000000000) (imul_py (-9931994079/10000000000) (-4964869283/5000000000) pt47.1 hd5.1 (by norm_num)) (imul_px (-620309/250000000) (620309/250000000) pt47.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (476162007/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1375924961/10000000000) := sin_encl2 _ (6195/2048) (iadd (476162007/5000000000) (1375924961/10000000000) (imul_nn (36374759/312500000) (1164256687/10000000000) pt47.2 hd5.1 (by norm_num)) (imul_nx (-105834137/5000000000) (105834137/5000000000) pt47.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9956806439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4952463103/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (476162007/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1375924961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2117202437/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-801143711/2000000000) := imul_px (-2117202437/5000000000) (-801143711/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (385135829/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (585149807/10000000000) := imul_nn (385135829/10000000000) (585149807/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-607645303/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (27687031/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3943072481/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (938781873/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp149 rp150 h1 h2
  have hx6r : (1557038978758368149/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4992200233165686559/204800000000000000) := imul_nn (1557038978758368149/64000000000000000) (4992200233165686559/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1436333/262144) (1448787/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5635/1024) (6227/262144) (by norm_num) hx6
  have hc6r : (3469115621/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3637219213/5000000000) := cos_encl2 _ (5635/1024) (isub (3469115621/5000000000) (3637219213/5000000000) (imul_nn (88816653/125000000) (1776834357/2500000000) pt50.1 hd6.1 (by norm_num)) (imul_nx (-83550499/5000000000) (83550499/5000000000) pt50.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-56276873/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3431898991/5000000000) := sin_encl2 _ (5635/1024) (iadd (-56276873/78125000) (-3431898991/5000000000) (imul_py (-3517305599/5000000000) (-219769579/312500000) pt50.2 hd6.1 (by norm_num)) (imul_px (-84414273/5000000000) (84414273/5000000000) pt50.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3469115621/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3637219213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-56276873/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3431898991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2532436273/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2808062713/10000000000) := imul_nn (2532436273/10000000000) (2808062713/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1390327979/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2505268327/10000000000) := imul_px (-1390327979/5000000000) (-2505268327/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (192479097/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3029558961/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1162416523/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1094320519/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp151 rp152 h1 h2
  have hx7r : (1690995919528255351/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6777118571625494481/256000000000000000) := imul_nn (1690995919528255351/64000000000000000) (6777118571625494481/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (337921/262144) (351487/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2693/2048) (6783/262144) (by norm_num) hx7
  have hc7r : (455910171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2781053789/10000000000) := cos_encl2 _ (2693/2048) (isub (455910171/2000000000) (2781053789/10000000000) (imul_nn (316234841/1250000000) (632681479/2500000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-250327873/10000000000) (250327873/10000000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9605751529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9739955689/10000000000) := sin_encl2 _ (2693/2048) (iadd (9605751529/10000000000) (9739955689/10000000000) (imul_nn (4835617147/5000000000) (2418618231/2500000000) pt53.2 hd7.1 (by norm_num)) (imul_px (-13096553/2000000000) (13096553/2000000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (455910171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2781053789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9605751529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9739955689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (762924339/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (494562533/5000000000) := imul_nn (762924339/10000000000) (494562533/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (321487087/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3464166839/10000000000) := imul_nn (321487087/1000000000) (3464166839/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2687715309/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4018684027/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4377287393/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5652807877/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp153 rp154 h1 h2
  have hx8r : (1807034699718964969/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28968700117154207837/1024000000000000000) := imul_nn (1807034699718964969/64000000000000000) (28968700117154207837/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1626225/524288) (1655183/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6409/2048) (14479/524288) (by norm_num) hx8
  have hc8r : (-10002624651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4996037177/5000000000) := cos_encl2 _ (6409/2048) (isub (-10002624651/10000000000) (-4996037177/5000000000) (imul_py (-9999256039/10000000000) (-4997721483/5000000000) pt56.1 hd8.1 (by norm_num)) (imul_px (-842153/2500000000) (842153/2500000000) pt56.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7710639/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (199061331/5000000000) := sin_encl2 _ (6409/2048) (iadd (-7710639/500000000) (199061331/5000000000) (imul_nn (121931683/10000000000) (121978199/10000000000) pt56.2 hd8.1 (by norm_num)) (imul_nx (-276144463/10000000000) (276144463/10000000000) pt56.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10002624651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4996037177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7710639/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (199061331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3313962757/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-620436519/2000000000) := imul_px (-3313962757/10000000000) (-620436519/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-12773033/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (32975437/2500000000) := imul_px (-12773033/2500000000) (32975437/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-78280931/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (114562679/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4326195261/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (46277677/80000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp155 rp156 h1 h2
  have hx9r : (477347039426090449/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30609535586883293341/1024000000000000000) := imul_nn (477347039426090449/16000000000000000) (30609535586883293341/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4929823/1048576) (4990689/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1211/256) (30433/1048576) (by norm_num) hx9
  have hc9r : (-13684071/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (235486059/5000000000) := cos_encl2 _ (1211/256) (isub (-13684071/1250000000) (235486059/5000000000) (imul_nn (180711703/10000000000) (180787847/10000000000) pt59.1 hd9.1 (by norm_num)) (imul_nx (-290184271/10000000000) (290184271/10000000000) pt59.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2500903173/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988907583/10000000000) := sin_encl2 _ (1211/256) (iadd (-2500903173/2500000000) (-9988907583/10000000000) (imul_py (-1999673131/2000000000) (-499707731/500000000) pt59.2 hd9.1 (by norm_num)) (imul_px (-5247037/10000000000) (5247037/10000000000) pt59.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-13684071/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (235486059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2500903173/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9988907583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-34069373/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (146573019/10000000000) := imul_px (-34069373/10000000000) (146573019/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1556631117/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-22674951/78125000) := imul_px (-1556631117/5000000000) (-22674951/78125000) hp9 hs9 (by norm_num)
  have hS9 : (-660316821/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1063074451/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1212933027/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2882315897/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp157 rp158 h1 h2
  have hx10r : (200094644581101259/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16038656465256240639/512000000000000000) := imul_nn (200094644581101259/6400000000000000) (16038656465256240639/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (3214957/524288) (3246995/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (12621/2048) (16019/524288) (by norm_num) hx10
  have hc10r : (9885992469/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964136057/10000000000) := cos_encl2 _ (12621/2048) (isub (9885992469/10000000000) (9964136057/10000000000) (imul_nn (9922747371/10000000000) (1985476231/2000000000) pt62.1 hd10.1 (by norm_num)) (imul_nx (-18377451/5000000000) (18377451/5000000000) pt62.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1506275511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-449537609/5000000000) := sin_encl2 _ (12621/2048) (iadd (-1506275511/10000000000) (-449537609/5000000000) (imul_py (-300739029/2500000000) (-1202394613/10000000000) pt62.2 hd10.1 (by norm_num)) (imul_px (-60663879/2000000000) (60663879/2000000000) pt62.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9885992469/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9964136057/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1506275511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-449537609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (541439591/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (366521827/1250000000) := imul_nn (541439591/2000000000) (366521827/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (-443255973/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-123102187/5000000000) := imul_px (-443255973/10000000000) (-123102187/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1023440567/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3995249067/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (384838527/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2636111523/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp159 rp160 h1 h2
  have hx11r : (1041885496030485073/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33405079045366532853/1024000000000000000) := imul_nn (1041885496030485073/32000000000000000) (33405079045366532853/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1198513/1048576) (1265231/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1203/1024) (33359/1048576) (by norm_num) hx11
  have hc11r : (3561763733/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1037687471/2500000000) := cos_encl2 _ (1203/1024) (isub (3561763733/10000000000) (1037687471/2500000000) (imul_nn (154211233/400000000) (482154099/1250000000) pt65.1 hd11.1 (by norm_num)) (imul_px (-73379273/2500000000) (73379273/2500000000) pt65.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (909876373/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4674428871/5000000000) := sin_encl2 _ (1203/1024) (iadd (909876373/1000000000) (4674428871/5000000000) (imul_nn (368859051/400000000) (9226145197/10000000000) pt65.2 hd11.1 (by norm_num)) (imul_px (-24542509/2000000000) (24542509/2000000000) pt65.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (3561763733/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1037687471/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (909876373/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4674428871/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (924445923/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (58057313/500000000) := imul_nn (924445923/10000000000) (58057313/500000000) hp11 hc11 (by norm_num)
  have hi11 : (472311791/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1307642173/5000000000) := imul_nn (472311791/2000000000) (1307642173/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2971327057/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5156395327/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3131236009/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5251395869/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp161 rp162 h1 h2
  have hx12r : (2159383878664957747/64000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34617234538209068383/1024000000000000000) := imul_nn (2159383878664957747/64000000000000000) (34617234538209068383/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2437355/1048576) (2506517/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1207/512) (34581/1048576) (by norm_num) hx12
  have hc12r : (-1462530367/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1710745239/2500000000) := cos_encl2 _ (1207/512) (isub (-1462530367/2000000000) (-1710745239/2500000000) (imul_py (-1415948281/2000000000) (-3537945693/5000000000) pt68.1 hd12.1 (by norm_num)) (imul_px (-23291043/1000000000) (23291043/1000000000) pt68.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3412530057/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7295866441/10000000000) := sin_encl2 _ (1207/512) (iadd (3412530057/5000000000) (7295866441/10000000000) (imul_nn (1764635747/2500000000) (7062383567/10000000000) pt68.2 hd12.1 (by norm_num)) (imul_nx (-116741437/5000000000) (116741437/5000000000) pt68.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1462530367/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1710745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3412530057/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (7295866441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1953260131/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-845620773/5000000000) := imul_px (-1953260131/10000000000) (-845620773/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (1686812413/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (389755327/2000000000) := imul_nn (1686812413/10000000000) (389755327/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (509033463/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3465153781/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2409024211/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (900021563/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp163 rp164 h1 h2
  have hx13r : (2228940991633260531/64000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3573230949880911233/102400000000000000) := imul_nn (2228940991633260531/64000000000000000) (3573230949880911233/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1788489/524288) (1824183/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (441/128) (17847/524288) (by norm_num) hx13
  have hc13r : (-9644111333/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9434971927/10000000000) := cos_encl2 _ (441/128) (isub (-9644111333/10000000000) (-9434971927/10000000000) (imul_py (-9542305923/10000000000) (-9536777337/10000000000) pt71.1 hd13.1 (by norm_num)) (imul_nx (-10180541/1000000000) (10180541/1000000000) pt71.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3315542987/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1332080719/5000000000) := sin_encl2 _ (441/128) (iadd (-3315542987/10000000000) (-1332080719/5000000000) (imul_py (-2990718589/10000000000) (-747246459/2500000000) pt71.2 hd13.1 (by norm_num)) (imul_nx (-162412199/5000000000) (162412199/5000000000) pt71.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-9644111333/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9434971927/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3315542987/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1332080719/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1234383509/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2229190793/10000000000) := imul_px (-1234383509/5000000000) (-2229190793/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-169747173/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-19670581/312500000) := imul_px (-169747173/2000000000) (-19670581/312500000) hp13 hs13 (by norm_num)
  have hS13 : (-362675023/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (308990747/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3969312557/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (821339239/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-579357651/10000000000) (680015669/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (53895822063/10000000000) (89391226083/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-16046985617/5000000000) (-28979480309/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (10611246589/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (61091761443/10000000000) := iadd (10611246589/5000000000) (61091761443/10000000000) (iadd (13329116103/2500000000) (11258905219/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-19736038069/10000000000) (3362929763/2000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-3080022147/10000000000) (-1736574243/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-2206713249/2000000000) (-255717553/312500000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-981650213/1000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (30928237207/10000000000) := isub (-981650213/1000000000) (30928237207/10000000000) (isub (-8999731913/5000000000) (9947335481/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (975270971/10000000000) (57861727/500000000) hM hr13 (by norm_num)
  have u2 := imul_px (-2309324089/2000000000) (-2136716861/2500000000) hT hi13 (by norm_num)
  have hY := iadd (-5285674737/5000000000) (-923704113/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3358632161/1000000000) (-7567057809/2500000000) hT hr13 (by norm_num)
  have v2 := imul_nx (137694067/5000000000) (397844937/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-33984166547/10000000000) (-3054361937/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-463364698887/2500000000) (-922989501953/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (869/1024) (3401123047/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (411503939957/10000000000) (7149621787/156250000) hw hr13 (by norm_num)
  have g2 := imul_px (-360831889/2500000000) (-106835843/2000000000) hwi hi13 (by norm_num)
  have hZ := iadd (410060612401/10000000000) (457041615153/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2099145101/5000000000) (-472941113/2500000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (58098367233/5000000000) (157309695409/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-161507985611/10000000000) (-59044249459/5000000000) g3 g4 (by norm_num)
  have hPR2 : (27545903299/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (17326797531/2500000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2209999977/5000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (11790835731/2500000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (27545903299/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2209999977/5000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (17/32) (9/16) (13931/1024) (4294749/16777216) (27545903299/10000000000) (2209999977/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (13931/1024) ≤ t) (h4 : t ≤ (6979/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13931/1024) ≤ t ∧ t ≤ (6979/512) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (4828116686183812017/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2418737086567030243/256000000000000000) := imul_nn (4828116686183812017/512000000000000000) (2418737086567030243/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (103105/32768) (103711/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (6463/2048) (303/32768) (by norm_num) hx2
  have hc2r : (-200006127/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998629291/5000000000) := cos_encl2 _ (6463/2048) (isub (-200006127/200000000) (-4998629291/5000000000) (imul_py (-1999799241/2000000000) (-9998568727/10000000000) pt83.1 hd2.1 (by norm_num)) (imul_nx (-262029/2000000000) (262029/2000000000) pt83.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-234144891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6152609/1250000000) := sin_encl2 _ (6463/2048) (iadd (-234144891/10000000000) (-6152609/1250000000) (imul_py (-141685911/10000000000) (-35419963/2500000000) pt83.2 hd2.1 (by norm_num)) (imul_nx (-4622949/500000000) (4622949/500000000) pt83.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-200006127/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998629291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-234144891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6152609/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6919762877/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6769419707/10000000000) := imul_px (-6919762877/10000000000) (-6769419707/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-648071/40000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-3332881/1000000000) := imul_px (-648071/40000000) (-3332881/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (3080237123/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3230580293/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-648071/40000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-3332881/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp143 rp144 h1 h2
  have hx3r : (7652383896711228359/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7667215162620944021/512000000000000000) := imul_nn (7652383896711228359/512000000000000000) (7667215162620944021/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2495007/1048576) (2525665/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4903/2048) (15329/1048576) (by norm_num) hx3
  have hc3r : (-3716477259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7233399857/10000000000) := cos_encl2 _ (4903/2048) (isub (-3716477259/5000000000) (-7233399857/10000000000) (imul_py (-1466713801/2000000000) (-733278537/1000000000) pt86.1 hd3.1 (by norm_num)) (imul_px (-99385513/10000000000) (99385513/10000000000) pt86.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6690503499/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6905646991/10000000000) := sin_encl2 _ (4903/2048) (iadd (6690503499/10000000000) (6905646991/10000000000) (imul_nn (3398856009/5000000000) (849804809/1250000000) pt86.2 hd3.1 (by norm_num)) (imul_nx (-107208519/10000000000) (107208519/10000000000) pt86.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3716477259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7233399857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6690503499/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6905646991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4146588449/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-779815137/2000000000) := imul_px (-4146588449/10000000000) (-779815137/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1803217023/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3852421803/10000000000) := imul_nn (1803217023/5000000000) (3852421803/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-533175663/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-20890481/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (430552037/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3819092993/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp145 rp146 h1 h2
  have hx4r : (9656233372374101949/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (483747417313096181/25600000000000000) := imul_nn (9656233372374101949/512000000000000000) (483747417313096181/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (10285/1048576) (49107/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (29/1024) (19411/1048576) (by norm_num) hx4
  have hc4r : (4994517717/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10001231959/10000000000) := cos_encl2 _ (29/1024) (isub (4994517717/5000000000) (10001231959/10000000000) (imul_nn (399771093/400000000) (2498997517/2500000000) pt89.1 hd4.1 (by norm_num)) (imul_px (-5241891/10000000000) (5241891/10000000000) pt89.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (98073259/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (468208761/10000000000) := sin_encl2 _ (29/1024) (iadd (98073259/10000000000) (468208761/10000000000) (imul_nn (1132467/40000000) (28316527/1000000000) pt89.2 hd4.1 (by norm_num)) (imul_px (-185043491/10000000000) (185043491/10000000000) pt89.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4994517717/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10001231959/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (98073259/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (468208761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4579991479/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2394303867/5000000000) := imul_nn (4579991479/10000000000) (2394303867/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (44966773/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (28022399/1250000000) := imul_nn (44966773/10000000000) (28022399/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3513640153/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2060056171/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3489383069/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (808654437/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp147 rp148 h1 h2
  have hx5r : (22421079558106449477/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1123226719088379521/51200000000000000) := imul_nn (22421079558106449477/1024000000000000000) (1123226719088379521/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3193991/1048576) (3238777/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3141/1024) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9988310569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990873931/2000000000) := cos_encl2 _ (3141/1024) (isub (-9988310569/10000000000) (-1990873931/2000000000) (imul_py (-2493119283/2500000000) (-2492550773/2500000000) pt92.1 hd5.1 (by norm_num)) (imul_px (-15833437/10000000000) (15833437/10000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (264139937/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477192993/5000000000) := sin_encl2 _ (3141/1024) (iadd (264139937/5000000000) (477192993/5000000000) (imul_nn (185312099/2500000000) (92677183/1250000000) pt92.2 hd5.1 (by norm_num)) (imul_nx (-106484261/5000000000) (106484261/5000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9988310569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1990873931/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (264139937/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (477192993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4247802869/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4025714317/10000000000) := imul_px (-4247802869/10000000000) (-4025714317/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (42729051/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (405878803/10000000000) := imul_nn (42729051/2000000000) (405878803/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-183540679/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3775921/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (925757081/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1112287747/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp149 rp150 h1 h2
  have hx6r : (24961001165803022651/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2500937867149761431/102400000000000000) := imul_nn (24961001165803022651/1024000000000000000) (2500937867149761431/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (90537/16384) (91319/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (5683/1024) (391/16384) (by norm_num) hx6
  have hc6r : (908411823/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7588904183/10000000000) := cos_encl2 _ (5683/1024) (isub (908411823/1250000000) (7588904183/10000000000) (imul_nn (928380201/1250000000) (7429157159/10000000000) pt95.1 hd6.1 (by norm_num)) (imul_nx (-9984189/625000000) (9984189/625000000) pt95.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3435572329/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1302929719/2000000000) := sin_encl2 _ (5683/1024) (iadd (-3435572329/5000000000) (-1302929719/2000000000) (imul_py (-1673462427/2500000000) (-1338388709/2000000000) pt95.2 hd6.1 (by norm_num)) (imul_px (-3545899/200000000) (3545899/200000000) pt95.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (908411823/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7588904183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3435572329/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1302929719/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2652543533/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2929452093/10000000000) := imul_nn (2652543533/10000000000) (2929452093/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2652384141/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2377829713/10000000000) := imul_px (-2652384141/10000000000) (-2377829713/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1918380817/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1511925059/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1050644183/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (82852851/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp151 rp152 h1 h2
  have hx7r : (27108474286476553849/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3395126732565811929/128000000000000000) := imul_nn (27108474286476553849/1024000000000000000) (3395126732565811929/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1405485/1048576) (1459667/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1399/1024) (27091/1048576) (by norm_num) hx7
  have hc7r : (1777962191/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (91383361/400000000) := cos_encl2 _ (1399/1024) (isub (1777962191/10000000000) (91383361/400000000) (imul_nn (2030934083/10000000000) (2031612133/10000000000) pt98.1 hd7.1 (by norm_num)) (imul_px (-63242973/2500000000) (63242973/2500000000) pt98.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9735696411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (307623179/312500000) := sin_encl2 _ (1399/1024) (iadd (9735696411/10000000000) (307623179/312500000) (imul_nn (2447046281/2500000000) (1958290603/2000000000) pt98.2 hd7.1 (by norm_num)) (imul_px (-52488713/10000000000) (52488713/10000000000) pt98.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1777962191/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (91383361/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9735696411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (307623179/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (148762927/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (812547867/10000000000) := imul_nn (148762927/2500000000) (812547867/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1629180533/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (875287773/2500000000) := imul_nn (1629180533/5000000000) (875287773/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (100537301/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (767279597/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4309005249/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5572472367/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp153 rp154 h1 h2
  have hx8r : (28968700117128769831/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14512422519389793733/512000000000000000) := imul_nn (28968700117128769831/1024000000000000000) (14512422519389793733/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (827589/262144) (842043/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (3261/1024) (7227/262144) (by norm_num) hx8
  have hc8r : (-2500652703/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9975124549/10000000000) := cos_encl2 _ (3261/1024) (isub (-2500652703/2500000000) (-9975124549/10000000000) (imul_py (-4995383013/5000000000) (-1997393867/2000000000) pt101.1 hd8.1 (by norm_num)) (imul_nx (-5922393/5000000000) (5922393/5000000000) pt101.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-705077899/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7702371/500000000) := sin_encl2 _ (3261/1024) (iadd (-705077899/10000000000) (-7702371/500000000) (imul_py (-429644297/10000000000) (-214740511/5000000000) pt101.2 hd8.1 (by norm_num)) (imul_nx (-137716801/5000000000) (137716801/5000000000) pt101.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2500652703/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9975124549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-705077899/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7702371/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-828489543/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-619384057/2000000000) := imul_px (-828489543/2500000000) (-619384057/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-233598879/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-47826227/10000000000) := imul_px (-233598879/10000000000) (-47826227/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-800525647/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7394777/100000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (407540637/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (276232307/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp155 rp156 h1 h2
  have hx9r : (7652383896714460351/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15334430325235697669/512000000000000000) := imul_nn (7652383896714460351/256000000000000000) (15334430325235697669/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1247643/262144) (1262949/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (9807/2048) (7653/262144) (by norm_num) hx9
  have hc9r : (469699307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1052207567/10000000000) := cos_encl2 _ (9807/2048) (isub (469699307/10000000000) (1052207567/10000000000) (imul_nn (152158253/2000000000) (761115609/10000000000) pt104.1 hd9.1 (by norm_num)) (imul_nx (-145545979/5000000000) (145545979/5000000000) pt104.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9993212999/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-621532757/625000000) := sin_encl2 _ (9807/2048) (iadd (-9993212999/10000000000) (-621532757/625000000) (imul_py (-4985496541/5000000000) (-9966744029/10000000000) pt104.2 hd9.1 (by norm_num)) (imul_px (-22219917/10000000000) (22219917/10000000000) pt104.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (469699307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1052207567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9993212999/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-621532757/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (136476617/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (327461507/10000000000) := imul_nn (136476617/10000000000) (327461507/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1555012853/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2889497593/10000000000) := imul_px (-1555012853/5000000000) (-2889497593/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-66404903/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1066939207/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (120672583/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2635148547/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp157 rp158 h1 h2
  have hx10r : (3207731293048701541/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8034870682005836151/256000000000000000) := imul_nn (3207731293048701541/102400000000000000) (8034870682005836151/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (811697/131072) (819663/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (12745/2048) (3983/131072) (by norm_num) hx10
  have hc10r : (155611531/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (100002151/100000000) := cos_encl2 _ (12745/2048) (isub (155611531/156250000) (100002151/100000000) (imul_nn (9977372143/10000000000) (9981980941/10000000000) pt107.1 hd10.1 (by norm_num)) (imul_nx (-18234159/10000000000) (18234159/10000000000) pt107.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-451689157/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9263713/312500000) := sin_encl2 _ (12745/2048) (iadd (-451689157/5000000000) (-9263713/312500000) (imul_py (-60004709/1000000000) (-14994251/250000000) pt107.2 hd10.1 (by norm_num)) (imul_px (-37916403/1250000000) (37916403/1250000000) pt107.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (155611531/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (100002151/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-451689157/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9263713/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (545445651/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2942791699/10000000000) := imul_nn (545445651/2000000000) (2942791699/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-265839703/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-40588669/5000000000) := imul_px (-265839703/10000000000) (-40588669/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (82527169/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2004865453/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (699540961/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2553971209/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp159 rp160 h1 h2
  have hx11r : (16702539522670526527/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16734911108866056477/512000000000000000) := imul_nn (16702539522670526527/512000000000000000) (16734911108866056477/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1264721/1048576) (1331119/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2535/2048) (33199/1048576) (by norm_num) hx11
  have hc11r : (2967972989/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (356804597/1000000000) := cos_encl2 _ (2535/2048) (isub (2967972989/10000000000) (356804597/1000000000) (imul_nn (3267190293/10000000000) (1634414333/5000000000) pt110.1 hd11.1 (by norm_num)) (imul_px (-37402163/1250000000) (37402163/1250000000) pt110.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (186848347/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4777071553/5000000000) := sin_encl2 _ (2535/2048) (iadd (186848347/200000000) (4777071553/5000000000) (imul_nn (1889182369/2000000000) (9450648611/10000000000) pt110.2 hd11.1 (by norm_num)) (imul_px (-20698899/2000000000) (20698899/2000000000) pt110.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2967972989/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (356804597/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (186848347/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4777071553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (385164589/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (998138493/10000000000) := imul_nn (385164589/5000000000) (998138493/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1212399289/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (66817791/250000000) := imul_nn (1212399289/5000000000) (66817791/250000000) hp11 hs11 (by norm_num)
  have hS11 : (2833508403/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5007869399/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3124339539/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5226682849/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp161 rp162 h1 h2
  have hx12r : (34617234538183574653/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17342163508876684247/512000000000000000) := imul_nn (34617234538183574653/1024000000000000000) (17342163508876684247/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2506057/1048576) (2575031/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2481/1024) (34487/1048576) (by norm_num) hx12
  have hc12r : (-774290837/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826431433/2500000000) := cos_encl2 _ (2481/1024) (isub (-774290837/1000000000) (-1826431433/2500000000) (imul_py (-1505270477/2000000000) (-7522281717/10000000000) pt113.1 hd12.1 (by norm_num)) (imul_px (-43311197/2000000000) (43311197/2000000000) pt113.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (791659849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1707978477/2500000000) := sin_encl2 _ (2481/1024) (iadd (791659849/1250000000) (1707978477/2500000000) (imul_nn (822601969/1250000000) (1646094237/2500000000) pt113.2 hd12.1 (by norm_num)) (imul_nx (-773553/31250000) (773553/31250000) pt113.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-774290837/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1826431433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (791659849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1707978477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1034092321/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-451402209/2500000000) := imul_px (-1034092321/5000000000) (-451402209/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (313053749/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1824851689/10000000000) := imul_nn (313053749/2000000000) (1824851689/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (765323761/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3202260563/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1172402071/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3525767269/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp163 rp164 h1 h2
  have hx13r : (35732309498783604669/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1790078156573029897/51200000000000000) := imul_nn (35732309498783604669/1024000000000000000) (1790078156573029897/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3647835/1048576) (3718821/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3597/1024) (35493/1048576) (by norm_num) hx13
  have hc13r : (-4721015329/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459559571/500000000) := cos_encl2 _ (3597/1024) (isub (-4721015329/5000000000) (-459559571/500000000) (imul_py (-1863856081/2000000000) (-9313941673/10000000000) pt116.1 hd13.1 (by norm_num)) (imul_nx (-122750253/10000000000) (122750253/10000000000) pt116.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-197093931/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1654454463/5000000000) := sin_encl2 _ (3597/1024) (iadd (-197093931/500000000) (-1654454463/5000000000) (imul_py (-362643251/1000000000) (-906088759/2500000000) pt116.2 hd13.1 (by norm_num)) (imul_nx (-31544611/1000000000) (31544611/1000000000) pt116.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4721015329/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-459559571/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-197093931/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1654454463/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1208518497/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2171593031/10000000000) := imul_px (-1208518497/5000000000) (-2171593031/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-504534819/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-195448099/2500000000) := imul_px (-504534819/5000000000) (-195448099/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1651713233/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (257666883/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1840269323/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3134871071/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp166 rp167 h1 h2
  have hx14r : (459558845735713649/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2302247637923890601/64000000000000000) := imul_nn (459558845735713649/12800000000000000) (2302247637923890601/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2352535/524288) (2389097/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (9261/2048) (18281/524288) (by norm_num) hx14
  have hc14r : (-2235057259/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1549146401/10000000000) := cos_encl2 _ (9261/2048) (isub (-2235057259/10000000000) (-1549146401/10000000000) (imul_py (-1892677107/10000000000) (-1891526553/10000000000) pt165.1 hd14.1 (by norm_num)) (imul_nx (-42797519/1250000000) (42797519/1250000000) pt165.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9885249557/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9747291817/10000000000) := sin_encl2 _ (9261/2048) (iadd (-9885249557/10000000000) (-9747291817/10000000000) (imul_py (-2454813809/2500000000) (-4906643069/5000000000) pt165.2 hd14.1 (by norm_num)) (imul_nx (-65994321/10000000000) (65994321/10000000000) pt165.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-2235057259/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1549146401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9885249557/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9747291817/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-550057869/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-351071187/10000000000) := imul_px (-550057869/10000000000) (-351071187/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2432805369/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-220895411/1000000000) := imul_px (-2432805369/10000000000) (-220895411/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1100885551/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (135919269/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1247733277/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (63449813/156250000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp169 rp170 h1 h2
  have hx15r : (37725847351541806301/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (73826102943353761/2000000000000000) := imul_nn (37725847351541806301/1024000000000000000) (73826102943353761/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (5689277/1048576) (5764163/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (11185/2048) (37443/1048576) (by norm_num) hx15
  have hc15r : (81793583/125000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1767711433/2500000000) := cos_encl2 _ (11185/2048) (isub (81793583/125000000) (1767711433/2500000000) (imul_nn (6804995553/10000000000) (6809336819/10000000000) pt168.1 hd15.1 (by norm_num)) (imul_nx (-261508913/10000000000) (261508913/10000000000) pt168.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-7566601543/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1415126217/2000000000) := sin_encl2 _ (11185/2048) (iadd (-7566601543/10000000000) (-1415126217/2000000000) (imul_py (-7323450833/10000000000) (-1463756359/2000000000) pt168.2 hd15.1 (by norm_num)) (imul_px (-24315071/1000000000) (24315071/1000000000) pt168.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (81793583/125000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1767711433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-7566601543/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1415126217/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1426453531/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1677541083/10000000000) := imul_nn (1426453531/10000000000) (1677541083/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1795157953/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1542458861/10000000000) := imul_px (-1795157953/10000000000) (-1542458861/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-775317571/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (589284357/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-136856169/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (2518329171/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp172 rp173 h1 h2
  have hx16r : (19312466744754653951/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4837474173129419451/128000000000000000) := imul_nn (19312466744754653951/512000000000000000) (4837474173129419451/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (21543/1048576) (98265/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (117/2048) (38361/1048576) (by norm_num) hx16
  have hc16r : (995611627/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000914899/2000000000) := cos_encl2 _ (117/2048) (isub (995611627/1000000000) (2000914899/2000000000) (imul_nn (4988502443/5000000000) (9983685879/10000000000) pt171.1 hd16.1 (by norm_num)) (imul_px (-2611077/1250000000) (2611077/1250000000) pt171.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (102677047/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (936220531/10000000000) := sin_encl2 _ (117/2048) (iadd (102677047/5000000000) (936220531/10000000000) (imul_nn (114119253/2000000000) (14274459/250000000) pt171.2 hd16.1 (by norm_num)) (imul_px (-365242171/10000000000) (365242171/10000000000) pt171.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (995611627/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2000914899/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (102677047/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (936220531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (418602863/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (573390043/2500000000) := imul_nn (418602863/2000000000) (573390043/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (43170353/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (21462963/1000000000) := imul_nn (43170353/10000000000) (21462963/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (164712093/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1453343/3125000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-504254323/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (2732958801/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-4360029/20000000) (-23059693/400000000) hM hS16 (by norm_num)
  have e2 := imul_px (-6873419767/10000000000) (7450515419/2000000000) hT hI16 (by norm_num)
  have e3 := icmul (418602863/125000000) (573390043/156250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (24434794773/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (36686523761/5000000000) := iadd (24434794773/10000000000) (36686523761/5000000000) (iadd (-9053434267/10000000000) (3667608477/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17926595059/10000000000) (31696502491/5000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (-640537219/5000000000) (118184607/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (43170353/625000000) (21462963/62500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (2851230353/2000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (15995838443/2500000000) := isub (2851230353/2000000000) (15995838443/2500000000) (isub (3538045169/2000000000) (3233703971/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1075106331/10000000000) (-457846881/5000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (58731073/1000000000) (585117261/2000000000) hT hi16 (by norm_num)
  have hY := iadd (-487795601/10000000000) (2009892543/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (889824903/312500000) (31263196173/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-2515191/250000000) (-18887029/10000000000) hM hi16 (by norm_num)
  have hYI := isub (1139731357/400000000) (31363803813/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1860639991761/10000000000) (-1853146295547/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8502807617/10000000000) (17038574219/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-213374488977/5000000000) (-96966543109/2500000000) hw hr16 (by norm_num)
  have g2 := imul_nn (917673/250000000) (365698289/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-213356135517/5000000000) (-387500474147/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (889824903/5000000000) (1953949761/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-399348473/100000000) (-8000097973/10000000000) hw hi16 (by norm_num)
  have hZI := isub (9779747779/10000000000) (21921373411/5000000000) g3 g4 (by norm_num)
  have hPR2 : (5301847189/2500000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (71598713687/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-343703489/2500000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (999301189/200000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5301847189/2500000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 16 σ t (17/32) (9/16) (6979/512) (961549/4194304) (5301847189/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (6979/512) ≤ t) (h4 : t ≤ (13985/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6979/512) ≤ t ∧ t ≤ (13985/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp84 rp85 h1 h2
  have hx2r : (2418737086560679353/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (969366332014326349/102400000000000000) := imul_nn (2418737086560679353/256000000000000000) (969366332014326349/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3318749/1048576) (3338275/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6501/2048) (9763/1048576) (by norm_num) hx2
  have hc2r : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4995583383/5000000000) := cos_encl2 _ (6501/2048) (isub (-9997692533/10000000000) (-4995583383/5000000000) (imul_py (-4997323129/5000000000) (-9994213041/10000000000) pt174.1 hd2.1 (by norm_num)) (imul_nx (-121851/400000000) (121851/400000000) pt174.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234107567/10000000000) := sin_encl2 _ (6501/2048) (iadd (-52529563/1250000000) (-234107567/10000000000) (imul_py (-327179127/10000000000) (-20447809/625000000) pt174.2 hd2.1 (by norm_num)) (imul_nx (-93057377/10000000000) (93057377/10000000000) pt174.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4995583383/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-234107567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3534718927/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-698871837/1000000000) := imul_px (-3534718927/5000000000) (-698871837/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-37144019/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-81877917/5000000000) := imul_px (-37144019/1250000000) (-81877917/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1465281073/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (301128163/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-37144019/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-81877917/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp87 rp88 h1 h2
  have hx3r : (3833607581304117631/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3072818571407190203/204800000000000000) := imul_nn (3833607581304117631/256000000000000000) (3072818571407190203/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (631415/262144) (639113/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4963/2048) (3849/262144) (by norm_num) hx3
  have hc3r : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3716065983/5000000000) := cos_encl2 _ (4963/2048) (isub (-1906547359/2500000000) (-3716065983/5000000000) (imul_py (-1505913303/2000000000) (-7528754887/10000000000) pt175.1 hd3.1 (by norm_num)) (imul_px (-96622921/10000000000) (96622921/10000000000) pt175.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6691256079/10000000000) := sin_encl2 _ (4963/2048) (iadd (6469436947/10000000000) (6691256079/10000000000) (imul_nn (6579991839/10000000000) (6580701187/10000000000) pt175.2 hd3.1 (by norm_num)) (imul_nx (-27638723/2500000000) (27638723/2500000000) pt175.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3716065983/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6691256079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4402983809/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-210895669/500000000) := imul_px (-4402983809/10000000000) (-210895669/500000000) hp3 hc3 (by norm_num)
  have hi3 : (917890209/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1931599813/5000000000) := imul_nn (917890209/2500000000) (1931599813/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1472421663/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-4826527/40000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (843602171/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (231215237/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp90 rp91 h1 h2
  have hx4r : (4837474173124603941/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (193873266402741083/10240000000000000) := imul_nn (4837474173124603941/256000000000000000) (193873266402741083/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (48757/1048576) (87435/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (133/2048) (19339/1048576) (by norm_num) hx4
  have hc4r : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497722319/2500000000) := cos_encl2 _ (133/2048) (isub (2491313631/2500000000) (2497722319/2500000000) (imul_nn (9977223321/10000000000) (9978920479/10000000000) pt176.1 hd4.1 (by norm_num)) (imul_px (-11968797/10000000000) (11968797/10000000000) pt176.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (832999993/10000000000) := sin_encl2 _ (133/2048) (iadd (464805011/10000000000) (832999993/10000000000) (imul_nn (162211829/2500000000) (81119711/1250000000) pt176.2 hd4.1 (by norm_num)) (imul_px (-36808461/2000000000) (36808461/2000000000) pt176.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497722319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (832999993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4875858391/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (499544583/1000000000) := imul_nn (4875858391/10000000000) (499544583/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (227422531/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3253907/78125000) := imul_nn (227422531/10000000000) (3253907/78125000) hp4 hs4 (by norm_num)
  have hS4 : (425429591/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2960011/7812500) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (720366243/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (257246493/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp93 rp94 h1 h2
  have hx5r : (11232267190871072493/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (450159784108066703/20480000000000000) := imul_nn (11232267190871072493/512000000000000000) (450159784108066703/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3238489/1048576) (3283367/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6369/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985889327/10000000000) := cos_encl2 _ (6369/2048) (isub (-2000351089/2000000000) (-9985889327/10000000000) (imul_py (-9994966657/10000000000) (-1998535623/2000000000) pt177.1 hd5.1 (by norm_num)) (imul_px (-1697197/2500000000) (1697197/2500000000) pt177.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (132781939/2500000000) := sin_encl2 _ (6369/2048) (iadd (51640289/5000000000) (132781939/2500000000) (imul_nn (317167847/10000000000) (317240487/10000000000) pt177.2 hd5.1 (by norm_num)) (imul_nx (-213887269/10000000000) (213887269/10000000000) pt177.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9985889327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (132781939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4472922749/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4354920201/10000000000) := imul_px (-4472922749/10000000000) (-4354920201/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2815089/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (118763823/5000000000) := imul_nn (2815089/625000000) (118763823/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1069486021/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-566106121/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3646872639/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2176735767/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp96 rp97 h1 h2
  have hx6r : (12504689335736077459/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1002310247086671833/40960000000000000) := imul_nn (12504689335736077459/512000000000000000) (1002310247086671833/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5844157/1048576) (5893955/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11463/2048) (24899/1048576) (by norm_num) hx6
  have hc6r : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7888168643/10000000000) := cos_encl2 _ (11463/2048) (isub (3792574983/5000000000) (7888168643/10000000000) (imul_nn (773556857/1000000000) (7737750039/10000000000) pt178.1 hd6.1 (by norm_num)) (imul_nx (-37604651/2500000000) (37604651/2500000000) pt178.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6149082387/10000000000) := sin_encl2 _ (11463/2048) (iadd (-1629585583/2500000000) (-6149082387/10000000000) (imul_py (-6334605303/10000000000) (-791602427/1250000000) pt178.2 hd6.1 (by norm_num)) (imul_px (-183737029/10000000000) (183737029/10000000000) pt178.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7888168643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6149082387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1505565971/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3220332421/10000000000) := imul_nn (1505565971/5000000000) (3220332421/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-665275747/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-244104579/1000000000) := imul_px (-665275747/2500000000) (-244104579/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1941645921/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (26542263/100000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (985769651/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (119526609/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp99 rp100 h1 h2
  have hx7r : (13580506930250511041/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1360677671727550647/51200000000000000) := imul_nn (13580506930250511041/512000000000000000) (1360677671727550647/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (729643/524288) (756693/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2903/2048) (13525/524288) (by norm_num) hx7
  have hc7r : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (111381391/625000000) := cos_encl2 _ (2903/2048) (isub (635854093/5000000000) (111381391/625000000) (imul_nn (1526651147/10000000000) (305431859/2000000000) pt179.1 hd7.1 (by norm_num)) (imul_px (-254942961/10000000000) (254942961/10000000000) pt179.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480524309/2500000000) := sin_encl2 _ (2903/2048) (iadd (1968003389/2000000000) (2480524309/2500000000) (imul_nn (4939706453/5000000000) (395308051/400000000) pt179.2 hd7.1 (by norm_num)) (imul_px (-39395961/10000000000) (39395961/10000000000) pt179.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (111381391/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2480524309/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (3730127/80000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (134714319/2000000000) := imul_nn (3730127/80000000) (134714319/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (22548727/62500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (375020167/1000000000) := imul_nn (22548727/62500000) (375020167/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (601977949/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (665559579/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4593565971/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2831313707/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp102 rp103 h1 h2
  have hx8r : (14512422519377050079/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5816197992080993419/204800000000000000) := imul_nn (14512422519377050079/512000000000000000) (5816197992080993419/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3367849/1048576) (3425367/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3317/1024) (28759/1048576) (by norm_num) hx8
  have hc8r : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2480464623/2500000000) := cos_encl2 _ (3317/1024) (isub (-9979089269/10000000000) (-2480464623/2500000000) (imul_py (-4976172741/5000000000) (-9948602279/10000000000) pt180.1 hd8.1 (by norm_num)) (imul_nx (-26743787/10000000000) (26743787/10000000000) pt180.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-350886381/5000000000) := sin_encl2 _ (3317/1024) (iadd (-1248059891/10000000000) (-350886381/5000000000) (imul_py (-975099701/10000000000) (-121841619/1250000000) pt180.2 hd8.1 (by norm_num)) (imul_nx (-27296019/1000000000) (27296019/1000000000) pt180.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2480464623/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-350886381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3528142273/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-679152139/2000000000) := imul_px (-3528142273/10000000000) (-679152139/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-88251197/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-48036411/2000000000) := imul_px (-88251197/2000000000) (-48036411/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1120230477/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-169907/25000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2076154993/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5422445359/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp105 rp106 h1 h2
  have hx9r : (3833607581305736759/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6145637142811899467/204800000000000000) := imul_nn (3833607581305736759/128000000000000000) (6145637142811899467/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5051121/1048576) (5112079/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9925/2048) (30479/1048576) (by norm_num) hx9
  have hc9r : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (101381731/625000000) := cos_encl2 _ (9925/2048) (isub (261349871/2500000000) (101381731/625000000) (imul_nn (133347181/1000000000) (133403537/1000000000) pt181.1 hd9.1 (by norm_num)) (imul_nx (-144036163/5000000000) (144036163/5000000000) pt181.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493382743/500000000) := sin_encl2 _ (9925/2048) (iadd (-2487348621/2500000000) (-493382743/500000000) (imul_py (-396424721/400000000) (-9906431319/10000000000) pt181.2 hd9.1 (by norm_num)) (imul_px (-38776459/10000000000) (38776459/10000000000) pt181.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (101381731/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-493382743/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (336705959/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (67587853/1250000000) := imul_nn (336705959/10000000000) (67587853/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-331646641/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3178209137/10000000000) := imul_px (-331646641/1000000000) (-3178209137/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-391762259/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (59092503/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (104480447/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1122118111/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp108 rp109 h1 h2
  have hx10r : (1606974136399891469/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3220165252553420793/102400000000000000) := imul_nn (1606974136399891469/51200000000000000) (3220165252553420793/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6556947/1048576) (6620909/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12869/2048) (31981/1048576) (by norm_num) hx10
  have hc10r : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000076539/5000000000) := cos_encl2 _ (12869/2048) (isub (2498798319/2500000000) (5000076539/5000000000) (imul_nn (4997673817/5000000000) (7812499/7812500) pt182.1 hd10.1 (by norm_num)) (imul_px (-77179/5000000000) (77179/5000000000) pt182.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (19378471/625000000) := sin_encl2 _ (12869/2048) (iadd (-299935909/10000000000) (19378471/625000000) (imul_nn (1264659/2500000000) (5060991/10000000000) pt182.2 hd10.1 (by norm_num)) (imul_px (-60998909/2000000000) (60998909/2000000000) pt182.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5000076539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (19378471/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (762265019/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3162327537/10000000000) := imul_nn (762265019/2500000000) (3162327537/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-94848107/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (12256027/1250000000) := imul_px (-94848107/10000000000) (12256027/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1132767779/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3635067561/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (740995469/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1171142219/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp111 rp112 h1 h2
  have hx11r : (8367455554426645943/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6706913078019538611/204800000000000000) := imul_nn (8367455554426645943/256000000000000000) (6706913078019538611/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1331107/1048576) (1397853/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2665/2048) (33373/1048576) (by norm_num) hx11
  have hc11r : (1177312797/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1484766351/5000000000) := cos_encl2 _ (2665/2048) (isub (1177312797/5000000000) (1484766351/5000000000) (imul_nn (1330702417/5000000000) (1331376731/5000000000) pt183.1 hd11.1 (by norm_num)) (imul_px (-7669481/250000000) (7669481/250000000) pt183.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4774670379/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9723717453/10000000000) := sin_encl2 _ (2665/2048) (iadd (4774670379/5000000000) (9723717453/10000000000) (imul_nn (9634088141/10000000000) (963897007/1000000000) pt183.2 hd11.1 (by norm_num)) (imul_px (-84747383/10000000000) (84747383/10000000000) pt183.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1177312797/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1484766351/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4774670379/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9723717453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (136767699/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (2797963/31250000) := imul_nn (136767699/2000000000) (2797963/31250000) hp11 hc11 (by norm_num)
  have hi11 : (554670503/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (293181231/1000000000) := imul_nn (554670503/2000000000) (293181231/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (2949374053/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4530415721/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (219646749/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1318524187/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp114 rp115 h1 h2
  have hx12r : (17342163508863912677/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6950283899459533721/204800000000000000) := imul_nn (17342163508863912677/512000000000000000) (6950283899459533721/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (321845/131072) (330443/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (637/256) (4299/131072) (by norm_num) hx12
  have hc12r : (-2035027857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7737125823/10000000000) := cos_encl2 _ (637/256) (isub (-2035027857/2500000000) (-7737125823/10000000000) (imul_py (-7940754211/10000000000) (-49603019/62500000) pt184.1 hd12.1 (by norm_num)) (imul_px (-199357217/10000000000) (199357217/10000000000) pt184.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1453619023/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (253545573/400000000) := sin_encl2 _ (637/256) (iadd (1453619023/2500000000) (253545573/400000000) (imul_nn (37968269/62500000) (6078192377/10000000000) pt184.2 hd12.1 (by norm_num)) (imul_nx (-65111737/2500000000) (65111737/2500000000) pt184.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2035027857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-7737125823/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1453619023/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (253545573/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-293731147/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2148456471/10000000000) := imul_px (-293731147/1250000000) (-2148456471/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (403643067/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1829808661/10000000000) := imul_nn (403643067/2500000000) (1829808661/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (599524877/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (9527837/40000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1282230063/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7103905409/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp117 rp118 h1 h2
  have hx13r : (17900781565717520421/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (717416335282241671/20480000000000000) := imul_nn (17900781565717520421/512000000000000000) (717416335282241671/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1859405/524288) (1895091/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (7333/2048) (17843/524288) (by norm_num) hx13
  have hc13r : (-71847861/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1112749727/1250000000) := cos_encl2 _ (7333/2048) (isub (-71847861/78125000) (-1112749727/1250000000) (imul_py (-452594153/500000000) (-2261660241/2500000000) pt185.1 hd13.1 (by norm_num)) (imul_nx (-36160787/2500000000) (36160787/2500000000) pt185.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2279084271/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3939584989/10000000000) := sin_encl2 _ (7333/2048) (iadd (-2279084271/5000000000) (-3939584989/10000000000) (imul_py (-212505371/500000000) (-4247646111/10000000000) pt185.2 hd13.1 (by norm_num)) (imul_nx (-154030561/5000000000) (154030561/5000000000) pt185.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-71847861/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1112749727/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2279084271/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3939584989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-510131763/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2371975413/10000000000) := imul_px (-510131763/2000000000) (-2371975413/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1264209171/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1049719279/10000000000) := imul_px (-1264209171/10000000000) (-1049719279/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-975566969/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (9983837/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3864711081/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (605418613/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp187 rp188 h1 h2
  have hx14r : (230224763792229241/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (922680418867047143/25600000000000000) := imul_nn (230224763792229241/6400000000000000) (922680418867047143/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4777661/1048576) (4851011/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (9403/2048) (36675/1048576) (by norm_num) hx14
  have hc14r : (-1555046909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-171981877/2000000000) := cos_encl2 _ (9403/2048) (isub (-1555046909/10000000000) (-171981877/2000000000) (imul_py (-150980943/1250000000) (-965687/8000000) pt186.1 hd14.1 (by norm_num)) (imul_nx (-69439873/2000000000) (69439873/2000000000) pt186.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9969032893/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939234851/5000000000) := sin_encl2 _ (9403/2048) (iadd (-9969032893/10000000000) (-4939234851/5000000000) (imul_py (-992678721/1000000000) (-1984143077/2000000000) pt186.2 hd14.1 (by norm_num)) (imul_nx (-42245683/10000000000) (42245683/10000000000) pt186.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-1555046909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-171981877/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9969032893/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4939234851/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-415603993/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-13783523/625000000) := imul_px (-415603993/10000000000) (-13783523/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-666084387/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-20267827/80000000) := imul_px (-666084387/2500000000) (-20267827/80000000) hp14 hs14 (by norm_num)
  have hS14 : (-2366737931/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-210552531/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1200373533/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (704141551/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (50993191/5000000000) (591684483/5000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (654484913/400000000) (48083103471/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-2909227951/5000000000) (-96484661/312500000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (2129130661/2000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (9235792657/2000000000) := iadd (2129130661/2000000000) (9235792657/2000000000) (iadd (16464109207/10000000000) (49266472437/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16161538069/5000000000) (-2870011941/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-880176939/5000000000) (-58143093/1000000000) hM hI14 (by norm_num)
  have f3 := icmul (-4662590709/1250000000) (-141874789/40000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (1863526021/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (36191067609/10000000000) := isub (1863526021/5000000000) (36191067609/10000000000) (isub (-3967705651/1250000000) (-1109658063/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (106822303/10000000000) (207801997/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-36387461533/10000000000) (-34533487459/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-3628063923/1000000000) (-17162842731/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5675997893/10000000000) (-3006100219/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (1227153587/10000000000) (666084387/5000000000) hM hi14 (by norm_num)
  have hYI := isub (-7008166667/10000000000) (-2116626903/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-373555299759/2000000000) (-186042514801/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4267883301/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (41029140507/10000000000) (38812768547/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1137108173/10000000000) (0) hwi hi14 (by norm_num)
  have hZ := iadd (19946016167/5000000000) (38812768547/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-35474987/2000000000) (0) hwi hr14 (by norm_num)
  have g4 := imul_nx (235667344039/5000000000) (248819352851/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-497816080637/10000000000) (-235667344039/5000000000) g3 g4 (by norm_num)
  have hPR2 : (28045948609/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (64781339669/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (720121997/2500000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (9222396831/2500000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (28045948609/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (720121997/2500000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (1/2) (33/64) (13985/1024) (2241951/8388608) (28045948609/10000000000) (720121997/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (6979/512) ≤ t) (h4 : t ≤ (13985/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6979/512) ≤ t ∧ t ≤ (13985/1024) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp119 rp120 h1 h2
  have hx2r : (2418737086560679353/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (969366332014326349/102400000000000000) := imul_nn (2418737086560679353/256000000000000000) (969366332014326349/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3318749/1048576) (3338275/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6501/2048) (9763/1048576) (by norm_num) hx2
  have hc2r : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4995583383/5000000000) := cos_encl2 _ (6501/2048) (isub (-9997692533/10000000000) (-4995583383/5000000000) (imul_py (-4997323129/5000000000) (-9994213041/10000000000) pt174.1 hd2.1 (by norm_num)) (imul_nx (-121851/400000000) (121851/400000000) pt174.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234107567/10000000000) := sin_encl2 _ (6501/2048) (iadd (-52529563/1250000000) (-234107567/10000000000) (imul_py (-327179127/10000000000) (-20447809/625000000) pt174.2 hd2.1 (by norm_num)) (imul_nx (-93057377/10000000000) (93057377/10000000000) pt174.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4995583383/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-234107567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3496643029/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1728358929/2500000000) := imul_px (-3496643029/5000000000) (-1728358929/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-293951237/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-40497963/2500000000) := imul_px (-293951237/10000000000) (-40497963/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1503356971/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (771641071/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-293951237/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-40497963/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp121 rp122 h1 h2
  have hx3r : (3833607581304117631/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3072818571407190203/204800000000000000) := imul_nn (3833607581304117631/256000000000000000) (3072818571407190203/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (631415/262144) (639113/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4963/2048) (3849/262144) (by norm_num) hx3
  have hc3r : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3716065983/5000000000) := cos_encl2 _ (4963/2048) (isub (-1906547359/2500000000) (-3716065983/5000000000) (imul_py (-1505913303/2000000000) (-7528754887/10000000000) pt175.1 hd3.1 (by norm_num)) (imul_px (-96622921/10000000000) (96622921/10000000000) pt175.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6691256079/10000000000) := sin_encl2 _ (4963/2048) (iadd (6469436947/10000000000) (6691256079/10000000000) (imul_nn (6579991839/10000000000) (6580701187/10000000000) pt175.2 hd3.1 (by norm_num)) (imul_nx (-27638723/2500000000) (27638723/2500000000) pt175.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3716065983/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6691256079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-541005991/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1619581/3906250) := imul_px (-541005991/1250000000) (-1619581/3906250) hp3 hc3 (by norm_num)
  have hi3 : (1804536683/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (949362629/2500000000) := imul_nn (1804536683/5000000000) (949362629/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-660666993/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-264890769/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3315122129/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (454432333/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp123 rp124 h1 h2
  have hx4r : (4837474173124603941/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (193873266402741083/10240000000000000) := imul_nn (4837474173124603941/256000000000000000) (193873266402741083/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (48757/1048576) (87435/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (133/2048) (19339/1048576) (by norm_num) hx4
  have hc4r : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497722319/2500000000) := cos_encl2 _ (133/2048) (isub (2491313631/2500000000) (2497722319/2500000000) (imul_nn (9977223321/10000000000) (9978920479/10000000000) pt176.1 hd4.1 (by norm_num)) (imul_px (-11968797/10000000000) (11968797/10000000000) pt176.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (832999993/10000000000) := sin_encl2 _ (133/2048) (iadd (464805011/10000000000) (832999993/10000000000) (imul_nn (162211829/2500000000) (81119711/1250000000) pt176.2 hd4.1 (by norm_num)) (imul_px (-36808461/2000000000) (36808461/2000000000) pt176.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497722319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (832999993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4771378703/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1222101023/2500000000) := imul_nn (4771378703/10000000000) (1222101023/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (222549331/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (407575389/10000000000) := imul_nn (222549331/10000000000) (407575389/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3450044717/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (478605127/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (176883573/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4043034053/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp125 rp126 h1 h2
  have hx5r : (11232267190871072493/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (450159784108066703/20480000000000000) := imul_nn (11232267190871072493/512000000000000000) (450159784108066703/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3238489/1048576) (3283367/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6369/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985889327/10000000000) := cos_encl2 _ (6369/2048) (isub (-2000351089/2000000000) (-9985889327/10000000000) (imul_py (-9994966657/10000000000) (-1998535623/2000000000) pt177.1 hd5.1 (by norm_num)) (imul_px (-1697197/2500000000) (1697197/2500000000) pt177.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (132781939/2500000000) := sin_encl2 _ (6369/2048) (iadd (51640289/5000000000) (132781939/2500000000) (imul_nn (317167847/10000000000) (317240487/10000000000) pt177.2 hd5.1 (by norm_num)) (imul_nx (-213887269/10000000000) (213887269/10000000000) pt177.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9985889327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (132781939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-872368503/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-265423137/625000000) := imul_px (-872368503/2000000000) (-265423137/625000000) hp5 hc5 (by norm_num)
  have hi5 : (21961433/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (115814451/5000000000) := imul_nn (21961433/5000000000) (115814451/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-455898899/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-52241147/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1790797163/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (854932591/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp127 rp128 h1 h2
  have hx6r : (12504689335736077459/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1002310247086671833/40960000000000000) := imul_nn (12504689335736077459/512000000000000000) (1002310247086671833/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5844157/1048576) (5893955/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11463/2048) (24899/1048576) (by norm_num) hx6
  have hc6r : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7888168643/10000000000) := cos_encl2 _ (11463/2048) (isub (3792574983/5000000000) (7888168643/10000000000) (imul_nn (773556857/1000000000) (7737750039/10000000000) pt178.1 hd6.1 (by norm_num)) (imul_nx (-37604651/2500000000) (37604651/2500000000) pt178.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6149082387/10000000000) := sin_encl2 _ (11463/2048) (iadd (-1629585583/2500000000) (-6149082387/10000000000) (imul_py (-6334605303/10000000000) (-791602427/1250000000) pt178.2 hd6.1 (by norm_num)) (imul_px (-183737029/10000000000) (183737029/10000000000) pt178.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7888168643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6149082387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2928000637/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1565712907/5000000000) := imul_nn (2928000637/10000000000) (1565712907/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2587635529/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1186826709/5000000000) := imul_px (-2587635529/10000000000) (-1186826709/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2016202839/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1356748319/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (993958797/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1901009537/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp129 rp130 h1 h2
  have hx7r : (13580506930250511041/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1360677671727550647/51200000000000000) := imul_nn (13580506930250511041/512000000000000000) (1360677671727550647/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (729643/524288) (756693/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2903/2048) (13525/524288) (by norm_num) hx7
  have hc7r : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (111381391/625000000) := cos_encl2 _ (2903/2048) (isub (635854093/5000000000) (111381391/625000000) (imul_nn (1526651147/10000000000) (305431859/2000000000) pt179.1 hd7.1 (by norm_num)) (imul_px (-254942961/10000000000) (254942961/10000000000) pt179.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480524309/2500000000) := sin_encl2 _ (2903/2048) (iadd (1968003389/2000000000) (2480524309/2500000000) (imul_nn (4939706453/5000000000) (395308051/400000000) pt179.2 hd7.1 (by norm_num)) (imul_px (-39395961/10000000000) (39395961/10000000000) pt179.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (111381391/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2480524309/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (45230243/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (163350003/2500000000) := imul_nn (45230243/1000000000) (163350003/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3499752249/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1818946817/5000000000) := imul_nn (3499752249/10000000000) (1818946817/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2468505269/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (67337933/200000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2246855523/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5538903171/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp131 rp132 h1 h2
  have hx8r : (14512422519377050079/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5816197992080993419/204800000000000000) := imul_nn (14512422519377050079/512000000000000000) (5816197992080993419/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3367849/1048576) (3425367/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3317/1024) (28759/1048576) (by norm_num) hx8
  have hc8r : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2480464623/2500000000) := cos_encl2 _ (3317/1024) (isub (-9979089269/10000000000) (-2480464623/2500000000) (imul_py (-4976172741/5000000000) (-9948602279/10000000000) pt180.1 hd8.1 (by norm_num)) (imul_nx (-26743787/10000000000) (26743787/10000000000) pt180.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-350886381/5000000000) := sin_encl2 _ (3317/1024) (iadd (-1248059891/10000000000) (-350886381/5000000000) (imul_py (-975099701/10000000000) (-121841619/1250000000) pt180.2 hd8.1 (by norm_num)) (imul_nx (-27296019/1000000000) (27296019/1000000000) pt180.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2480464623/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-350886381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3415350931/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1643600609/5000000000) := imul_px (-3415350931/10000000000) (-1643600609/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-106787363/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-116251823/5000000000) := imul_px (-106787363/2500000000) (-116251823/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-473422831/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9961929/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2033280797/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (212255981/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp133 rp134 h1 h2
  have hx9r : (3833607581305736759/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6145637142811899467/204800000000000000) := imul_nn (3833607581305736759/128000000000000000) (6145637142811899467/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5051121/1048576) (5112079/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9925/2048) (30479/1048576) (by norm_num) hx9
  have hc9r : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (101381731/625000000) := cos_encl2 _ (9925/2048) (isub (261349871/2500000000) (101381731/625000000) (imul_nn (133347181/1000000000) (133403537/1000000000) pt181.1 hd9.1 (by norm_num)) (imul_nx (-144036163/5000000000) (144036163/5000000000) pt181.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493382743/500000000) := sin_encl2 _ (9925/2048) (iadd (-2487348621/2500000000) (-493382743/500000000) (imul_py (-396424721/400000000) (-9906431319/10000000000) pt181.2 hd9.1 (by norm_num)) (imul_px (-38776459/10000000000) (38776459/10000000000) pt181.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (101381731/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-493382743/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (13013697/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (522454661/10000000000) := imul_nn (13013697/400000000) (522454661/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-320453909/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-153547367/500000000) := imul_px (-320453909/1000000000) (-153547367/500000000) hp9 hs9 (by norm_num)
  have hS9 : (-621503237/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (602150093/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (107752813/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (447090437/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp135 rp136 h1 h2
  have hx10r : (1606974136399891469/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3220165252553420793/102400000000000000) := imul_nn (1606974136399891469/51200000000000000) (3220165252553420793/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6556947/1048576) (6620909/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12869/2048) (31981/1048576) (by norm_num) hx10
  have hc10r : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000076539/5000000000) := cos_encl2 _ (12869/2048) (isub (2498798319/2500000000) (5000076539/5000000000) (imul_nn (4997673817/5000000000) (7812499/7812500) pt182.1 hd10.1 (by norm_num)) (imul_px (-77179/5000000000) (77179/5000000000) pt182.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (19378471/625000000) := sin_encl2 _ (12869/2048) (iadd (-299935909/10000000000) (19378471/625000000) (imul_nn (1264659/2500000000) (5060991/10000000000) pt182.2 hd10.1 (by norm_num)) (imul_px (-60998909/2000000000) (60998909/2000000000) pt182.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5000076539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (19378471/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2941310933/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1525288029/5000000000) := imul_nn (2941310933/10000000000) (1525288029/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-9149633/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (11822919/1250000000) := imul_px (-9149633/1000000000) (11822919/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (144987981/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3652726151/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (385263087/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2330035537/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp137 rp138 h1 h2
  have hx11r : (8367455554426645943/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6706913078019538611/204800000000000000) := imul_nn (8367455554426645943/256000000000000000) (6706913078019538611/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1331107/1048576) (1397853/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2665/2048) (33373/1048576) (by norm_num) hx11
  have hc11r : (1177312797/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1484766351/5000000000) := cos_encl2 _ (2665/2048) (isub (1177312797/5000000000) (1484766351/5000000000) (imul_nn (1330702417/5000000000) (1331376731/5000000000) pt183.1 hd11.1 (by norm_num)) (imul_px (-7669481/250000000) (7669481/250000000) pt183.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4774670379/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9723717453/10000000000) := sin_encl2 _ (2665/2048) (iadd (4774670379/5000000000) (9723717453/10000000000) (imul_nn (9634088141/10000000000) (963897007/1000000000) pt183.2 hd11.1 (by norm_num)) (imul_px (-84747383/10000000000) (84747383/10000000000) pt183.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1177312797/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1484766351/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4774670379/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9723717453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (658691047/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (431211413/5000000000) := imul_nn (658691047/10000000000) (431211413/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1335682683/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (88249953/312500000) := imul_nn (1335682683/5000000000) (88249953/312500000) hp11 hs11 (by norm_num)
  have hS11 : (2978498743/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4515148977/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (172094577/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5154034033/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp139 rp140 h1 h2
  have hx12r : (17342163508863912677/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6950283899459533721/204800000000000000) := imul_nn (17342163508863912677/512000000000000000) (6950283899459533721/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (321845/131072) (330443/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (637/256) (4299/131072) (by norm_num) hx12
  have hc12r : (-2035027857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7737125823/10000000000) := cos_encl2 _ (637/256) (isub (-2035027857/2500000000) (-7737125823/10000000000) (imul_py (-7940754211/10000000000) (-49603019/62500000) pt184.1 hd12.1 (by norm_num)) (imul_px (-199357217/10000000000) (199357217/10000000000) pt184.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1453619023/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (253545573/400000000) := sin_encl2 _ (637/256) (iadd (1453619023/2500000000) (253545573/400000000) (imul_nn (37968269/62500000) (6078192377/10000000000) pt184.2 hd12.1 (by norm_num)) (imul_nx (-65111737/2500000000) (65111737/2500000000) pt184.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2035027857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-7737125823/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1453619023/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (253545573/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2260360533/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-129164861/625000000) := imul_px (-2260360533/10000000000) (-129164861/625000000) hp12 hc12 (by norm_num)
  have hi12 : (1553085243/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (70404983/400000000) := imul_nn (1553085243/10000000000) (70404983/400000000) hp12 hs12 (by norm_num)
  have hS12 : (71813821/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2448511201/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4994976783/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (432134913/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp189 rp190 h1 h2
  have hx13r : (17900781565717520421/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (717416335282241671/20480000000000000) := imul_nn (17900781565717520421/512000000000000000) (717416335282241671/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1859405/524288) (1895091/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (7333/2048) (17843/524288) (by norm_num) hx13
  have hc13r : (-71847861/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1112749727/1250000000) := cos_encl2 _ (7333/2048) (isub (-71847861/78125000) (-1112749727/1250000000) (imul_py (-452594153/500000000) (-2261660241/2500000000) pt185.1 hd13.1 (by norm_num)) (imul_nx (-36160787/2500000000) (36160787/2500000000) pt185.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2279084271/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3939584989/10000000000) := sin_encl2 _ (7333/2048) (iadd (-2279084271/5000000000) (-3939584989/10000000000) (imul_py (-212505371/500000000) (-4247646111/10000000000) pt185.2 hd13.1 (by norm_num)) (imul_nx (-154030561/5000000000) (154030561/5000000000) pt185.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-71847861/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1112749727/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2279084271/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3939584989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-490091301/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2278792959/10000000000) := imul_px (-490091301/2000000000) (-2278792959/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1214544873/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1008481323/10000000000) := imul_px (-1214544873/10000000000) (-1008481323/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-346463659/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (84859121/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (378043191/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1181135457/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-41103637/5000000000) (33563667/400000000) hM hS13 (by norm_num)
  have e2 := imul_nn (51530535741/10000000000) (80655172687/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-6371186913/2000000000) (-29624308467/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (9796196951/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (10373991179/2000000000) := iadd (9796196951/5000000000) (10373991179/2000000000) (iadd (51448328467/10000000000) (40747132181/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11829331717/5000000000) (2317880483/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-572112487/2000000000) (-1772077457/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-15789083349/10000000000) (-13110257199/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-4388164389/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (20967526267/10000000000) := isub (-4388164389/5000000000) (20967526267/10000000000) (isub (-21886585977/10000000000) (2589221459/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1068184199/10000000000) (118693987/1000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-16587314501/10000000000) (-1718308387/1250000000) hT hi13 (by norm_num)
  have hY := iadd (-7759565151/5000000000) (-6279763613/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-33466439671/10000000000) (-485342287/156250000) hT hr13 (by norm_num)
  have v2 := imul_nx (23636281/500000000) (588295173/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-8513683711/2500000000) (-7883657997/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1867771615983/10000000000) (-1860420265197/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2129821777/5000000000) (4267883301/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (423951260111/10000000000) (14302790957/312500000) hw hr13 (by norm_num)
  have g2 := imul_px (-1036707157/10000000000) (-53697137/1250000000) hwi hi13 (by norm_num)
  have hZ := iadd (211457276477/5000000000) (57157466691/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3268207/15625000) (-970684573/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (93809954519/5000000000) (226849244013/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-228940896493/10000000000) (-188590593611/10000000000) g3 g4 (by norm_num)
  have hPR2 : (28583148239/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (1955021037/312500000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2761708683/5000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (9196494907/2500000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (28583148239/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2761708683/5000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (33/64) (17/32) (13985/1024) (2235183/8388608) (28583148239/10000000000) (2761708683/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

end RB2_H_c12
end EM

#print axioms EM.RB2_H_c12.tile0
#print axioms EM.RB2_H_c12.tile1
#print axioms EM.RB2_H_c12.tile2
#print axioms EM.RB2_H_c12.tile3
#print axioms EM.RB2_H_c12.tile4
#print axioms EM.RB2_H_c12.tile5
#print axioms EM.RB2_H_c12.tile6
#print axioms EM.RB2_H_c12.tile7
#print axioms EM.RB2_H_c12.tile8
#print axioms EM.RB2_H_c12.tile9
