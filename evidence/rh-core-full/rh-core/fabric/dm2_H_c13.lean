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
namespace RB2_H_c13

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

theorem pt0 : ((-2496776143/2500000000) ≤ Real.cos (3269/1024) ∧ Real.cos (3269/1024) ≤ (-9987104571/10000000000)) ∧ ((-507683251/10000000000) ≤ Real.sin (3269/1024) ∧ Real.sin (3269/1024) ≤ (-2030733/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-771599673/1000000000) ≤ Real.cos (2511/1024) ∧ Real.cos (2511/1024) ≤ (-7715996729/10000000000)) ∧ ((3180542189/5000000000) ≤ Real.sin (2511/1024) ∧ Real.sin (2511/1024) ≤ (6361084379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((994846961/1000000000) ≤ Real.cos (13/128) ∧ Real.cos (13/128) ≤ (9948469611/10000000000)) ∧ ((1013879881/10000000000) ≤ Real.sin (13/128) ∧ Real.sin (13/128) ≤ (506939941/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2499855519/2500000000) ≤ Real.cos (807/256) ∧ Real.cos (807/256) ≤ (-399976883/400000000)) ∧ ((-107508893/10000000000) ≤ Real.sin (807/256) ∧ Real.sin (807/256) ≤ (-26877223/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((401449411/500000000) ≤ Real.cos (1445/256) ∧ Real.cos (1445/256) ≤ (8028988221/10000000000)) ∧ ((-2980576629/5000000000) ≤ Real.sin (1445/256) ∧ Real.sin (1445/256) ≤ (-5961153257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((509346549/5000000000) ≤ Real.cos (47/32) ∧ Real.cos (47/32) ≤ (1018693099/10000000000)) ∧ ((9947977903/10000000000) ≤ Real.sin (47/32) ∧ Real.sin (47/32) ≤ (621748619/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9884167649/10000000000) ≤ Real.cos (3373/1024) ∧ Real.cos (3373/1024) ≤ (-308880239/312500000)) ∧ ((-1517639579/10000000000) ≤ Real.sin (3373/1024) ∧ Real.sin (3373/1024) ≤ (-758819789/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1907321107/10000000000) ≤ Real.cos (2511/512) ∧ Real.cos (2511/512) ≤ (476830277/2500000000)) ∧ ((-2454105313/2500000000) ≤ Real.sin (2511/512) ∧ Real.sin (2511/512) ≤ (-9816421251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 33 64 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 32 64 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4990540151/5000000000) ≤ Real.cos (63/1024) ∧ Real.cos (63/1024) ≤ (9981080303/10000000000)) ∧ ((153711581/2500000000) ≤ Real.sin (63/1024) ∧ Real.sin (63/1024) ≤ (24593853/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 33 64 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 32 64 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((2050732177/10000000000) ≤ Real.cos (1397/1024) ∧ Real.cos (1397/1024) ≤ (1025366089/5000000000)) ∧ ((9787466349/10000000000) ≤ Real.sin (1397/1024) ∧ Real.sin (1397/1024) ≤ (195749327/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 33 64 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 32 64 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4160586723/5000000000) ≤ Real.cos (2615/1024) ∧ Real.cos (2615/1024) ≤ (-1664234689/2000000000)) ∧ ((5545996077/10000000000) ≤ Real.sin (2615/1024) ∧ Real.sin (2615/1024) ≤ (2772998039/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 33 64 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 32 64 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-8745173531/10000000000) ≤ Real.cos (7471/2048) ∧ Real.cos (7471/2048) ≤ (-874517353/1000000000)) ∧ ((-242497113/500000000) ≤ Real.sin (7471/2048) ∧ Real.sin (7471/2048) ≤ (-4849942259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 33 64 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 32 64 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-128084319/2500000000) ≤ Real.cos (4773/1024) ∧ Real.cos (4773/1024) ≤ (-20493491/400000000)) ∧ ((-4993433451/5000000000) ≤ Real.sin (4773/1024) ∧ Real.sin (4773/1024) ≤ (-9986866901/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 33 64 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 32 64 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2489879/3200000) ≤ Real.cos (11477/2048) ∧ Real.cos (11477/2048) ≤ (1945217969/2500000000)) ∧ ((-1570390733/2500000000) ≤ Real.sin (11477/2048) ∧ Real.sin (11477/2048) ≤ (-6281562931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 33 64 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 32 64 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((9794409517/10000000000) ≤ Real.cos (13/64) ∧ Real.cos (13/64) ≤ (4897204759/5000000000)) ∧ ((1008655319/5000000000) ≤ Real.sin (13/64) ∧ Real.sin (13/64) ≤ (2017310639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 33 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 32 64 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 34 64 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 33 64 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 34 64 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 33 64 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 34 64 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 33 64 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 34 64 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 33 64 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((-4997323129/5000000000) ≤ Real.cos (6501/2048) ∧ Real.cos (6501/2048) ≤ (-9994646257/10000000000)) ∧ ((-327179127/10000000000) ≤ Real.sin (6501/2048) ∧ Real.sin (6501/2048) ≤ (-163589563/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-1505913303/2000000000) ≤ Real.cos (4963/2048) ∧ Real.cos (4963/2048) ≤ (-3764783257/5000000000)) ∧ ((3290350593/5000000000) ≤ Real.sin (4963/2048) ∧ Real.sin (4963/2048) ≤ (6580701187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((4989460239/5000000000) ≤ Real.cos (133/2048) ∧ Real.cos (133/2048) ≤ (9978920479/10000000000)) ∧ ((648957687/10000000000) ≤ Real.sin (133/2048) ∧ Real.sin (133/2048) ≤ (81119711/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-9994966657/10000000000) ≤ Real.cos (6369/2048) ∧ Real.cos (6369/2048) ≤ (-78085677/78125000)) ∧ ((158620243/5000000000) ≤ Real.sin (6369/2048) ∧ Real.sin (6369/2048) ≤ (317240487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((3868875019/5000000000) ≤ Real.cos (11463/2048) ∧ Real.cos (11463/2048) ≤ (7737750039/10000000000)) ∧ ((-6334605303/10000000000) ≤ Real.sin (11463/2048) ∧ Real.sin (11463/2048) ≤ (-3167302651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((763579647/5000000000) ≤ Real.cos (2903/2048) ∧ Real.cos (2903/2048) ≤ (305431859/2000000000)) ∧ ((4941350637/5000000000) ≤ Real.sin (2903/2048) ∧ Real.sin (2903/2048) ≤ (395308051/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-4976172741/5000000000) ≤ Real.cos (3317/1024) ∧ Real.cos (3317/1024) ≤ (-9952345481/10000000000)) ∧ ((-975099701/10000000000) ≤ Real.sin (3317/1024) ∧ Real.sin (3317/1024) ≤ (-9750997/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((1334035369/10000000000) ≤ Real.cos (9925/2048) ∧ Real.cos (9925/2048) ≤ (133403537/1000000000)) ∧ ((-396424721/400000000) ≤ Real.sin (9925/2048) ∧ Real.sin (9925/2048) ≤ (-1238827253/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 35 64 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 34 64 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((9999998719/10000000000) ≤ Real.cos (12869/2048) ∧ Real.cos (12869/2048) ≤ (7812499/7812500)) ∧ ((506099/1000000000) ≤ Real.sin (12869/2048) ∧ Real.sin (12869/2048) ≤ (5060991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 35 64 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 34 64 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((2662753461/10000000000) ≤ Real.cos (2665/2048) ∧ Real.cos (2665/2048) ≤ (1331376731/5000000000)) ∧ ((9638970069/10000000000) ≤ Real.sin (2665/2048) ∧ Real.sin (2665/2048) ≤ (963897007/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 35 64 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 34 64 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((-7940754211/10000000000) ≤ Real.cos (637/256) ∧ Real.cos (637/256) ≤ (-794075421/1000000000)) ∧ ((759774047/1250000000) ≤ Real.sin (637/256) ∧ Real.sin (637/256) ≤ (6078192377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 35 64 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 34 64 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((-452594153/500000000) ≤ Real.cos (7333/2048) ∧ Real.cos (7333/2048) ≤ (-9051883059/10000000000)) ∧ ((-212505371/500000000) ≤ Real.sin (7333/2048) ∧ Real.sin (7333/2048) ≤ (-4250107419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 35 64 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 34 64 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 36 64 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 35 64 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 36 64 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 35 64 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 35 64 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 34 64 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 36 64 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 35 64 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-4999962027/5000000000) ≤ Real.cos (3213/1024) ∧ Real.cos (3213/1024) ≤ (-9999924053/10000000000)) ∧ ((304479/78125000) ≤ Real.sin (3213/1024) ∧ Real.sin (3213/1024) ≤ (38973313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((-356734983/500000000) ≤ Real.cos (1211/512) ∧ Real.cos (1211/512) ≤ (-7134699659/10000000000)) ∧ ((7006858123/10000000000) ≤ Real.sin (1211/512) ∧ Real.sin (1211/512) ≤ (1751714531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((1249962027/1250000000) ≤ Real.cos (3213/512) ∧ Real.cos (3213/512) ≤ (9999696217/10000000000)) ∧ ((-77946033/10000000000) ≤ Real.sin (3213/512) ∧ Real.sin (3213/512) ≤ (-4871627/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt142 : ((-9931994079/10000000000) ≤ Real.cos (6195/2048) ∧ Real.cos (6195/2048) ≤ (-4965997039/5000000000)) ∧ ((582128343/5000000000) ≤ Real.sin (6195/2048) ∧ Real.sin (6195/2048) ≤ (1164256687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp143 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt145 : ((7107337427/10000000000) ≤ Real.cos (5635/1024) ∧ Real.cos (5635/1024) ≤ (1776834357/2500000000)) ∧ ((-3517305599/5000000000) ≤ Real.sin (5635/1024) ∧ Real.sin (5635/1024) ≤ (-7034611197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt148 : ((506145183/2000000000) ≤ Real.cos (2693/2048) ∧ Real.cos (2693/2048) ≤ (632681479/2500000000)) ∧ ((9674472923/10000000000) ≤ Real.sin (2693/2048) ∧ Real.sin (2693/2048) ≤ (2418618231/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((-9999256039/10000000000) ≤ Real.cos (6409/2048) ∧ Real.cos (6409/2048) ≤ (-4999628019/5000000000)) ∧ ((60989099/5000000000) ≤ Real.sin (6409/2048) ∧ Real.sin (6409/2048) ≤ (121978199/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt154 : ((90393923/5000000000) ≤ Real.cos (1211/256) ∧ Real.cos (1211/256) ≤ (180787847/10000000000)) ∧ ((-1999673131/2000000000) ≤ Real.sin (1211/256) ∧ Real.sin (1211/256) ≤ (-4999182827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp155 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt157 : ((4963690577/5000000000) ≤ Real.cos (12621/2048) ∧ Real.cos (12621/2048) ≤ (1985476231/2000000000)) ∧ ((-300739029/2500000000) ≤ Real.sin (12621/2048) ∧ Real.sin (12621/2048) ≤ (-240591223/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp158 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt160 : ((3857232791/10000000000) ≤ Real.cos (1203/1024) ∧ Real.cos (1203/1024) ≤ (482154099/1250000000)) ∧ ((2306536299/2500000000) ≤ Real.sin (1203/1024) ∧ Real.sin (1203/1024) ≤ (9226145197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp161 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 19 32 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 18 32 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt163 : ((-1999799241/2000000000) ≤ Real.cos (6463/2048) ∧ Real.cos (6463/2048) ≤ (-2499749051/2500000000)) ∧ ((-141685911/10000000000) ≤ Real.sin (6463/2048) ∧ Real.sin (6463/2048) ≤ (-14168591/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((-1466713801/2000000000) ≤ Real.cos (4903/2048) ∧ Real.cos (4903/2048) ≤ (-1833392251/2500000000)) ∧ ((6798438471/10000000000) ≤ Real.sin (4903/2048) ∧ Real.sin (4903/2048) ≤ (849804809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((9995990067/10000000000) ≤ Real.cos (29/1024) ∧ Real.cos (29/1024) ≤ (2498997517/2500000000)) ∧ ((283165269/10000000000) ≤ Real.sin (29/1024) ∧ Real.sin (29/1024) ≤ (28316527/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-2493119283/2500000000) ≤ Real.cos (3141/1024) ∧ Real.cos (3141/1024) ≤ (-9972477131/10000000000)) ∧ ((741417463/10000000000) ≤ Real.sin (3141/1024) ∧ Real.sin (3141/1024) ≤ (92677183/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((3714578579/5000000000) ≤ Real.cos (5683/1024) ∧ Real.cos (5683/1024) ≤ (7429157159/10000000000)) ∧ ((-1673462427/2500000000) ≤ Real.sin (5683/1024) ∧ Real.sin (5683/1024) ≤ (-6693849707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((507903033/2500000000) ≤ Real.cos (1399/1024) ∧ Real.cos (1399/1024) ≤ (2031612133/10000000000)) ∧ ((4895726507/5000000000) ≤ Real.sin (1399/1024) ∧ Real.sin (1399/1024) ≤ (1958290603/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((-4995383013/5000000000) ≤ Real.cos (3261/1024) ∧ Real.cos (3261/1024) ≤ (-399630641/400000000)) ∧ ((-429644297/10000000000) ≤ Real.sin (3261/1024) ∧ Real.sin (3261/1024) ≤ (-53705537/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((95139451/1250000000) ≤ Real.cos (9807/2048) ∧ Real.cos (9807/2048) ≤ (761115609/10000000000)) ∧ ((-4985496541/5000000000) ≤ Real.sin (9807/2048) ∧ Real.sin (9807/2048) ≤ (-9970993081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((499099047/500000000) ≤ Real.cos (12745/2048) ∧ Real.cos (12745/2048) ≤ (9981980941/10000000000)) ∧ ((-60004709/1000000000) ≤ Real.sin (12745/2048) ∧ Real.sin (12745/2048) ≤ (-600047089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((653765733/2000000000) ≤ Real.cos (2535/2048) ∧ Real.cos (2535/2048) ≤ (1634414333/5000000000)) ∧ ((945064861/1000000000) ≤ Real.sin (2535/2048) ∧ Real.sin (2535/2048) ≤ (9450648611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((-1505270477/2000000000) ≤ Real.cos (2481/1024) ∧ Real.cos (2481/1024) ≤ (-14699907/19531250)) ∧ ((6584376947/10000000000) ≤ Real.sin (2481/1024) ∧ Real.sin (2481/1024) ≤ (1646094237/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 19 32 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 18 32 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((-1863856081/2000000000) ≤ Real.cos (3597/1024) ∧ Real.cos (3597/1024) ≤ (-2329820101/2500000000)) ∧ ((-362643251/1000000000) ≤ Real.sin (3597/1024) ∧ Real.sin (3597/1024) ≤ (-3626432509/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 19 32 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 18 32 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 20 32 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 19 32 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (13985/1024) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13985/1024) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (969366332011781079/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (969366332011781079/102400000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (417229/131072) (419635/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3269/1024) (1203/131072) (by norm_num) hx2
  have hc2r : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9982024321/10000000000) := cos_encl2 _ (3269/1024) (isub (-9991764171/10000000000) (-9982024321/10000000000) (imul_py (-2496776143/2500000000) (-124833549/125000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4659599/10000000000) (4659599/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207999303/5000000000) := sin_encl2 _ (3269/1024) (iadd (-599346511/10000000000) (-207999303/5000000000) (imul_py (-507683251/10000000000) (-253830933/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-4583163/500000000) (4583163/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9982024321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-207999303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1766311467/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1745580831/2500000000) := imul_px (-1766311467/2500000000) (-1745580831/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-423802083/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-58197349/2000000000) := imul_px (-423802083/10000000000) (-58197349/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (733688533/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (754419169/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-423802083/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-58197349/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1536409285701048433/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (1536409285701048433/102400000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1278017/524288) (1293247/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2511/1024) (7615/524288) (by norm_num) hx3
  have hc3r : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-762279153/1000000000) := cos_encl2 _ (2511/1024) (isub (-1561677609/2000000000) (-762279153/1000000000) (imul_py (-771599673/1000000000) (-1543036569/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-18478263/2000000000) (18478263/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (809144383/1250000000) := sin_encl2 _ (2511/1024) (iadd (3124171363/5000000000) (809144383/1250000000) (imul_nn (6360413411/10000000000) (6361084379/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-22414137/2000000000) (22414137/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-762279153/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (809144383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-35220127/78125000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4326117261/10000000000) := imul_px (-35220127/78125000) (-4326117261/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (886521139/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (373727891/1000000000) := imul_nn (886521139/2500000000) (373727891/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-393355531/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-261688117/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3122282473/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (689258433/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1938732664024862763/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (1938732664024862763/102400000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (87229/1048576) (125763/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (13/128) (19267/1048576) (by norm_num) hx4
  have hc4r : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (996709909/1000000000) := cos_encl2 _ (13/128) (isub (9928160729/10000000000) (996709909/1000000000) (imul_nn (155418597/156250000) (9948469611/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18629479/10000000000) (18629479/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196677471/10000000000) := sin_encl2 _ (13/128) (iadd (415455569/5000000000) (1196677471/10000000000) (imul_nn (1013708727/10000000000) (506939941/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-182797589/10000000000) (182797589/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (996709909/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1196677471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4857708921/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2491775367/5000000000) := imul_nn (4857708921/10000000000) (2491775367/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (101638273/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (598338879/10000000000) := imul_nn (101638273/2500000000) (598338879/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3284286797/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3675110149/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (705767113/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1011157761/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (4501597841075568099/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (4501597841075568099/204800000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1641493/524288) (1663979/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (807/256) (11243/524288) (by norm_num) hx5
  have hc5r : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994817457/10000000000) := cos_encl2 _ (807/256) (isub (-2500431883/2500000000) (-9994817457/10000000000) (imul_py (-2499855519/2500000000) (-9997122913/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-144091/625000000) (144091/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53473321/5000000000) := sin_encl2 _ (807/256) (iadd (-321939707/10000000000) (53473321/5000000000) (imul_py (-107508893/10000000000) (-26871043/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107215407/5000000000) (107215407/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9994817457/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (53473321/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2236455133/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-174352553/400000000) := imul_px (-2236455133/5000000000) (-174352553/400000000) hp5 hc5 (by norm_num)
  have hi5 : (-14397587/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (47828011/10000000000) := imul_px (-14397587/1000000000) (47828011/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1188623469/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-170925919/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (676971939/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (818491811/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (5011551235428257437/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (5011551235428257437/204800000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2946973/524288) (2971747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1445/256) (12387/524288) (by norm_num) hx6
  have hc6r : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8169828381/10000000000) := cos_encl2 _ (1445/256) (isub (1577181431/2000000000) (8169828381/10000000000) (imul_nn (1605349463/2000000000) (8028988221/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-880251/62500000) (880251/62500000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5769793983/10000000000) := sin_encl2 _ (1445/256) (iadd (-1537712191/2500000000) (-5769793983/10000000000) (imul_py (-2980576629/5000000000) (-5959489489/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-94847753/5000000000) (94847753/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8169828381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5769793983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3130525703/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1667659783/5000000000) := imul_nn (3130525703/10000000000) (1667659783/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1255537159/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-572619231/2500000000) := imul_px (-1255537159/5000000000) (-572619231/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (970951117/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (265161589/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (873785377/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1801982131/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (5442710686905098063/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (5442710686905098063/204800000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (756543/524288) (783553/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (47/32) (13505/524288) (by norm_num) hx7
  have hc7r : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1274940509/10000000000) := cos_encl2 _ (47/32) (isub (76210773/1000000000) (1274940509/10000000000) (imul_nn (50917757/500000000) (1018693099/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-25624741/1000000000) (25624741/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9974218159/10000000000) := sin_encl2 _ (47/32) (iadd (4959218671/5000000000) (9974218159/10000000000) (imul_nn (9944677597/10000000000) (621748619/625000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-5248051/2000000000) (5248051/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1274940509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9974218159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (69855811/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (602353/12500000) := imul_nn (69855811/2500000000) (602353/12500000) hp7 hc7 (by norm_num)
  have hi7 : (3636548793/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (753980307/2000000000) := imul_nn (3636548793/10000000000) (753980307/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1110662739/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (313349829/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (451033417/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2785941833/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (5816197992075886097/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (5816197992075886097/204800000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3425061/1048576) (3482843/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3373/1024) (28891/1048576) (by norm_num) hx8
  have hc8r : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7686407/7812500) := cos_encl2 _ (3373/1024) (isub (-9925982573/10000000000) (-7686407/7812500) (imul_py (-9884167649/10000000000) (-2470103971/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-10453731/2500000000) (10453731/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-622364479/5000000000) := sin_encl2 _ (3373/1024) (iadd (-1789974143/10000000000) (-622364479/5000000000) (imul_py (-1517639579/10000000000) (-758531761/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-68083641/2500000000) (68083641/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7686407/7812500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-622364479/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3509366213/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1683632883/5000000000) := imul_px (-3509366213/10000000000) (-1683632883/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-158212921/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-213004533/5000000000) := imul_px (-158212921/2500000000) (-213004533/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-257608147/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-58441869/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1938741243/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (25729373/50000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1536409285701697337/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (1536409285701697337/51200000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5112069/1048576) (5172987/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2511/512) (30459/1048576) (by norm_num) hx9
  have hc9r : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2192468179/10000000000) := cos_encl2 _ (2511/512) (isub (202671169/1250000000) (2192468179/10000000000) (imul_nn (1906516423/10000000000) (476830277/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-285147071/10000000000) (285147071/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-487843799/500000000) := sin_encl2 _ (2511/512) (iadd (-9871825051/10000000000) (-487843799/500000000) (imul_py (-2454105313/2500000000) (-9812279779/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-55403799/10000000000) (55403799/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2192468179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-487843799/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (32638523/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (29232923/400000000) := imul_nn (32638523/625000000) (29232923/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-2570789/7812500) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-785632271/2500000000) := imul_px (-2570789/7812500) (-785632271/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-765824367/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (497055599/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (293436283/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (500836379/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (644033050510172867/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4032977790380633907/128000000000000000) := imul_nn (644033050510172867/20480000000000000) (4032977790380633907/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (32501/1048576) (96523/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (63/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999925187/5000000000) := cos_encl2 _ (63/1024) (isub (311176851/312500000) (4999925187/5000000000) (imul_nn (9976429303/10000000000) (9981080303/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-18770071/10000000000) (18770071/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (919549429/10000000000) := sin_encl2 _ (63/1024) (iadd (38732089/1250000000) (919549429/10000000000) (imul_nn (76819977/1250000000) (24593853/400000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2380493/78125000) (2380493/78125000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4999925187/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (919549429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (3037610217/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1581115907/5000000000) := imul_nn (3037610217/10000000000) (1581115907/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (94522607/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (290787197/10000000000) := imul_nn (94522607/10000000000) (290787197/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (45435717/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3659287413/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (681395173/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2294132713/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (3353456539007211449/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8399827140615818289/256000000000000000) := imul_nn (3353456539007211449/102400000000000000) (8399827140615818289/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1397343/1048576) (1463713/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1397/1024) (33185/1048576) (by norm_num) hx11
  have hc11r : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2360482803/10000000000) := cos_encl2 _ (1397/1024) (isub (173995457/1000000000) (2360482803/10000000000) (imul_nn (409941039/2000000000) (1025366089/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-495601/16000000) (495601/16000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852367271/10000000000) := sin_encl2 _ (1397/1024) (iadd (9717663983/10000000000) (9852367271/10000000000) (imul_nn (1222820613/1250000000) (195749327/200000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-64900921/10000000000) (64900921/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2360482803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9852367271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (252661807/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (88964079/1250000000) := imul_nn (252661807/5000000000) (88964079/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2822237527/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (594120341/2000000000) := imul_nn (2822237527/10000000000) (594120341/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (347138683/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (874200009/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35036327/100000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2632367209/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (6950283899454415211/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8704627994210492179/256000000000000000) := imul_nn (6950283899454415211/204800000000000000) (8704627994210492179/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2643343/1048576) (2712177/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2615/1024) (34417/1048576) (by norm_num) hx12
  have hc12r : (-8503207507/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1626931417/2000000000) := cos_encl2 _ (2615/1024) (isub (-8503207507/10000000000) (-1626931417/2000000000) (imul_py (-4160586723/5000000000) (-4158345573/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-182034061/10000000000) (182034061/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5269886037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5819118701/10000000000) := sin_encl2 _ (2615/1024) (iadd (5269886037/10000000000) (5819118701/10000000000) (imul_nn (277150433/500000000) (2772998039/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-273122623/10000000000) (273122623/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8503207507/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1626931417/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5269886037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5819118701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2454666049/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-141177721/625000000) := imul_px (-2454666049/10000000000) (-141177721/625000000) hp12 hc12 (by norm_num)
  have hi12 : (1463349701/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (335967177/2000000000) := imul_nn (1463349701/10000000000) (335967177/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (64488683/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2112156509/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4966982401/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6944570303/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (7174163352817295403/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (898501759919089229/25600000000000000) := imul_nn (7174163352817295403/204800000000000000) (898501759919089229/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3789651/1048576) (3860653/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7471/2048) (35501/1048576) (by norm_num) hx13
  have hc13r : (-8909375077/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8575959883/10000000000) := cos_encl2 _ (7471/2048) (isub (-8909375077/10000000000) (-8575959883/10000000000) (imul_py (-8745173531/10000000000) (-8740161429/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-82100773/5000000000) (82100773/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-5146022283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22755413/50000000) := sin_encl2 _ (7471/2048) (iadd (-5146022283/10000000000) (-22755413/50000000) (imul_py (-242497113/500000000) (-4847162623/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-296080023/10000000000) (296080023/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8909375077/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8575959883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-5146022283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-22755413/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1235508689/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-228510121/1000000000) := imul_px (-1235508689/5000000000) (-228510121/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1427250551/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-606327717/5000000000) := imul_px (-1427250551/10000000000) (-606327717/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2148573963/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-172944701/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (70794637/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (5731914869/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (92268041886640663/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1155577228205672557/32000000000000000) := imul_nn (92268041886640663/2560000000000000) (1155577228205672557/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4850999/1048576) (4924105/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (4773/1024) (36553/1048576) (by norm_num) hx14
  have hc14r : (-430238017/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163887221/10000000000) := cos_encl2 _ (4773/1024) (isub (-430238017/5000000000) (-163887221/10000000000) (imul_py (-128084319/2500000000) (-512025979/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-174069379/5000000000) (174069379/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2501181701/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9962939/10000000) := sin_encl2 _ (4773/1024) (iadd (-2501181701/2500000000) (-9962939/10000000) (imul_py (-4993433451/5000000000) (-4990399451/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-8929951/5000000000) (8929951/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-430238017/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-163887221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2501181701/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962939/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-114986009/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-525391/125000000) := imul_px (-114986009/5000000000) (-525391/125000000) hp14 hc14 (by norm_num)
  have hi14 : (-83558661/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-638785441/2500000000) := imul_px (-83558661/312500000) (-638785441/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-2378545981/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-214975981/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (432927349/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (635354621/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (7574416412480254987/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37055858806500677/1000000000000000) := imul_nn (7574416412480254987/204800000000000000) (37055858806500677/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (5838543/1048576) (5913905/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (11477/2048) (37681/1048576) (by norm_num) hx15
  have hc15r : (7550117459/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1601320473/2000000000) := cos_encl2 _ (11477/2048) (isub (7550117459/10000000000) (1601320473/2000000000) (imul_nn (1943961987/2500000000) (1945217969/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-225730489/10000000000) (225730489/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6561171691/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2998949157/5000000000) := sin_encl2 _ (11477/2048) (iadd (-6561171691/10000000000) (-2998949157/5000000000) (imul_py (-1570390733/2500000000) (-6277507073/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-279608759/10000000000) (279608759/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (7550117459/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1601320473/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6561171691/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2998949157/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1868664889/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1033648507/5000000000) := imul_nn (1868664889/10000000000) (1033648507/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1694088207/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1484488427/10000000000) := imul_px (-1694088207/10000000000) (-1484488427/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-127470273/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1852321033/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-828233509/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (846142339/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (3877465328051020537/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2428094573502272007/64000000000000000) := imul_nn (3877465328051020537/102400000000000000) (2428094573502272007/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (87229/524288) (125763/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (13/64) (19267/524288) (by norm_num) hx16
  have hc16r : (9713662017/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9868543437/10000000000) := cos_encl2 _ (13/64) (isub (9713662017/10000000000) (9868543437/10000000000) (imul_nn (305868623/312500000) (4897204759/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-74133919/10000000000) (74133919/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (414003707/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2377244279/10000000000) := sin_encl2 _ (13/64) (iadd (414003707/2500000000) (2377244279/10000000000) (imul_nn (503987117/2500000000) (2017310639/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-8998341/250000000) (8998341/250000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (9713662017/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (9868543437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (414003707/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2377244279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2325457339/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (616784259/2500000000) := imul_nn (2325457339/10000000000) (616784259/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (396451083/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (297155677/5000000000) := imul_nn (396451083/10000000000) (297155677/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1815576247/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4319458069/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-215891213/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (35728063/156250000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-431945807/2000000000) (-27481867/312500000) hM hS16 (by norm_num)
  have e2 := imul_px (-2954167653/5000000000) (31288851173/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (2325457339/625000000) (616784259/156250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (29139253083/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (13976724801/2000000000) := iadd (29139253083/10000000000) (13976724801/2000000000) (iadd (-8068064341/10000000000) (30409431429/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12397868073/5000000000) (59105709437/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (-35728063/312500000) (215891213/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (396451083/625000000) (297155677/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (15070863269/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (431246321/80000000) := isub (15070863269/10000000000) (431246321/80000000) (isub (24579844933/10000000000) (60249007453/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-616784259/5000000000) (-563196699/5000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (5414422261/10000000000) (813231513/1000000000) hT hi16 (by norm_num)
  have hY := iadd (4180853743/10000000000) (1751480433/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1587964887/500000000) (33759300927/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-297155677/10000000000) (-192030993/10000000000) hM hi16 (by norm_num)
  have hYI := isub (31951328733/10000000000) (8514114151/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1874985504151/10000000000) (-933810124397/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4276123047/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-231292308963/5000000000) (-217153560701/5000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (0) (3970857/156250000) hwi hi16 (by norm_num)
  have hZ := iadd (-231292308963/5000000000) (-217026493277/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (527489077/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-111432517371/10000000000) (-37021003513/5000000000) hw hi16 (by norm_num)
  have hZI := isub (37021003513/5000000000) (4499499821/400000000) g3 g4 (by norm_num)
  have hPR2 : (23226997331/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (4095781531/625000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-78586479/500000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (9628999533/2500000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23226997331/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 16 σ t (1/2) (33/64) (3503/256) (2097153/8388608) (23226997331/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (13985/1024) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13985/1024) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2r : (969366332011781079/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (969366332011781079/102400000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (417229/131072) (419635/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3269/1024) (1203/131072) (by norm_num) hx2
  have hc2r : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9982024321/10000000000) := cos_encl2 _ (3269/1024) (isub (-9991764171/10000000000) (-9982024321/10000000000) (imul_py (-2496776143/2500000000) (-124833549/125000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4659599/10000000000) (4659599/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207999303/5000000000) := sin_encl2 _ (3269/1024) (iadd (-599346511/10000000000) (-207999303/5000000000) (imul_py (-507683251/10000000000) (-253830933/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-4583163/500000000) (4583163/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9982024321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-207999303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1747284807/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3453554779/5000000000) := imul_px (-1747284807/2500000000) (-3453554779/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-209618449/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-71963057/2500000000) := imul_px (-209618449/5000000000) (-71963057/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (752715193/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1546445221/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-209618449/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-71963057/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3r : (1536409285701048433/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (1536409285701048433/102400000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1278017/524288) (1293247/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2511/1024) (7615/524288) (by norm_num) hx3
  have hc3r : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-762279153/1000000000) := cos_encl2 _ (2511/1024) (isub (-1561677609/2000000000) (-762279153/1000000000) (imul_py (-771599673/1000000000) (-1543036569/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-18478263/2000000000) (18478263/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (809144383/1250000000) := sin_encl2 _ (2511/1024) (iadd (3124171363/5000000000) (809144383/1250000000) (imul_nn (6360413411/10000000000) (6361084379/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-22414137/2000000000) (22414137/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-762279153/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (809144383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4431450069/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-850497937/2000000000) := imul_px (-4431450069/10000000000) (-850497937/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (3485732607/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3673672887/10000000000) := imul_nn (3485732607/10000000000) (3673672887/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1420589297/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1159599243/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3066495709/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3385820659/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (1938732664024862763/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (1938732664024862763/102400000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (87229/1048576) (125763/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (13/128) (19267/1048576) (by norm_num) hx4
  have hc4r : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (996709909/1000000000) := cos_encl2 _ (13/128) (isub (9928160729/10000000000) (996709909/1000000000) (imul_nn (155418597/156250000) (9948469611/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18629479/10000000000) (18629479/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196677471/10000000000) := sin_encl2 _ (13/128) (iadd (415455569/5000000000) (1196677471/10000000000) (imul_nn (1013708727/10000000000) (506939941/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-182797589/10000000000) (182797589/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (996709909/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1196677471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2376809069/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4876763883/10000000000) := imul_nn (2376809069/5000000000) (4876763883/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (397841489/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (292758877/5000000000) := imul_nn (397841489/10000000000) (292758877/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3333028841/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (23232279/62500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1732168599/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3971338413/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5r : (4501597841075568099/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (4501597841075568099/204800000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1641493/524288) (1663979/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (807/256) (11243/524288) (by norm_num) hx5
  have hc5r : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994817457/10000000000) := cos_encl2 _ (807/256) (isub (-2500431883/2500000000) (-9994817457/10000000000) (imul_py (-2499855519/2500000000) (-9997122913/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-144091/625000000) (144091/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53473321/5000000000) := sin_encl2 _ (807/256) (iadd (-321939707/10000000000) (53473321/5000000000) (imul_py (-107508893/10000000000) (-26871043/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107215407/5000000000) (107215407/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9994817457/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (53473321/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2180915171/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2125283561/5000000000) := imul_px (-2180915171/5000000000) (-2125283561/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-548439/39062500) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (23320127/5000000000) := imul_px (-548439/39062500) (23320127/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1028801501/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-266701241/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1661968407/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4017978667/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp53 rp54 h1 h2
  have hx6r : (5011551235428257437/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (5011551235428257437/204800000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2946973/524288) (2971747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1445/256) (12387/524288) (by norm_num) hx6
  have hc6r : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8169828381/10000000000) := cos_encl2 _ (1445/256) (isub (1577181431/2000000000) (8169828381/10000000000) (imul_nn (1605349463/2000000000) (8028988221/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-880251/62500000) (880251/62500000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5769793983/10000000000) := sin_encl2 _ (1445/256) (iadd (-1537712191/2500000000) (-5769793983/10000000000) (imul_py (-2980576629/5000000000) (-5959489489/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-94847753/5000000000) (94847753/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8169828381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5769793983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (121763927/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (648647681/2000000000) := imul_nn (121763927/400000000) (648647681/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-488349767/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-139202591/625000000) := imul_px (-488349767/2000000000) (-139202591/625000000) hp6 hs6 (by norm_num)
  have hS6 : (1007648337/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2709835923/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (882187979/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1790737211/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (5442710686905098063/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (5442710686905098063/204800000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (756543/524288) (783553/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (47/32) (13505/524288) (by norm_num) hx7
  have hc7r : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1274940509/10000000000) := cos_encl2 _ (47/32) (isub (76210773/1000000000) (1274940509/10000000000) (imul_nn (50917757/500000000) (1018693099/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-25624741/1000000000) (25624741/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9974218159/10000000000) := sin_encl2 _ (47/32) (iadd (4959218671/5000000000) (9974218159/10000000000) (imul_nn (9944677597/10000000000) (621748619/625000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-5248051/2000000000) (5248051/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1274940509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9974218159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (16940953/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (116862843/2500000000) := imul_nn (16940953/625000000) (116862843/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (176382183/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3657003543/10000000000) := imul_nn (176382183/500000000) (3657003543/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1143175961/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (635457459/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4409831639/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2723870377/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8r : (5816197992075886097/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (5816197992075886097/204800000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3425061/1048576) (3482843/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3373/1024) (28891/1048576) (by norm_num) hx8
  have hc8r : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7686407/7812500) := cos_encl2 _ (3373/1024) (isub (-9925982573/10000000000) (-7686407/7812500) (imul_py (-9884167649/10000000000) (-2470103971/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-10453731/2500000000) (10453731/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-622364479/5000000000) := sin_encl2 _ (3373/1024) (iadd (-1789974143/10000000000) (-622364479/5000000000) (imul_py (-1517639579/10000000000) (-758531761/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-68083641/2500000000) (68083641/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7686407/7812500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-622364479/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3397175123/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3259617247/10000000000) := imul_px (-3397175123/10000000000) (-3259617247/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-612620019/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-412389931/10000000000) := imul_px (-612620019/10000000000) (-412389931/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1110823201/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-2572811/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (189860581/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5035350823/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp59 rp60 h1 h2
  have hx9r : (1536409285701697337/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (1536409285701697337/51200000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5112069/1048576) (5172987/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2511/512) (30459/1048576) (by norm_num) hx9
  have hc9r : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2192468179/10000000000) := cos_encl2 _ (2511/512) (isub (202671169/1250000000) (2192468179/10000000000) (imul_nn (1906516423/10000000000) (476830277/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-285147071/10000000000) (285147071/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-487843799/500000000) := sin_encl2 _ (2511/512) (iadd (-9871825051/10000000000) (-487843799/500000000) (imul_py (-2454105313/2500000000) (-9812279779/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-55403799/10000000000) (55403799/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2192468179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-487843799/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (25229601/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (706158551/10000000000) := imul_nn (25229601/500000000) (706158551/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-317955523/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3036471457/10000000000) := imul_px (-317955523/1000000000) (-3036471457/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-606231181/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (623828599/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (61765639/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (999439683/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (644033050510172867/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4032977790380633907/128000000000000000) := imul_nn (644033050510172867/20480000000000000) (4032977790380633907/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (32501/1048576) (96523/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (63/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999925187/5000000000) := cos_encl2 _ (63/1024) (isub (311176851/312500000) (4999925187/5000000000) (imul_nn (9976429303/10000000000) (9981080303/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-18770071/10000000000) (18770071/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (919549429/10000000000) := sin_encl2 _ (63/1024) (iadd (38732089/1250000000) (919549429/10000000000) (imul_nn (76819977/1250000000) (24593853/400000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2380493/78125000) (2380493/78125000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4999925187/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (919549429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1465132847/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3050483717/10000000000) := imul_nn (1465132847/5000000000) (3050483717/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (45591161/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (140255627/5000000000) := imul_nn (45591161/5000000000) (140255627/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2324034513/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (918578079/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (88604839/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (113969531/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp63 rp64 h1 h2
  have hx11r : (3353456539007211449/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8399827140615818289/256000000000000000) := imul_nn (3353456539007211449/102400000000000000) (8399827140615818289/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1397343/1048576) (1463713/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1397/1024) (33185/1048576) (by norm_num) hx11
  have hc11r : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2360482803/10000000000) := cos_encl2 _ (1397/1024) (isub (173995457/1000000000) (2360482803/10000000000) (imul_nn (409941039/2000000000) (1025366089/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-495601/16000000) (495601/16000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852367271/10000000000) := sin_encl2 _ (1397/1024) (iadd (9717663983/10000000000) (9852367271/10000000000) (imul_nn (1222820613/1250000000) (195749327/200000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-64900921/10000000000) (64900921/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2360482803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9852367271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (3802663/78125000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (68554027/1000000000) := imul_nn (3802663/78125000) (68554027/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (2718452683/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1430680729/5000000000) := imul_nn (2718452683/10000000000) (1430680729/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2810775377/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2179926293/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (685458279/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2570376039/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp65 rp66 h1 h2
  have hx12r : (6950283899454415211/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8704627994210492179/256000000000000000) := imul_nn (6950283899454415211/204800000000000000) (8704627994210492179/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2643343/1048576) (2712177/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2615/1024) (34417/1048576) (by norm_num) hx12
  have hc12r : (-8503207507/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1626931417/2000000000) := cos_encl2 _ (2615/1024) (isub (-8503207507/10000000000) (-1626931417/2000000000) (imul_py (-4160586723/5000000000) (-4158345573/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-182034061/10000000000) (182034061/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5269886037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5819118701/10000000000) := sin_encl2 _ (2615/1024) (iadd (5269886037/10000000000) (5819118701/10000000000) (imul_nn (277150433/500000000) (2772998039/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-273122623/10000000000) (273122623/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8503207507/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1626931417/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5269886037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5819118701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1180592847/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2172821021/10000000000) := imul_px (-1180592847/5000000000) (-2172821021/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1407621617/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1615863169/10000000000) := imul_nn (1407621617/10000000000) (1615863169/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (449589683/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (437406313/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1208728253/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6756615247/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13r : (7174163352817295403/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (898501759919089229/25600000000000000) := imul_nn (7174163352817295403/204800000000000000) (898501759919089229/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3789651/1048576) (3860653/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7471/2048) (35501/1048576) (by norm_num) hx13
  have hc13r : (-8909375077/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8575959883/10000000000) := cos_encl2 _ (7471/2048) (isub (-8909375077/10000000000) (-8575959883/10000000000) (imul_py (-8745173531/10000000000) (-8740161429/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-82100773/5000000000) (82100773/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-5146022283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22755413/50000000) := sin_encl2 _ (7471/2048) (iadd (-5146022283/10000000000) (-22755413/50000000) (imul_py (-242497113/500000000) (-4847162623/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-296080023/10000000000) (296080023/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8909375077/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8575959883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-5146022283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-22755413/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-593485943/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-548832897/2500000000) := imul_px (-593485943/2500000000) (-548832897/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1371181193/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1165016573/10000000000) := imul_px (-1371181193/10000000000) (-1165016573/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1924354089/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-8300023/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3463731819/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2795799337/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp69 rp70 h1 h2
  have hx14r : (92268041886640663/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1155577228205672557/32000000000000000) := imul_nn (92268041886640663/2560000000000000) (1155577228205672557/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4850999/1048576) (4924105/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (4773/1024) (36553/1048576) (by norm_num) hx14
  have hc14r : (-430238017/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163887221/10000000000) := cos_encl2 _ (4773/1024) (isub (-430238017/5000000000) (-163887221/10000000000) (imul_py (-128084319/2500000000) (-512025979/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-174069379/5000000000) (174069379/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2501181701/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9962939/10000000) := sin_encl2 _ (4773/1024) (iadd (-2501181701/2500000000) (-9962939/10000000) (imul_py (-4993433451/5000000000) (-4990399451/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-8929951/5000000000) (8929951/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-430238017/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-163887221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2501181701/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962939/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-220681951/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-40333349/10000000000) := imul_px (-220681951/10000000000) (-40333349/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1282930921/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-153245133/625000000) := imul_px (-1282930921/5000000000) (-153245133/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-53625901/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-12158343/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (897869977/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1569838273/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (22796893/10000000000) (129875229/1250000000) hM hS14 (by norm_num)
  have e2 := imul_nn (12262413699/10000000000) (21481029181/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (-1544773657/5000000000) (-282333443/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (4597831639/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (10859098327/2500000000) := iadd (4597831639/5000000000) (10859098327/2500000000) (iadd (383912831/312500000) (22000530097/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-29351801751/10000000000) (-664196979/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-1520780827/10000000000) (-420876551/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-8980516447/2500000000) (-1072715931/312500000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (337249037/625000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (9194662409/2500000000) := isub (337249037/625000000) (9194662409/2500000000) (isub (-72327313/25000000) (107072981/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (18906257/10000000000) (106892821/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-7022042213/2000000000) (-6697291203/2000000000) hT hi14 (by norm_num)
  have hY := iadd (-4386413101/1250000000) (-16689781597/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1509861083/5000000000) (-110168337/2000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (1149338497/10000000000) (124283933/1000000000) hM hi14 (by norm_num)
  have hYI := isub (-532820187/1250000000) (-850090091/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1874980621339/10000000000) (-1867615365981/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (42678833/100000000) (4276123047/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1506543647/2000000000) (41377438161/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-68574631/312500000) (-4185807/40000000) hwi hi14 (by norm_num)
  have hZ := iadd (5338330043/10000000000) (40330986411/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-47183159/2500000000) (-8606901/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (114481186061/2500000000) (481094123079/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-96256571143/2000000000) (-228970979023/5000000000) g3 g4 (by norm_num)
  have hPR2 : (25917220649/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (15305527777/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3381295779/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (9046021349/2500000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (25917220649/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3381295779/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (33/64) (17/32) (3503/256) (268923/1048576) (25917220649/10000000000) (3381295779/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (6979/512) ≤ t) (h4 : t ≤ (13985/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6979/512) ≤ t ∧ t ≤ (13985/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2r : (2418737086560679353/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (969366332014326349/102400000000000000) := imul_nn (2418737086560679353/256000000000000000) (969366332014326349/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3318749/1048576) (3338275/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6501/2048) (9763/1048576) (by norm_num) hx2
  have hc2r : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4995583383/5000000000) := cos_encl2 _ (6501/2048) (isub (-9997692533/10000000000) (-4995583383/5000000000) (imul_py (-4997323129/5000000000) (-9994213041/10000000000) pt71.1 hd2.1 (by norm_num)) (imul_nx (-121851/400000000) (121851/400000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234107567/10000000000) := sin_encl2 _ (6501/2048) (iadd (-52529563/1250000000) (-234107567/10000000000) (imul_py (-327179127/10000000000) (-20447809/625000000) pt71.2 hd2.1 (by norm_num)) (imul_nx (-93057377/10000000000) (93057377/10000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4995583383/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-234107567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6917954233/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6838964161/10000000000) := imul_px (-6917954233/10000000000) (-6838964161/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-72696197/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-51279/3200000) := imul_px (-72696197/2500000000) (-51279/3200000) hp2 hs2 (by norm_num)
  have hS2 : (3082045767/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3161035839/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-72696197/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-51279/3200000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp75 rp76 h1 h2
  have hx3r : (3833607581304117631/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3072818571407190203/204800000000000000) := imul_nn (3833607581304117631/256000000000000000) (3072818571407190203/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (631415/262144) (639113/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4963/2048) (3849/262144) (by norm_num) hx3
  have hc3r : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3716065983/5000000000) := cos_encl2 _ (4963/2048) (isub (-1906547359/2500000000) (-3716065983/5000000000) (imul_py (-1505913303/2000000000) (-7528754887/10000000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-96622921/10000000000) (96622921/10000000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6691256079/10000000000) := sin_encl2 _ (4963/2048) (iadd (6469436947/10000000000) (6691256079/10000000000) (imul_nn (6579991839/10000000000) (6580701187/10000000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-27638723/2500000000) (27638723/2500000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3716065983/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6691256079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1063596883/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2037781553/5000000000) := imul_px (-1063596883/2500000000) (-2037781553/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (886912351/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3732820523/10000000000) := imul_nn (886912351/2500000000) (3732820523/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-234468353/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-914527267/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (407108077/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (223285853/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp78 rp79 h1 h2
  have hx4r : (4837474173124603941/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (193873266402741083/10240000000000000) := imul_nn (4837474173124603941/256000000000000000) (193873266402741083/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (48757/1048576) (87435/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (133/2048) (19339/1048576) (by norm_num) hx4
  have hc4r : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497722319/2500000000) := cos_encl2 _ (133/2048) (isub (2491313631/2500000000) (2497722319/2500000000) (imul_nn (9977223321/10000000000) (9978920479/10000000000) pt77.1 hd4.1 (by norm_num)) (imul_px (-11968797/10000000000) (11968797/10000000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (832999993/10000000000) := sin_encl2 _ (133/2048) (iadd (464805011/10000000000) (832999993/10000000000) (imul_nn (162211829/2500000000) (81119711/1250000000) pt77.2 hd4.1 (by norm_num)) (imul_px (-36808461/2000000000) (36808461/2000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497722319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (832999993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4669137707/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4783655639/10000000000) := imul_nn (4669137707/10000000000) (4783655639/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (217780549/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (199420943/5000000000) := imul_nn (217780549/10000000000) (199420943/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1748397971/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (967282093/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (694929033/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1985707767/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5r : (11232267190871072493/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (450159784108066703/20480000000000000) := imul_nn (11232267190871072493/512000000000000000) (450159784108066703/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3238489/1048576) (3283367/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6369/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985889327/10000000000) := cos_encl2 _ (6369/2048) (isub (-2000351089/2000000000) (-9985889327/10000000000) (imul_py (-9994966657/10000000000) (-1998535623/2000000000) pt80.1 hd5.1 (by norm_num)) (imul_px (-1697197/2500000000) (1697197/2500000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (132781939/2500000000) := sin_encl2 _ (6369/2048) (iadd (51640289/5000000000) (132781939/2500000000) (imul_nn (317167847/10000000000) (317240487/10000000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-213887269/10000000000) (213887269/10000000000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9985889327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (132781939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4253520671/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-828261269/2000000000) := imul_px (-4253520671/10000000000) (-828261269/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4283209/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (112938319/5000000000) := imul_nn (4283209/1000000000) (112938319/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-756724729/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-272177973/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (703495451/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1049323043/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp84 rp85 h1 h2
  have hx6r : (12504689335736077459/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1002310247086671833/40960000000000000) := imul_nn (12504689335736077459/512000000000000000) (1002310247086671833/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5844157/1048576) (5893955/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11463/2048) (24899/1048576) (by norm_num) hx6
  have hc6r : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7888168643/10000000000) := cos_encl2 _ (11463/2048) (isub (3792574983/5000000000) (7888168643/10000000000) (imul_nn (773556857/1000000000) (7737750039/10000000000) pt83.1 hd6.1 (by norm_num)) (imul_nx (-37604651/2500000000) (37604651/2500000000) pt83.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6149082387/10000000000) := sin_encl2 _ (11463/2048) (iadd (-1629585583/2500000000) (-6149082387/10000000000) (imul_py (-6334605303/10000000000) (-791602427/1250000000) pt83.2 hd6.1 (by norm_num)) (imul_px (-183737029/10000000000) (183737029/10000000000) pt83.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7888168643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6149082387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2847164243/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3044973501/10000000000) := imul_nn (2847164243/10000000000) (3044973501/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2516196163/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2308121471/10000000000) := imul_px (-2516196163/10000000000) (-2308121471/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1045219757/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (346599441/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (250320273/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1889170701/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp87 rp88 h1 h2
  have hx7r : (13580506930250511041/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1360677671727550647/51200000000000000) := imul_nn (13580506930250511041/512000000000000000) (1360677671727550647/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (729643/524288) (756693/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2903/2048) (13525/524288) (by norm_num) hx7
  have hc7r : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (111381391/625000000) := cos_encl2 _ (2903/2048) (isub (635854093/5000000000) (111381391/625000000) (imul_nn (1526651147/10000000000) (305431859/2000000000) pt86.1 hd7.1 (by norm_num)) (imul_px (-254942961/10000000000) (254942961/10000000000) pt86.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480524309/2500000000) := sin_encl2 _ (2903/2048) (iadd (1968003389/2000000000) (2480524309/2500000000) (imul_nn (4939706453/5000000000) (395308051/400000000) pt86.2 hd7.1 (by norm_num)) (imul_px (-39395961/10000000000) (39395961/10000000000) pt86.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (111381391/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2480524309/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (438757249/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (126766481/2000000000) := imul_nn (438757249/10000000000) (126766481/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (106092017/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (705789663/2000000000) := imul_nn (106092017/312500000) (705789663/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2529196763/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3406627933/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1099056409/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (677264877/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp90 rp91 h1 h2
  have hx8r : (14512422519377050079/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5816197992080993419/204800000000000000) := imul_nn (14512422519377050079/512000000000000000) (5816197992080993419/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3367849/1048576) (3425367/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3317/1024) (28759/1048576) (by norm_num) hx8
  have hc8r : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2480464623/2500000000) := cos_encl2 _ (3317/1024) (isub (-9979089269/10000000000) (-2480464623/2500000000) (imul_py (-4976172741/5000000000) (-9948602279/10000000000) pt89.1 hd8.1 (by norm_num)) (imul_nx (-26743787/10000000000) (26743787/10000000000) pt89.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-350886381/5000000000) := sin_encl2 _ (3317/1024) (iadd (-1248059891/10000000000) (-350886381/5000000000) (imul_py (-975099701/10000000000) (-121841619/1250000000) pt89.2 hd8.1 (by norm_num)) (imul_nx (-27296019/1000000000) (27296019/1000000000) pt89.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2480464623/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-350886381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1653082633/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3182112011/10000000000) := imul_px (-1653082633/5000000000) (-3182112011/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-25843367/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-225070689/10000000000) := imul_px (-25843367/625000000) (-225070689/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-776968503/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (112257961/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (995682941/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5193048327/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (3833607581305736759/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6145637142811899467/204800000000000000) := imul_nn (3833607581305736759/128000000000000000) (6145637142811899467/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5051121/1048576) (5112079/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9925/2048) (30479/1048576) (by norm_num) hx9
  have hc9r : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (101381731/625000000) := cos_encl2 _ (9925/2048) (isub (261349871/2500000000) (101381731/625000000) (imul_nn (133347181/1000000000) (133403537/1000000000) pt92.1 hd9.1 (by norm_num)) (imul_nx (-144036163/5000000000) (144036163/5000000000) pt92.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493382743/500000000) := sin_encl2 _ (9925/2048) (iadd (-2487348621/2500000000) (-493382743/500000000) (imul_py (-396424721/400000000) (-9906431319/10000000000) pt92.2 hd9.1 (by norm_num)) (imul_px (-38776459/10000000000) (38776459/10000000000) pt92.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (101381731/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-493382743/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (78590619/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (504822287/10000000000) := imul_nn (78590619/2500000000) (504822287/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-154819439/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2967306243/10000000000) := imul_px (-154819439/500000000) (-2967306243/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-462606027/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (729338209/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (110792873/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (556435521/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp96 rp97 h1 h2
  have hx10r : (1606974136399891469/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3220165252553420793/102400000000000000) := imul_nn (1606974136399891469/51200000000000000) (3220165252553420793/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6556947/1048576) (6620909/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12869/2048) (31981/1048576) (by norm_num) hx10
  have hc10r : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000076539/5000000000) := cos_encl2 _ (12869/2048) (isub (2498798319/2500000000) (5000076539/5000000000) (imul_nn (4997673817/5000000000) (7812499/7812500) pt95.1 hd10.1 (by norm_num)) (imul_px (-77179/5000000000) (77179/5000000000) pt95.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (19378471/625000000) := sin_encl2 _ (12869/2048) (iadd (-299935909/10000000000) (19378471/625000000) (imul_nn (1264659/2500000000) (5060991/10000000000) pt95.2 hd10.1 (by norm_num)) (imul_px (-60998909/2000000000) (60998909/2000000000) pt95.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5000076539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (19378471/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2837369887/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2942773447/10000000000) := imul_nn (2837369887/10000000000) (2942773447/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-5516437/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (22810231/2500000000) := imul_px (-5516437/625000000) (22810231/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (118738193/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (459013957/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (99759999/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (72405719/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp99 rp100 h1 h2
  have hx11r : (8367455554426645943/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6706913078019538611/204800000000000000) := imul_nn (8367455554426645943/256000000000000000) (6706913078019538611/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1331107/1048576) (1397853/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2665/2048) (33373/1048576) (by norm_num) hx11
  have hc11r : (1177312797/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1484766351/5000000000) := cos_encl2 _ (2665/2048) (isub (1177312797/5000000000) (1484766351/5000000000) (imul_nn (1330702417/5000000000) (1331376731/5000000000) pt98.1 hd11.1 (by norm_num)) (imul_px (-7669481/250000000) (7669481/250000000) pt98.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4774670379/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9723717453/10000000000) := sin_encl2 _ (2665/2048) (iadd (4774670379/5000000000) (9723717453/10000000000) (imul_nn (9634088141/10000000000) (963897007/1000000000) pt98.2 hd11.1 (by norm_num)) (imul_px (-84747383/10000000000) (84747383/10000000000) pt98.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1177312797/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1484766351/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4774670379/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9723717453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (317234171/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (415354079/5000000000) := imul_nn (317234171/5000000000) (415354079/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2573128577/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2720149/10000000) := imul_nn (2573128577/10000000000) (2720149/10000000) hp11 hs11 (by norm_num)
  have hS11 : (1504616101/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2251409907/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3371208569/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (629641501/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp102 rp103 h1 h2
  have hx12r : (17342163508863912677/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6950283899459533721/204800000000000000) := imul_nn (17342163508863912677/512000000000000000) (6950283899459533721/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (321845/131072) (330443/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (637/256) (4299/131072) (by norm_num) hx12
  have hc12r : (-2035027857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7737125823/10000000000) := cos_encl2 _ (637/256) (isub (-2035027857/2500000000) (-7737125823/10000000000) (imul_py (-7940754211/10000000000) (-49603019/62500000) pt101.1 hd12.1 (by norm_num)) (imul_px (-199357217/10000000000) (199357217/10000000000) pt101.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1453619023/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (253545573/400000000) := sin_encl2 _ (637/256) (iadd (1453619023/2500000000) (253545573/400000000) (imul_nn (37968269/62500000) (6078192377/10000000000) pt101.2 hd12.1 (by norm_num)) (imul_nx (-65111737/2500000000) (65111737/2500000000) pt101.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2035027857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-7737125823/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1453619023/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (253545573/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2174280339/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1987934737/10000000000) := imul_px (-2174280339/10000000000) (-1987934737/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (373484911/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (84654731/500000000) := imul_nn (373484911/2500000000) (84654731/500000000) hp12 hs12 (by norm_num)
  have hS12 : (834951863/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2514885077/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4865148213/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1682556657/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp105 rp106 h1 h2
  have hx13r : (17900781565717520421/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (717416335282241671/20480000000000000) := imul_nn (17900781565717520421/512000000000000000) (717416335282241671/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1859405/524288) (1895091/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (7333/2048) (17843/524288) (by norm_num) hx13
  have hc13r : (-71847861/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1112749727/1250000000) := cos_encl2 _ (7333/2048) (isub (-71847861/78125000) (-1112749727/1250000000) (imul_py (-452594153/500000000) (-2261660241/2500000000) pt104.1 hd13.1 (by norm_num)) (imul_nx (-36160787/2500000000) (36160787/2500000000) pt104.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2279084271/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3939584989/10000000000) := sin_encl2 _ (7333/2048) (iadd (-2279084271/5000000000) (-3939584989/10000000000) (imul_py (-212505371/500000000) (-4247646111/10000000000) pt104.2 hd13.1 (by norm_num)) (imul_nx (-154030561/5000000000) (154030561/5000000000) pt104.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-71847861/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1112749727/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2279084271/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3939584989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-47083821/200000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-547317647/2500000000) := imul_px (-47083821/200000000) (-547317647/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1166831839/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-484431569/5000000000) := imul_px (-1166831839/10000000000) (-484431569/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1519239187/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (325614489/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1849158187/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (576136349/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-9539487/625000000) (712143369/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (25205615209/5000000000) (19671061623/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-612089673/200000000) (-7115129411/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (614191093/312500000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (50935872217/10000000000) := iadd (614191093/312500000) (50935872217/10000000000) (iadd (25129299313/5000000000) (79396389861/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1037429689/500000000) (4446990849/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-84394973/312500000) (-837899803/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (-15168813907/10000000000) (-6297610397/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-323878669/500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5579110973/2500000000) := isub (-323878669/500000000) (5579110973/2500000000) (isub (-9536397087/5000000000) (1429525997/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (198402647/2000000000) (220705411/2000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-7967843393/5000000000) (-13206437187/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-14943673551/10000000000) (-3025727533/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-16075860271/5000000000) (-14920819759/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (439016109/10000000000) (21878097/400000000) hM hi13 (by norm_num)
  have hYI := isub (-32698672967/10000000000) (-30280655627/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-933880925179/5000000000) (-465102624893/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (8519287109/10000000000) (12803649903/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (407294198831/10000000000) (87941364633/2000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-1493970637/10000000000) (-206350581/2500000000) hwi hi13 (by norm_num)
  have hZ := iadd (202900114097/5000000000) (438881420841/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3014223801/10000000000) (-1865102469/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (90124157729/5000000000) (217936399467/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-55237655817/2500000000) (-182113417927/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7076713389/2500000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (12244210287/2000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7246404283/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (2343649167/625000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7076713389/2500000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7246404283/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (17/32) (35/64) (13985/1024) (4294749/16777216) (7076713389/2500000000) (7246404283/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (6979/512) ≤ t) (h4 : t ≤ (13985/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6979/512) ≤ t ∧ t ≤ (13985/1024) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (2418737086560679353/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (969366332014326349/102400000000000000) := imul_nn (2418737086560679353/256000000000000000) (969366332014326349/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3318749/1048576) (3338275/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6501/2048) (9763/1048576) (by norm_num) hx2
  have hc2r : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4995583383/5000000000) := cos_encl2 _ (6501/2048) (isub (-9997692533/10000000000) (-4995583383/5000000000) (imul_py (-4997323129/5000000000) (-9994213041/10000000000) pt71.1 hd2.1 (by norm_num)) (imul_nx (-121851/400000000) (121851/400000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234107567/10000000000) := sin_encl2 _ (6501/2048) (iadd (-52529563/1250000000) (-234107567/10000000000) (imul_py (-327179127/10000000000) (-20447809/625000000) pt71.2 hd2.1 (by norm_num)) (imul_nx (-93057377/10000000000) (93057377/10000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4995583383/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-234107567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1368686807/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-676529477/1000000000) := imul_px (-1368686807/2000000000) (-676529477/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-57530491/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-79260347/5000000000) := imul_px (-57530491/2000000000) (-79260347/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (631313193/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (323470523/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-57530491/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-79260347/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp109 rp110 h1 h2
  have hx3r : (3833607581304117631/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3072818571407190203/204800000000000000) := imul_nn (3833607581304117631/256000000000000000) (3072818571407190203/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (631415/262144) (639113/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4963/2048) (3849/262144) (by norm_num) hx3
  have hc3r : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3716065983/5000000000) := cos_encl2 _ (4963/2048) (isub (-1906547359/2500000000) (-3716065983/5000000000) (imul_py (-1505913303/2000000000) (-7528754887/10000000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-96622921/10000000000) (96622921/10000000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6691256079/10000000000) := sin_encl2 _ (4963/2048) (iadd (6469436947/10000000000) (6691256079/10000000000) (imul_nn (6579991839/10000000000) (6580701187/10000000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-27638723/2500000000) (27638723/2500000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3716065983/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6691256079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4181980803/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4006199797/10000000000) := imul_px (-4181980803/10000000000) (-4006199797/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1743635413/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3669290503/10000000000) := imul_nn (1743635413/5000000000) (3669290503/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-512707419/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-771494567/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3199618371/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3510769809/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp111 rp112 h1 h2
  have hx4r : (4837474173124603941/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (193873266402741083/10240000000000000) := imul_nn (4837474173124603941/256000000000000000) (193873266402741083/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (48757/1048576) (87435/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (133/2048) (19339/1048576) (by norm_num) hx4
  have hc4r : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497722319/2500000000) := cos_encl2 _ (133/2048) (isub (2491313631/2500000000) (2497722319/2500000000) (imul_nn (9977223321/10000000000) (9978920479/10000000000) pt77.1 hd4.1 (by norm_num)) (imul_px (-11968797/10000000000) (11968797/10000000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (832999993/10000000000) := sin_encl2 _ (133/2048) (iadd (464805011/10000000000) (832999993/10000000000) (imul_nn (162211829/2500000000) (81119711/1250000000) pt77.2 hd4.1 (by norm_num)) (imul_px (-36808461/2000000000) (36808461/2000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497722319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (832999993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (285567993/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4681151637/10000000000) := imul_nn (285567993/625000000) (4681151637/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (213113969/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (97573879/2500000000) := imul_nn (213113969/10000000000) (97573879/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (70873461/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (390965707/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (170636617/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (156042613/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp113 rp114 h1 h2
  have hx5r : (11232267190871072493/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (450159784108066703/20480000000000000) := imul_nn (11232267190871072493/512000000000000000) (450159784108066703/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3238489/1048576) (3283367/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6369/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985889327/10000000000) := cos_encl2 _ (6369/2048) (isub (-2000351089/2000000000) (-9985889327/10000000000) (imul_py (-9994966657/10000000000) (-1998535623/2000000000) pt80.1 hd5.1 (by norm_num)) (imul_px (-1697197/2500000000) (1697197/2500000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (132781939/2500000000) := sin_encl2 _ (6369/2048) (iadd (51640289/5000000000) (132781939/2500000000) (imul_nn (317167847/10000000000) (317240487/10000000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-213887269/10000000000) (213887269/10000000000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9985889327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (132781939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4147889257/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2019230701/5000000000) := imul_px (-4147889257/10000000000) (-2019230701/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (104421/25000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (44053449/2000000000) := imul_nn (104421/25000000) (44053449/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-604216207/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-32201083/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (172725037/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (412133257/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp115 rp116 h1 h2
  have hx6r : (12504689335736077459/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1002310247086671833/40960000000000000) := imul_nn (12504689335736077459/512000000000000000) (1002310247086671833/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5844157/1048576) (5893955/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11463/2048) (24899/1048576) (by norm_num) hx6
  have hc6r : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7888168643/10000000000) := cos_encl2 _ (11463/2048) (isub (3792574983/5000000000) (7888168643/10000000000) (imul_nn (773556857/1000000000) (7737750039/10000000000) pt83.1 hd6.1 (by norm_num)) (imul_nx (-37604651/2500000000) (37604651/2500000000) pt83.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6149082387/10000000000) := sin_encl2 _ (11463/2048) (iadd (-1629585583/2500000000) (-6149082387/10000000000) (imul_py (-6334605303/10000000000) (-791602427/1250000000) pt83.2 hd6.1 (by norm_num)) (imul_px (-183737029/10000000000) (183737029/10000000000) pt83.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7888168643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6149082387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2768559917/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2960907779/10000000000) := imul_nn (2768559917/10000000000) (2960907779/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1223364471/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2244399003/10000000000) := imul_px (-1223364471/5000000000) (-2244399003/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (216434371/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2832103447/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (503885899/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1876933567/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp117 rp118 h1 h2
  have hx7r : (13580506930250511041/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1360677671727550647/51200000000000000) := imul_nn (13580506930250511041/512000000000000000) (1360677671727550647/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (729643/524288) (756693/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2903/2048) (13525/524288) (by norm_num) hx7
  have hc7r : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (111381391/625000000) := cos_encl2 _ (2903/2048) (isub (635854093/5000000000) (111381391/625000000) (imul_nn (1526651147/10000000000) (305431859/2000000000) pt86.1 hd7.1 (by norm_num)) (imul_px (-254942961/10000000000) (254942961/10000000000) pt86.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480524309/2500000000) := sin_encl2 _ (2903/2048) (iadd (1968003389/2000000000) (2480524309/2500000000) (imul_nn (4939706453/5000000000) (395308051/400000000) pt86.2 hd7.1 (by norm_num)) (imul_px (-39395961/10000000000) (39395961/10000000000) pt86.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (111381391/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2480524309/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (425617671/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (614850929/10000000000) := imul_nn (425617671/10000000000) (614850929/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3293275257/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3423266359/10000000000) := imul_nn (3293275257/10000000000) (3423266359/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2589961381/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (430869297/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (860209411/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2650099963/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp119 rp120 h1 h2
  have hx8r : (14512422519377050079/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5816197992080993419/204800000000000000) := imul_nn (14512422519377050079/512000000000000000) (5816197992080993419/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3367849/1048576) (3425367/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3317/1024) (28759/1048576) (by norm_num) hx8
  have hc8r : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2480464623/2500000000) := cos_encl2 _ (3317/1024) (isub (-9979089269/10000000000) (-2480464623/2500000000) (imul_py (-4976172741/5000000000) (-9948602279/10000000000) pt89.1 hd8.1 (by norm_num)) (imul_nx (-26743787/10000000000) (26743787/10000000000) pt89.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-350886381/5000000000) := sin_encl2 _ (3317/1024) (iadd (-1248059891/10000000000) (-350886381/5000000000) (imul_py (-975099701/10000000000) (-121841619/1250000000) pt89.2 hd8.1 (by norm_num)) (imul_nx (-27296019/1000000000) (27296019/1000000000) pt89.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2480464623/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-350886381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-25003671/78125000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-123215323/400000000) := imul_px (-25003671/78125000) (-123215323/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-200137407/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-43575081/2000000000) := imul_px (-200137407/5000000000) (-43575081/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-610508507/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (366571301/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3900772241/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5082324521/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp121 rp122 h1 h2
  have hx9r : (3833607581305736759/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6145637142811899467/204800000000000000) := imul_nn (3833607581305736759/128000000000000000) (6145637142811899467/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5051121/1048576) (5112079/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9925/2048) (30479/1048576) (by norm_num) hx9
  have hc9r : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (101381731/625000000) := cos_encl2 _ (9925/2048) (isub (261349871/2500000000) (101381731/625000000) (imul_nn (133347181/1000000000) (133403537/1000000000) pt92.1 hd9.1 (by norm_num)) (imul_nx (-144036163/5000000000) (144036163/5000000000) pt92.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493382743/500000000) := sin_encl2 _ (9925/2048) (iadd (-2487348621/2500000000) (-493382743/500000000) (imul_py (-396424721/400000000) (-9906431319/10000000000) pt92.2 hd9.1 (by norm_num)) (imul_px (-38776459/10000000000) (38776459/10000000000) pt92.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (101381731/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-493382743/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (151876513/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (243892553/5000000000) := imul_nn (151876513/5000000000) (243892553/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1495944581/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1433581167/5000000000) := imul_px (-1495944581/5000000000) (-1433581167/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-306755481/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (854356407/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (908883079/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2215162187/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp123 rp124 h1 h2
  have hx10r : (1606974136399891469/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3220165252553420793/102400000000000000) := imul_nn (1606974136399891469/51200000000000000) (3220165252553420793/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6556947/1048576) (6620909/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12869/2048) (31981/1048576) (by norm_num) hx10
  have hc10r : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000076539/5000000000) := cos_encl2 _ (12869/2048) (isub (2498798319/2500000000) (5000076539/5000000000) (imul_nn (4997673817/5000000000) (7812499/7812500) pt95.1 hd10.1 (by norm_num)) (imul_px (-77179/5000000000) (77179/5000000000) pt95.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (19378471/625000000) := sin_encl2 _ (12869/2048) (iadd (-299935909/10000000000) (19378471/625000000) (imul_nn (1264659/2500000000) (5060991/10000000000) pt95.2 hd10.1 (by norm_num)) (imul_px (-60998909/2000000000) (60998909/2000000000) pt95.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5000076539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (19378471/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2737101701/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (354847603/1250000000) := imul_nn (2737101701/10000000000) (354847603/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (-10642991/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (5501039/625000000) := imul_px (-10642991/1250000000) (5501039/625000000) hp10 hs10 (by norm_num)
  have hS10 : (121517311/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3693137231/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (823739151/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2303178811/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp125 rp126 h1 h2
  have hx11r : (8367455554426645943/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6706913078019538611/204800000000000000) := imul_nn (8367455554426645943/256000000000000000) (6706913078019538611/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1331107/1048576) (1397853/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2665/2048) (33373/1048576) (by norm_num) hx11
  have hc11r : (1177312797/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1484766351/5000000000) := cos_encl2 _ (2665/2048) (isub (1177312797/5000000000) (1484766351/5000000000) (imul_nn (1330702417/5000000000) (1331376731/5000000000) pt98.1 hd11.1 (by norm_num)) (imul_px (-7669481/250000000) (7669481/250000000) pt98.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4774670379/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9723717453/10000000000) := sin_encl2 _ (2665/2048) (iadd (4774670379/5000000000) (9723717453/10000000000) (imul_nn (9634088141/10000000000) (963897007/1000000000) pt98.2 hd11.1 (by norm_num)) (imul_px (-84747383/10000000000) (84747383/10000000000) pt98.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1177312797/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1484766351/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4774670379/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9723717453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (611136559/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (800159729/10000000000) := imul_nn (611136559/10000000000) (800159729/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (154906561/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2620118349/10000000000) := imul_nn (154906561/625000000) (2620118349/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3041482779/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (14041553/31250000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3302244127/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (123082429/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp127 rp128 h1 h2
  have hx12r : (17342163508863912677/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6950283899459533721/204800000000000000) := imul_nn (17342163508863912677/512000000000000000) (6950283899459533721/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (321845/131072) (330443/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (637/256) (4299/131072) (by norm_num) hx12
  have hc12r : (-2035027857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7737125823/10000000000) := cos_encl2 _ (637/256) (isub (-2035027857/2500000000) (-7737125823/10000000000) (imul_py (-7940754211/10000000000) (-49603019/62500000) pt101.1 hd12.1 (by norm_num)) (imul_px (-199357217/10000000000) (199357217/10000000000) pt101.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1453619023/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (253545573/400000000) := sin_encl2 _ (637/256) (iadd (1453619023/2500000000) (253545573/400000000) (imul_nn (37968269/62500000) (6078192377/10000000000) pt101.2 hd12.1 (by norm_num)) (imul_nx (-65111737/2500000000) (65111737/2500000000) pt101.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2035027857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-7737125823/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1453619023/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (253545573/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1045739039/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1912229293/10000000000) := imul_px (-1045739039/5000000000) (-1912229293/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1437046749/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (325723433/2000000000) := imul_nn (1437046749/10000000000) (325723433/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (950004701/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2581067667/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1184822719/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (262076573/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1169546287/10000000000) (-25976691/625000000) hM hS12 (by norm_num)
  have e2 := imul_nn (64600607467/10000000000) (17896195671/2000000000) hT hI12 (by norm_num)
  have e3 := icmul (-3137217117/1250000000) (-5736687879/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (9583331061/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (66118599783/10000000000) := iadd (9583331061/2500000000) (66118599783/10000000000) (iadd (3171553059/500000000) (89065351299/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3237345121/2500000000) (17625112951/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-2968836179/10000000000) (-1036719879/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (4311140247/2500000000) (977170299/500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-2260292869/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (20974501093/10000000000) := isub (-2260292869/5000000000) (20974501093/10000000000) (isub (7511410121/5000000000) (38219062081/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (167320063/2000000000) (189540201/2000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (391763643/200000000) (11121196803/5000000000) hT hi12 (by norm_num)
  have hY := iadd (4084956493/2000000000) (23190094611/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-14281894981/5000000000) (-5213065717/2000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-737967153/10000000000) (-39294247/625000000) hM hi12 (by norm_num)
  have hYI := isub (-2793508201/1000000000) (-3165920179/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2918355003/15625000) (-372079170227/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1597366333/1250000000) (4267883301/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (355750344311/10000000000) (390635232807/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (459098019/2500000000) (2780299201/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (357586736387/10000000000) (49176941501/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1785236873/5000000000) (-1221812277/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-304184515293/10000000000) (-66836895243/2500000000) hw hi12 (by norm_num)
  have hZI := isub (131888553613/5000000000) (301740890739/10000000000) g3 g4 (by norm_num)
  have hPR2 : (14610759081/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (58638260857/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2493720111/2500000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (37037464951/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14610759081/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2493720111/2500000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (35/64) (9/16) (13985/1024) (4310651/16777216) (14610759081/5000000000) (2493720111/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (13985/1024) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13985/1024) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2r : (969366332011781079/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (969366332011781079/102400000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (417229/131072) (419635/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3269/1024) (1203/131072) (by norm_num) hx2
  have hc2r : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9982024321/10000000000) := cos_encl2 _ (3269/1024) (isub (-9991764171/10000000000) (-9982024321/10000000000) (imul_py (-2496776143/2500000000) (-124833549/125000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4659599/10000000000) (4659599/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207999303/5000000000) := sin_encl2 _ (3269/1024) (iadd (-599346511/10000000000) (-207999303/5000000000) (imul_py (-507683251/10000000000) (-253830933/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-4583163/500000000) (4583163/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9982024321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-207999303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-864231509/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6832706147/10000000000) := imul_px (-864231509/1250000000) (-6832706147/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-414720869/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-284751483/10000000000) := imul_px (-414720869/10000000000) (-284751483/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (385768491/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3167293853/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-414720869/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-284751483/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp75 rp76 h1 h2
  have hx3r : (1536409285701048433/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (1536409285701048433/102400000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1278017/524288) (1293247/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2511/1024) (7615/524288) (by norm_num) hx3
  have hc3r : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-762279153/1000000000) := cos_encl2 _ (2511/1024) (isub (-1561677609/2000000000) (-762279153/1000000000) (imul_py (-771599673/1000000000) (-1543036569/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-18478263/2000000000) (18478263/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (809144383/1250000000) := sin_encl2 _ (2511/1024) (iadd (3124171363/5000000000) (809144383/1250000000) (imul_nn (6360413411/10000000000) (6361084379/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-22414137/2000000000) (22414137/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-762279153/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (809144383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-54450373/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4180115217/10000000000) := imul_px (-54450373/125000000) (-4180115217/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (171320391/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (56424211/156250000) := imul_nn (171320391/500000000) (56424211/156250000) hp3 hs3 (by norm_num)
  have hS3 : (-158735239/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-253205341/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3011686951/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3326398021/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp78 rp79 h1 h2
  have hx4r : (1938732664024862763/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (1938732664024862763/102400000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (87229/1048576) (125763/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (13/128) (19267/1048576) (by norm_num) hx4
  have hc4r : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (996709909/1000000000) := cos_encl2 _ (13/128) (isub (9928160729/10000000000) (996709909/1000000000) (imul_nn (155418597/156250000) (9948469611/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18629479/10000000000) (18629479/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196677471/10000000000) := sin_encl2 _ (13/128) (iadd (415455569/5000000000) (1196677471/10000000000) (imul_nn (1013708727/10000000000) (506939941/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-182797589/10000000000) (182797589/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (996709909/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1196677471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1162939429/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (954452971/2000000000) := imul_nn (1162939429/2500000000) (954452971/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (389316551/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (35810707/625000000) := imul_nn (389316551/10000000000) (35810707/625000000) hp4 hs4 (by norm_num)
  have hS4 : (845468951/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3759443491/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1700501751/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3899369333/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5r : (4501597841075568099/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (4501597841075568099/204800000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1641493/524288) (1663979/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (807/256) (11243/524288) (by norm_num) hx5
  have hc5r : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994817457/10000000000) := cos_encl2 _ (807/256) (isub (-2500431883/2500000000) (-9994817457/10000000000) (imul_py (-2499855519/2500000000) (-9997122913/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-144091/625000000) (144091/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53473321/5000000000) := sin_encl2 _ (807/256) (iadd (-321939707/10000000000) (53473321/5000000000) (imul_py (-107508893/10000000000) (-26871043/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107215407/5000000000) (107215407/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9994817457/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (53473321/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2658443/6250000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2072504491/5000000000) := imul_px (-2658443/6250000) (-2072504491/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-68456843/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (5685249/1250000000) := imul_px (-68456843/5000000000) (5685249/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-217908249/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-385565491/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (408011227/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (157794053/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp84 rp85 h1 h2
  have hx6r : (5011551235428257437/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (5011551235428257437/204800000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2946973/524288) (2971747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1445/256) (12387/524288) (by norm_num) hx6
  have hc6r : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8169828381/10000000000) := cos_encl2 _ (1445/256) (isub (1577181431/2000000000) (8169828381/10000000000) (imul_nn (1605349463/2000000000) (8028988221/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-880251/62500000) (880251/62500000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5769793983/10000000000) := sin_encl2 _ (1445/256) (iadd (-1537712191/2500000000) (-5769793983/10000000000) (imul_py (-2980576629/5000000000) (-5959489489/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-94847753/5000000000) (94847753/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8169828381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5769793983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1480028277/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3153699173/10000000000) := imul_nn (1480028277/5000000000) (3153699173/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-474867421/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1082875829/5000000000) := imul_px (-474867421/2000000000) (-1082875829/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1044211779/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1384066841/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (889752711/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1779099667/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp87 rp88 h1 h2
  have hx7r : (5442710686905098063/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (5442710686905098063/204800000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (756543/524288) (783553/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (47/32) (13505/524288) (by norm_num) hx7
  have hc7r : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1274940509/10000000000) := cos_encl2 _ (47/32) (isub (76210773/1000000000) (1274940509/10000000000) (imul_nn (50917757/500000000) (1018693099/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-25624741/1000000000) (25624741/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9974218159/10000000000) := sin_encl2 _ (47/32) (iadd (4959218671/5000000000) (9974218159/10000000000) (imul_nn (9944677597/10000000000) (621748619/625000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-5248051/2000000000) (5248051/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1274940509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9974218159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (65734477/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (113363109/2500000000) := imul_nn (65734477/2500000000) (113363109/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1711000343/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3547485933/10000000000) := imul_nn (1711000343/5000000000) (3547485933/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1175680733/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1610793059/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4311753397/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (832279/1562500) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp90 rp91 h1 h2
  have hx8r : (5816197992075886097/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (5816197992075886097/204800000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3425061/1048576) (3482843/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3373/1024) (28891/1048576) (by norm_num) hx8
  have hc8r : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7686407/7812500) := cos_encl2 _ (3373/1024) (isub (-9925982573/10000000000) (-7686407/7812500) (imul_py (-9884167649/10000000000) (-2470103971/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-10453731/2500000000) (10453731/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-622364479/5000000000) := sin_encl2 _ (3373/1024) (iadd (-1789974143/10000000000) (-622364479/5000000000) (imul_py (-1517639579/10000000000) (-758531761/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-68083641/2500000000) (68083641/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7686407/7812500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-622364479/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3288570523/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3155409877/10000000000) := imul_px (-3288570523/10000000000) (-3155409877/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-296517557/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-399206153/10000000000) := imul_px (-296517557/5000000000) (-399206153/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-937209057/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (66176241/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3718718283/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4927379447/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (1536409285701697337/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (1536409285701697337/51200000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5112069/1048576) (5172987/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2511/512) (30459/1048576) (by norm_num) hx9
  have hc9r : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2192468179/10000000000) := cos_encl2 _ (2511/512) (isub (202671169/1250000000) (2192468179/10000000000) (imul_nn (1906516423/10000000000) (476830277/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-285147071/10000000000) (285147071/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-487843799/500000000) := sin_encl2 _ (2511/512) (iadd (-9871825051/10000000000) (-487843799/500000000) (imul_py (-2454105313/2500000000) (-9812279779/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-55403799/10000000000) (55403799/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2192468179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-487843799/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (243781297/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (136465267/2000000000) := imul_nn (243781297/5000000000) (136465267/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1536124051/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-733498471/2500000000) := imul_px (-1536124051/5000000000) (-733498471/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-449646463/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (46781411/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (646470181/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1993385563/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp96 rp97 h1 h2
  have hx10r : (644033050510172867/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4032977790380633907/128000000000000000) := imul_nn (644033050510172867/20480000000000000) (4032977790380633907/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (32501/1048576) (96523/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (63/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999925187/5000000000) := cos_encl2 _ (63/1024) (isub (311176851/312500000) (4999925187/5000000000) (imul_nn (9976429303/10000000000) (9981080303/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-18770071/10000000000) (18770071/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (919549429/10000000000) := sin_encl2 _ (63/1024) (iadd (38732089/1250000000) (919549429/10000000000) (imul_nn (76819977/1250000000) (24593853/400000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2380493/78125000) (2380493/78125000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4999925187/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (919549429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (353339371/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (294268437/1000000000) := imul_nn (353339371/1250000000) (294268437/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (8796009/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (270598423/10000000000) := imul_nn (8796009/1000000000) (270598423/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (475413701/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1845593473/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (734430271/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1131991993/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp99 rp100 h1 h2
  have hx11r : (3353456539007211449/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8399827140615818289/256000000000000000) := imul_nn (3353456539007211449/102400000000000000) (8399827140615818289/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1397343/1048576) (1463713/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1397/1024) (33185/1048576) (by norm_num) hx11
  have hc11r : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2360482803/10000000000) := cos_encl2 _ (1397/1024) (isub (173995457/1000000000) (2360482803/10000000000) (imul_nn (409941039/2000000000) (1025366089/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-495601/16000000) (495601/16000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852367271/10000000000) := sin_encl2 _ (1397/1024) (iadd (9717663983/10000000000) (9852367271/10000000000) (imul_nn (1222820613/1250000000) (195749327/200000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-64900921/10000000000) (64900921/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2360482803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9852367271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (29302591/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (660330267/10000000000) := imul_nn (29302591/625000000) (660330267/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (523696861/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (137806899/500000000) := imul_nn (523696861/2000000000) (137806899/500000000) hp11 hs11 (by norm_num)
  have hS11 : (2845909961/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4351517213/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (209557161/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2510060983/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp102 rp103 h1 h2
  have hx12r : (6950283899454415211/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8704627994210492179/256000000000000000) := imul_nn (6950283899454415211/204800000000000000) (8704627994210492179/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2643343/1048576) (2712177/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2615/1024) (34417/1048576) (by norm_num) hx12
  have hc12r : (-8503207507/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1626931417/2000000000) := cos_encl2 _ (2615/1024) (isub (-8503207507/10000000000) (-1626931417/2000000000) (imul_py (-4160586723/5000000000) (-4158345573/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-182034061/10000000000) (182034061/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5269886037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5819118701/10000000000) := sin_encl2 _ (2615/1024) (iadd (5269886037/10000000000) (5819118701/10000000000) (imul_nn (277150433/500000000) (2772998039/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-273122623/10000000000) (273122623/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8503207507/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1626931417/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5269886037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5819118701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-90850633/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1045037121/5000000000) := imul_px (-90850633/400000000) (-1045037121/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (677007829/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (31086541/200000000) := imul_nn (677007829/5000000000) (31086541/200000000) hp12 hs12 (by norm_num)
  have hS12 : (71830517/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2261442971/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2353465117/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (821806127/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp105 rp106 h1 h2
  have hx13r : (7174163352817295403/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (898501759919089229/25600000000000000) := imul_nn (7174163352817295403/204800000000000000) (898501759919089229/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3789651/1048576) (3860653/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7471/2048) (35501/1048576) (by norm_num) hx13
  have hc13r : (-8909375077/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8575959883/10000000000) := cos_encl2 _ (7471/2048) (isub (-8909375077/10000000000) (-8575959883/10000000000) (imul_py (-8745173531/10000000000) (-8740161429/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-82100773/5000000000) (82100773/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-5146022283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22755413/50000000) := sin_encl2 _ (7471/2048) (iadd (-5146022283/10000000000) (-22755413/50000000) (imul_py (-242497113/500000000) (-4847162623/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-296080023/10000000000) (296080023/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8909375077/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8575959883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-5146022283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-22755413/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-35635689/156250000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-527271999/2500000000) := imul_px (-35635689/156250000) (-527271999/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-329328687/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1119248901/10000000000) := imul_px (-329328687/2500000000) (-1119248901/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-42650999/250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (6094199/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1694807743/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1091040023/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp129 rp130 h1 h2
  have hx14r : (92268041886640663/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1155577228205672557/32000000000000000) := imul_nn (92268041886640663/2560000000000000) (1155577228205672557/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4850999/1048576) (4924105/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (4773/1024) (36553/1048576) (by norm_num) hx14
  have hc14r : (-430238017/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163887221/10000000000) := cos_encl2 _ (4773/1024) (isub (-430238017/5000000000) (-163887221/10000000000) (imul_py (-128084319/2500000000) (-512025979/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-174069379/5000000000) (174069379/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2501181701/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9962939/10000000) := sin_encl2 _ (4773/1024) (iadd (-2501181701/2500000000) (-9962939/10000000) (imul_py (-4993433451/5000000000) (-4990399451/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-8929951/5000000000) (8929951/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-430238017/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-163887221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2501181701/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962939/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-211767109/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-38704013/10000000000) := imul_px (-211767109/10000000000) (-38704013/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2462209269/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2352872419/10000000000) := imul_px (-2462209269/10000000000) (-2352872419/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1917807069/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (56825481/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (927406217/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (193895481/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-53273889/10000000000) (28092877/312500000) hM hS14 (by norm_num)
  have e2 := imul_nn (12665796821/10000000000) (165824187/39062500) hT hI14 (by norm_num)
  have e3 := icmul (-1482369763/5000000000) (-270928091/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (4823891703/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (21404053877/5000000000) := iadd (4823891703/5000000000) (21404053877/5000000000) (iadd (3153130733/2500000000) (1354686373/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3280311603/1250000000) (777576797/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-363554027/2500000000) (-210115471/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (-17235464883/5000000000) (-16470106933/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (444871999/625000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (9370074867/2500000000) := isub (444871999/625000000) (9370074867/2500000000) (isub (-12911130941/5000000000) (1504684851/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (3507551/2000000000) (99265833/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-6738374273/2000000000) (-16066855849/5000000000) hT hi14 (by norm_num)
  have hY := iadd (-3367433361/1000000000) (-6406889173/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-289773509/1000000000) (-264294737/5000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (533072657/5000000000) (230832119/2000000000) hM hi14 (by norm_num)
  have hYI := isub (-810379137/2000000000) (-398683697/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-937485427857/5000000000) (-466901400089/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (8535766601/10000000000) (12828369141/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (7228383143/10000000000) (19852857879/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-3158612941/10000000000) (-2008356981/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (2034885101/5000000000) (37697358777/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-54332533/2000000000) (-16518421/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (54927971333/1250000000) (92331412401/2000000000) hw hi14 (by norm_num)
  have hZI := isub (-46192872467/1000000000) (-219728403753/5000000000) g3 g4 (by norm_num)
  have hPR2 : (642230779/250000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (149674159/25000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1033148727/2000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (36890432981/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (642230779/250000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1033148727/2000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (17/32) (35/64) (3503/256) (2064475/8388608) (642230779/250000000) (1033148727/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (13985/1024) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13985/1024) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (969366332011781079/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (969366332011781079/102400000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (417229/131072) (419635/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3269/1024) (1203/131072) (by norm_num) hx2
  have hc2r : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9982024321/10000000000) := cos_encl2 _ (3269/1024) (isub (-9991764171/10000000000) (-9982024321/10000000000) (imul_py (-2496776143/2500000000) (-124833549/125000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4659599/10000000000) (4659599/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207999303/5000000000) := sin_encl2 _ (3269/1024) (iadd (-599346511/10000000000) (-207999303/5000000000) (imul_py (-507683251/10000000000) (-253830933/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-4583163/500000000) (4583163/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9982024321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-207999303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-106865251/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-844888021/1250000000) := imul_px (-106865251/156250000) (-844888021/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-51281687/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-281684137/10000000000) := imul_px (-51281687/1250000000) (-281684137/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (49384749/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (405111979/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-51281687/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-281684137/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp109 rp110 h1 h2
  have hx3r : (1536409285701048433/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (1536409285701048433/102400000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1278017/524288) (1293247/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2511/1024) (7615/524288) (by norm_num) hx3
  have hc3r : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-762279153/1000000000) := cos_encl2 _ (2511/1024) (isub (-1561677609/2000000000) (-762279153/1000000000) (imul_py (-771599673/1000000000) (-1543036569/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-18478263/2000000000) (18478263/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (809144383/1250000000) := sin_encl2 _ (2511/1024) (iadd (3124171363/5000000000) (809144383/1250000000) (imul_nn (6360413411/10000000000) (6361084379/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-22414137/2000000000) (22414137/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-762279153/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (809144383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1070473307/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2054486251/5000000000) := imul_px (-1070473307/2500000000) (-2054486251/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (842023173/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5546391/15625000) := imul_nn (842023173/2500000000) (5546391/15625000) hp3 hs3 (by norm_num)
  have hS3 : (-280317323/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-86807667/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (739459799/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3268006103/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp111 rp112 h1 h2
  have hx4r : (1938732664024862763/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (1938732664024862763/102400000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (87229/1048576) (125763/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (13/128) (19267/1048576) (by norm_num) hx4
  have hc4r : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (996709909/1000000000) := cos_encl2 _ (13/128) (isub (9928160729/10000000000) (996709909/1000000000) (imul_nn (155418597/156250000) (9948469611/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18629479/10000000000) (18629479/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196677471/10000000000) := sin_encl2 _ (13/128) (iadd (415455569/5000000000) (1196677471/10000000000) (imul_nn (1013708727/10000000000) (506939941/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-182797589/10000000000) (182797589/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (996709909/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1196677471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4552080313/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (934000987/2000000000) := imul_nn (4552080313/10000000000) (934000987/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (76194863/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (560693703/10000000000) := imul_nn (76194863/2000000000) (560693703/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3430811021/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (760385653/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3338813511/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1914349903/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp113 rp114 h1 h2
  have hx5r : (4501597841075568099/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (4501597841075568099/204800000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1641493/524288) (1663979/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (807/256) (11243/524288) (by norm_num) hx5
  have hc5r : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994817457/10000000000) := cos_encl2 _ (807/256) (isub (-2500431883/2500000000) (-9994817457/10000000000) (imul_py (-2499855519/2500000000) (-9997122913/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-144091/625000000) (144091/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53473321/5000000000) := sin_encl2 _ (807/256) (iadd (-321939707/10000000000) (53473321/5000000000) (imul_py (-107508893/10000000000) (-26871043/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107215407/5000000000) (107215407/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9994817457/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (53473321/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4147877681/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4042072087/10000000000) := imul_px (-4147877681/10000000000) (-4042072087/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-33378397/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (44352497/10000000000) := imul_px (-33378397/2500000000) (44352497/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-35853333/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-120071911/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3205299923/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3873052303/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp115 rp116 h1 h2
  have hx6r : (5011551235428257437/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (5011551235428257437/204800000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2946973/524288) (2971747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1445/256) (12387/524288) (by norm_num) hx6
  have hc6r : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8169828381/10000000000) := cos_encl2 _ (1445/256) (isub (1577181431/2000000000) (8169828381/10000000000) (imul_nn (1605349463/2000000000) (8028988221/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-880251/62500000) (880251/62500000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5769793983/10000000000) := sin_encl2 _ (1445/256) (iadd (-1537712191/2500000000) (-5769793983/10000000000) (imul_py (-2980576629/5000000000) (-5959489489/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-94847753/5000000000) (94847753/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8169828381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5769793983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (575667101/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (12266527/40000000) := imul_nn (575667101/2000000000) (12266527/40000000) hp6 hc6 (by norm_num)
  have hi6 : (-2308786333/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1052979863/5000000000) := imul_px (-2308786333/10000000000) (-1052979863/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (432253769/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (353310991/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (89651359/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1767092577/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp117 rp118 h1 h2
  have hx7r : (5442710686905098063/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (5442710686905098063/204800000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (756543/524288) (783553/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (47/32) (13505/524288) (by norm_num) hx7
  have hc7r : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1274940509/10000000000) := cos_encl2 _ (47/32) (isub (76210773/1000000000) (1274940509/10000000000) (imul_nn (50917757/500000000) (1018693099/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-25624741/1000000000) (25624741/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9974218159/10000000000) := sin_encl2 _ (47/32) (iadd (4959218671/5000000000) (9974218159/10000000000) (imul_nn (9944677597/10000000000) (621748619/625000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-5248051/2000000000) (5248051/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1274940509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9974218159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (255063639/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (439872827/10000000000) := imul_nn (255063639/10000000000) (439872827/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1659760571/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (860312207/2500000000) := imul_nn (1659760571/5000000000) (860312207/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (604083121/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (653272151/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1054008683/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1041668281/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp119 rp120 h1 h2
  have hx8r : (5816197992075886097/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (5816197992075886097/204800000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3425061/1048576) (3482843/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3373/1024) (28891/1048576) (by norm_num) hx8
  have hc8r : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7686407/7812500) := cos_encl2 _ (3373/1024) (isub (-9925982573/10000000000) (-7686407/7812500) (imul_py (-9884167649/10000000000) (-2470103971/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-10453731/2500000000) (10453731/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-622364479/5000000000) := sin_encl2 _ (3373/1024) (iadd (-1789974143/10000000000) (-622364479/5000000000) (imul_py (-1517639579/10000000000) (-758531761/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-68083641/2500000000) (68083641/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7686407/7812500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-622364479/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1591718817/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1527267291/5000000000) := imul_px (-1591718817/5000000000) (-1527267291/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-57407627/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-96610983/2500000000) := imul_px (-57407627/1000000000) (-96610983/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-15342103/200000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (211826173/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1820979231/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4821897473/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp121 rp122 h1 h2
  have hx9r : (1536409285701697337/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (1536409285701697337/51200000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5112069/1048576) (5172987/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2511/512) (30459/1048576) (by norm_num) hx9
  have hc9r : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2192468179/10000000000) := cos_encl2 _ (2511/512) (isub (202671169/1250000000) (2192468179/10000000000) (imul_nn (1906516423/10000000000) (476830277/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-285147071/10000000000) (285147071/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-487843799/500000000) := sin_encl2 _ (2511/512) (iadd (-9871825051/10000000000) (-487843799/500000000) (imul_py (-2454105313/2500000000) (-9812279779/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-55403799/10000000000) (55403799/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2192468179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-487843799/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (117776949/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (659298593/10000000000) := imul_nn (117776949/2500000000) (659298593/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1484281603/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2834974237/10000000000) := imul_px (-1484281603/5000000000) (-2834974237/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-147998677/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (435562383/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (84174407/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (496730809/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp123 rp124 h1 h2
  have hx10r : (644033050510172867/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4032977790380633907/128000000000000000) := imul_nn (644033050510172867/20480000000000000) (4032977790380633907/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (32501/1048576) (96523/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (63/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999925187/5000000000) := cos_encl2 _ (63/1024) (isub (311176851/312500000) (4999925187/5000000000) (imul_nn (9976429303/10000000000) (9981080303/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-18770071/10000000000) (18770071/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (919549429/10000000000) := sin_encl2 _ (63/1024) (iadd (38732089/1250000000) (919549429/10000000000) (imul_nn (76819977/1250000000) (24593853/400000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2380493/78125000) (2380493/78125000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4999925187/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (919549429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2726823311/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1419347447/5000000000) := imul_nn (2726823311/10000000000) (1419347447/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (84851719/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (261035933/10000000000) := imul_nn (84851719/10000000000) (261035933/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2430825957/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (185490983/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30329879/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2247959169/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp125 rp126 h1 h2
  have hx11r : (3353456539007211449/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8399827140615818289/256000000000000000) := imul_nn (3353456539007211449/102400000000000000) (8399827140615818289/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1397343/1048576) (1463713/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1397/1024) (33185/1048576) (by norm_num) hx11
  have hc11r : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2360482803/10000000000) := cos_encl2 _ (1397/1024) (isub (173995457/1000000000) (2360482803/10000000000) (imul_nn (409941039/2000000000) (1025366089/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-495601/16000000) (495601/16000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852367271/10000000000) := sin_encl2 _ (1397/1024) (iadd (9717663983/10000000000) (9852367271/10000000000) (imul_nn (1222820613/1250000000) (195749327/200000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-64900921/10000000000) (64900921/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2360482803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9852367271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (90320079/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (159011827/2500000000) := imul_nn (90320079/2000000000) (159011827/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2522192803/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (20740499/78125000) := imul_nn (2522192803/10000000000) (20740499/78125000) hp11 hs11 (by norm_num)
  have hS11 : (180151647/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (543233371/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1640219889/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4902743041/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp127 rp128 h1 h2
  have hx12r : (6950283899454415211/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8704627994210492179/256000000000000000) := imul_nn (6950283899454415211/204800000000000000) (8704627994210492179/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2643343/1048576) (2712177/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2615/1024) (34417/1048576) (by norm_num) hx12
  have hc12r : (-8503207507/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1626931417/2000000000) := cos_encl2 _ (2615/1024) (isub (-8503207507/10000000000) (-1626931417/2000000000) (imul_py (-4160586723/5000000000) (-4158345573/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-182034061/10000000000) (182034061/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5269886037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5819118701/10000000000) := sin_encl2 _ (2615/1024) (iadd (5269886037/10000000000) (5819118701/10000000000) (imul_nn (277150433/500000000) (2772998039/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-273122623/10000000000) (273122623/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8503207507/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1626931417/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5269886037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5819118701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-273096263/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-80419163/400000000) := imul_px (-273096263/1250000000) (-80419163/400000000) hp12 hc12 (by norm_num)
  have hi12 : (325612853/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (747567113/5000000000) := imul_nn (325612853/2500000000) (747567113/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (87207031/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2335387893/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (458289119/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6397877267/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp131 rp132 h1 h2
  have hx13r : (7174163352817295403/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (898501759919089229/25600000000000000) := imul_nn (7174163352817295403/204800000000000000) (898501759919089229/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3789651/1048576) (3860653/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7471/2048) (35501/1048576) (by norm_num) hx13
  have hc13r : (-8909375077/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8575959883/10000000000) := cos_encl2 _ (7471/2048) (isub (-8909375077/10000000000) (-8575959883/10000000000) (imul_py (-8745173531/10000000000) (-8740161429/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-82100773/5000000000) (82100773/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-5146022283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22755413/50000000) := sin_encl2 _ (7471/2048) (iadd (-5146022283/10000000000) (-22755413/50000000) (imul_py (-242497113/500000000) (-4847162623/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-296080023/10000000000) (296080023/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8909375077/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8575959883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-5146022283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-22755413/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-438217507/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-202623293/1000000000) := imul_px (-438217507/2000000000) (-202623293/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-158195513/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-21505589/200000000) := imul_px (-158195513/1250000000) (-21505589/200000000) hp13 hs13 (by norm_num)
  have hS13 : (-1493431287/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (309154963/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1658663543/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (5322597817/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-140085843/10000000000) (169177763/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (9061097519/2000000000) (72832266223/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-5696827591/2000000000) (-2634102809/1000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (16681263797/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (9433589837/2000000000) := iadd (16681263797/10000000000) (9433589837/2000000000) (iadd (5645675219/1250000000) (2940359091/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-817420281/400000000) (105758773/250000000) hT hS13 (by norm_num)
  have f2 := imul_py (-301475267/1250000000) (-7256653/50000000) hM hI13 (by norm_num)
  have f3 := icmul (-2056541669/1250000000) (-279572657/200000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-200221743/400000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2886810801/1250000000) := isub (-200221743/400000000) (2886810801/1250000000) (isub (-759367057/400000000) (207567283/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (443238453/5000000000) (49641827/500000000) hM hr13 (by norm_num)
  have u2 := imul_px (-2164683133/1250000000) (-7342667533/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-8215494079/5000000000) (-6846249263/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-299819517/100000000) (-27672722193/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (470434759/10000000000) (114691747/2000000000) hM hi13 (by norm_num)
  have hYI := isub (-6111082087/2000000000) (-3517894619/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-468739051819/2500000000) (-1867590951919/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6401824951/5000000000) (4276123047/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (189208714327/5000000000) (102704829361/2500000000) hw hr13 (by norm_num)
  have g2 := imul_px (-1082341567/5000000000) (-688375081/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (4703159319/125000000) (204721283641/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3747743963/10000000000) (-518863541/2000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (5020455429/250000000) (237287727251/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-120517735607/5000000000) (-40682506973/2000000000) g3 g4 (by norm_num)
  have hPR2 : (25939389633/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (29004037553/5000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3760467863/5000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (37068265121/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (25939389633/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3760467863/5000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (35/64) (9/16) (3503/256) (2063015/8388608) (25939389633/10000000000) (3760467863/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (869/64) ≤ t) (h4 : t ≤ (13931/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (869/64) ≤ t ∧ t ≤ (13931/1024) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp134 rp135 h1 h2
  have hx2r : (301172449952891583/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4828116686196489227/512000000000000000) := imul_nn (301172449952891583/32000000000000000) (4828116686196489227/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (820105/262144) (824951/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3213/1024) (2423/262144) (by norm_num) hx2
  have hc2r : (-2000056857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999568329/5000000000) := cos_encl2 _ (3213/1024) (isub (-2000056857/2000000000) (-4999568329/5000000000) (imul_py (-4999962027/5000000000) (-9999496889/10000000000) pt133.1 hd2.1 (by norm_num)) (imul_px (-360231/10000000000) (360231/10000000000) pt133.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-26728883/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (65701363/5000000000) := sin_encl2 _ (3213/1024) (iadd (-26728883/5000000000) (65701363/5000000000) (imul_nn (38971647/10000000000) (38973313/10000000000) pt133.2 hd2.1 (by norm_num)) (imul_nx (-92429413/10000000000) (92429413/10000000000) pt133.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2000056857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4999568329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-26728883/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (65701363/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-270858859/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-103525149/156250000) := imul_px (-270858859/400000000) (-103525149/156250000) hp2 hc2 (by norm_num)
  have hi2 : (-7239549/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (22244113/2500000000) := imul_px (-7239549/2000000000) (22244113/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (129141141/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (52724851/156250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-7239549/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (22244113/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp137 rp138 h1 h2
  have hx3r : (477347039425888841/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15304767793447825069/1024000000000000000) := imul_nn (477347039425888841/32000000000000000) (15304767793447825069/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2464911/1048576) (2495345/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1211/512) (15217/1048576) (by norm_num) hx3
  have hc3r : (-7236383621/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3516132207/5000000000) := cos_encl2 _ (1211/512) (isub (-7236383621/10000000000) (-3516132207/5000000000) (imul_py (-356734983/500000000) (-57071587/80000000) pt136.1 hd3.1 (by norm_num)) (imul_px (-101683961/10000000000) (101683961/10000000000) pt136.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (862822637/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7110397329/10000000000) := sin_encl2 _ (1211/512) (iadd (862822637/1250000000) (7110397329/10000000000) (imul_nn (7006120301/10000000000) (1751714531/2500000000) pt136.2 hd3.1 (by norm_num)) (imul_nx (-20707841/2000000000) (20707841/2000000000) pt136.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7236383621/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3516132207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (862822637/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7110397329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-975171551/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3662725179/10000000000) := imul_px (-975171551/2500000000) (-3662725179/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3595180171/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3832774797/10000000000) := imul_nn (3595180171/10000000000) (3832774797/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-672157679/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-57666943/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1779491213/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3921751249/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp140 rp141 h1 h2
  have hx4r : (602344899906187251/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (965623337238679309/51200000000000000) := imul_nn (602344899906187251/32000000000000000) (965623337238679309/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6560841/1048576) (6599607/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3213/512) (19383/1048576) (by norm_num) hx4
  have hc4r : (499827347/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000227411/2000000000) := cos_encl2 _ (3213/512) (isub (499827347/500000000) (2000227411/2000000000) (imul_nn (4998993889/5000000000) (9999696217/10000000000) pt139.1 hd4.1 (by norm_num)) (imul_nx (-720419/5000000000) (720419/5000000000) pt139.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-262791111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (106912363/10000000000) := sin_encl2 _ (3213/512) (iadd (-262791111/10000000000) (106912363/10000000000) (imul_py (-77946033/10000000000) (-15586543/2000000000) pt139.2 hd4.1 (by norm_num)) (imul_px (-92422539/5000000000) (92422539/5000000000) pt139.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (499827347/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2000227411/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-262791111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (106912363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4389112823/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4585543077/10000000000) := imul_nn (4389112823/10000000000) (4585543077/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-15061287/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (49019551/10000000000) := imul_px (-15061287/1250000000) (49019551/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (464619393/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2148604181/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (343849213/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (9926927/25000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp143 rp144 h1 h2
  have hx5r : (1398601545904422123/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2242107955813184569/102400000000000000) := imul_nn (1398601545904422123/64000000000000000) (2242107955813184569/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3149493/1048576) (3194187/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6195/2048) (22347/1048576) (by norm_num) hx5
  have hc5r : (-9956806439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4952463103/5000000000) := cos_encl2 _ (6195/2048) (isub (-9956806439/10000000000) (-4952463103/5000000000) (imul_py (-9931994079/10000000000) (-4964869283/5000000000) pt142.1 hd5.1 (by norm_num)) (imul_px (-620309/250000000) (620309/250000000) pt142.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (476162007/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1375924961/10000000000) := sin_encl2 _ (6195/2048) (iadd (476162007/5000000000) (1375924961/10000000000) (imul_nn (36374759/312500000) (1164256687/10000000000) pt142.2 hd5.1 (by norm_num)) (imul_nx (-105834137/5000000000) (105834137/5000000000) pt142.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9956806439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4952463103/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (476162007/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1375924961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2013351381/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-59519277/156250000) := imul_px (-2013351381/5000000000) (-59519277/156250000) hp5 hc5 (by norm_num)
  have hi5 : (732489/20000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (27822379/500000000) := imul_nn (732489/20000000) (27822379/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-154873809/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (243987317/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (380473663/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (226360919/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp146 rp147 h1 h2
  have hx6r : (1557038978758368149/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4992200233165686559/204800000000000000) := imul_nn (1557038978758368149/64000000000000000) (4992200233165686559/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1436333/262144) (1448787/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5635/1024) (6227/262144) (by norm_num) hx6
  have hc6r : (3469115621/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3637219213/5000000000) := cos_encl2 _ (5635/1024) (isub (3469115621/5000000000) (3637219213/5000000000) (imul_nn (88816653/125000000) (1776834357/2500000000) pt145.1 hd6.1 (by norm_num)) (imul_nx (-83550499/5000000000) (83550499/5000000000) pt145.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-56276873/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3431898991/5000000000) := sin_encl2 _ (5635/1024) (iadd (-56276873/78125000) (-3431898991/5000000000) (imul_py (-3517305599/5000000000) (-219769579/312500000) pt145.2 hd6.1 (by norm_num)) (imul_px (-84414273/5000000000) (84414273/5000000000) pt145.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3469115621/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3637219213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-56276873/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3431898991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (299316961/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (531030637/2000000000) := imul_nn (299316961/1250000000) (531030637/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2629238831/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1184423569/5000000000) := imul_px (-2629238831/10000000000) (-1184423569/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (208478807/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3143127819/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1175497799/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1079185621/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp149 rp150 h1 h2
  have hx7r : (1690995919528255351/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6777118571625494481/256000000000000000) := imul_nn (1690995919528255351/64000000000000000) (6777118571625494481/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (337921/262144) (351487/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2693/2048) (6783/262144) (by norm_num) hx7
  have hc7r : (455910171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2781053789/10000000000) := cos_encl2 _ (2693/2048) (isub (455910171/2000000000) (2781053789/10000000000) (imul_nn (316234841/1250000000) (632681479/2500000000) pt148.1 hd7.1 (by norm_num)) (imul_px (-250327873/10000000000) (250327873/10000000000) pt148.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9605751529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9739955689/10000000000) := sin_encl2 _ (2693/2048) (iadd (9605751529/10000000000) (9739955689/10000000000) (imul_nn (4835617147/5000000000) (2418618231/2500000000) pt148.2 hd7.1 (by norm_num)) (imul_px (-13096553/2000000000) (13096553/2000000000) pt148.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (455910171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2781053789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9605751529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9739955689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (358956769/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (232692277/2500000000) := imul_nn (358956769/5000000000) (232692277/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3781501/12500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3259789473/10000000000) := imul_nn (3781501/12500000) (3259789473/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (350337701/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4073896927/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4200698599/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1083632143/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp152 rp153 h1 h2
  have hx8r : (1807034699718964969/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28968700117154207837/1024000000000000000) := imul_nn (1807034699718964969/64000000000000000) (28968700117154207837/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1626225/524288) (1655183/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6409/2048) (14479/524288) (by norm_num) hx8
  have hc8r : (-10002624651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4996037177/5000000000) := cos_encl2 _ (6409/2048) (isub (-10002624651/10000000000) (-4996037177/5000000000) (imul_py (-9999256039/10000000000) (-4997721483/5000000000) pt151.1 hd8.1 (by norm_num)) (imul_px (-842153/2500000000) (842153/2500000000) pt151.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7710639/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (199061331/5000000000) := sin_encl2 _ (6409/2048) (iadd (-7710639/500000000) (199061331/5000000000) (imul_nn (121931683/10000000000) (121978199/10000000000) pt151.2 hd8.1 (by norm_num)) (imul_nx (-276144463/10000000000) (276144463/10000000000) pt151.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10002624651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4996037177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7710639/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (199061331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-776365267/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2907004643/10000000000) := imul_px (-776365267/2500000000) (-2907004643/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-47877613/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (61801501/5000000000) := imul_px (-47877613/10000000000) (61801501/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-15137973/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (291723071/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2076410493/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5541763717/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp155 rp156 h1 h2
  have hx9r : (477347039426090449/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30609535586883293341/1024000000000000000) := imul_nn (477347039426090449/16000000000000000) (30609535586883293341/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4929823/1048576) (4990689/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1211/256) (30433/1048576) (by norm_num) hx9
  have hc9r : (-13684071/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (235486059/5000000000) := cos_encl2 _ (1211/256) (isub (-13684071/1250000000) (235486059/5000000000) (imul_nn (180711703/10000000000) (180787847/10000000000) pt154.1 hd9.1 (by norm_num)) (imul_nx (-290184271/10000000000) (290184271/10000000000) pt154.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2500903173/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988907583/10000000000) := sin_encl2 _ (1211/256) (iadd (-2500903173/2500000000) (-9988907583/10000000000) (imul_py (-1999673131/2000000000) (-499707731/500000000) pt154.2 hd9.1 (by norm_num)) (imul_px (-5247037/10000000000) (5247037/10000000000) pt154.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-13684071/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (235486059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2500903173/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9988907583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-15904283/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (136846589/10000000000) := imul_px (-15904283/5000000000) (136846589/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-726667363/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-677448433/2500000000) := imul_px (-726667363/2500000000) (-677448433/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-167284013/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1303738873/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (623075767/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (566393997/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp158 rp159 h1 h2
  have hx10r : (200094644581101259/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16038656465256240639/512000000000000000) := imul_nn (200094644581101259/6400000000000000) (16038656465256240639/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (3214957/524288) (3246995/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (12621/2048) (16019/524288) (by norm_num) hx10
  have hc10r : (9885992469/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964136057/10000000000) := cos_encl2 _ (12621/2048) (isub (9885992469/10000000000) (9964136057/10000000000) (imul_nn (9922747371/10000000000) (1985476231/2000000000) pt157.1 hd10.1 (by norm_num)) (imul_nx (-18377451/5000000000) (18377451/5000000000) pt157.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1506275511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-449537609/5000000000) := sin_encl2 _ (12621/2048) (iadd (-1506275511/10000000000) (-449537609/5000000000) (imul_py (-300739029/2500000000) (-1202394613/10000000000) pt157.2 hd10.1 (by norm_num)) (imul_px (-60663879/2000000000) (60663879/2000000000) pt157.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9885992469/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9964136057/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1506275511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-449537609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1259621387/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1364299953/5000000000) := imul_nn (1259621387/5000000000) (1364299953/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-103120411/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-229110911/10000000000) := imul_px (-103120411/2500000000) (-229110911/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (546168687/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4032338779/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (83366989/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1301429537/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp161 rp162 h1 h2
  have hx11r : (1041885496030485073/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33405079045366532853/1024000000000000000) := imul_nn (1041885496030485073/32000000000000000) (33405079045366532853/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1198513/1048576) (1265231/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1203/1024) (33359/1048576) (by norm_num) hx11
  have hc11r : (3561763733/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1037687471/2500000000) := cos_encl2 _ (1203/1024) (isub (3561763733/10000000000) (1037687471/2500000000) (imul_nn (154211233/400000000) (482154099/1250000000) pt160.1 hd11.1 (by norm_num)) (imul_px (-73379273/2500000000) (73379273/2500000000) pt160.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (909876373/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4674428871/5000000000) := sin_encl2 _ (1203/1024) (iadd (909876373/1000000000) (4674428871/5000000000) (imul_nn (368859051/400000000) (9226145197/10000000000) pt160.2 hd11.1 (by norm_num)) (imul_px (-24542509/2000000000) (24542509/2000000000) pt160.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (3561763733/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1037687471/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (909876373/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4674428871/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (428852529/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (1077316887/10000000000) := imul_nn (428852529/5000000000) (1077316887/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (43821299/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2426472951/10000000000) := imul_nn (43821299/200000000) (2426472951/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1521189903/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2554827833/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (75618371/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (201173281/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1117737177/5000000000) (-308991699/2500000000) hM hS11 (by norm_num)
  have e2 := imul_nn (41070227749/10000000000) (68421508243/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (4717377819/5000000000) (11850485757/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (48269509033/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (19759006801/2500000000) := iadd (48269509033/10000000000) (19759006801/2500000000) (iadd (7766950679/2000000000) (67185541447/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (41309813303/10000000000) (69514270589/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-2200332761/10000000000) (-19199977/156250000) hM hI11 (by norm_num)
  have f3 := icmul (482034289/200000000) (26691202461/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (1584740937/1000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (476128889/100000000) := isub (1584740937/1000000000) (476128889/100000000) (isub (42538611831/10000000000) (1434292067/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-471326139/10000000000) (-348442679/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (14875276887/5000000000) (16505466153/5000000000) hT hi11 (by norm_num)
  have hY := iadd (5855845527/2000000000) (32662489627/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1164602649/1000000000) (14656349173/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-1061581917/10000000000) (-178024027/2000000000) hM hi11 (by norm_num)
  have hYI := isub (100289173/80000000) (1571793109/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-231677466631/1250000000) (-922969970703/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (869/512) (6377105713/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-12479502357/625000000) (-3166544049/200000000) hw hr11 (by norm_num)
  have g2 := imul_nn (3718819221/10000000000) (386846863/625000000) hwi hi11 (by norm_num)
  have hZ := iadd (-195953218491/10000000000) (-76068826321/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1455753311/10000000000) (274806547/1000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-44972728491/1000000000) (-404457430541/10000000000) hw hi11 (by norm_num)
  have hZI := isub (101478295963/2500000000) (22623767519/500000000) g3 g4 (by norm_num)
  have hPR2 : (30453770139/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (63243855413/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5531771851/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (2798291197/625000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30453770139/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5531771851/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (9/16) (19/32) (13931/1024) (4354485/16777216) (30453770139/10000000000) (5531771851/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (13931/1024) ≤ t) (h4 : t ≤ (6979/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13931/1024) ≤ t ∧ t ≤ (6979/512) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp134 rp135 h1 h2
  have hx2r : (4828116686183812017/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2418737086567030243/256000000000000000) := imul_nn (4828116686183812017/512000000000000000) (2418737086567030243/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (103105/32768) (103711/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (6463/2048) (303/32768) (by norm_num) hx2
  have hc2r : (-200006127/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998629291/5000000000) := cos_encl2 _ (6463/2048) (isub (-200006127/200000000) (-4998629291/5000000000) (imul_py (-1999799241/2000000000) (-9998568727/10000000000) pt163.1 hd2.1 (by norm_num)) (imul_nx (-262029/2000000000) (262029/2000000000) pt163.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-234144891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6152609/1250000000) := sin_encl2 _ (6463/2048) (iadd (-234144891/10000000000) (-6152609/1250000000) (imul_py (-141685911/10000000000) (-35419963/2500000000) pt163.2 hd2.1 (by norm_num)) (imul_nx (-4622949/500000000) (4622949/500000000) pt163.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-200006127/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998629291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-234144891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6152609/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-423217901/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6624365089/10000000000) := imul_px (-423217901/625000000) (-6624365089/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-79273019/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-32614643/10000000000) := imul_px (-79273019/5000000000) (-32614643/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (201782099/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3375634911/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-79273019/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-32614643/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp137 rp138 h1 h2
  have hx3r : (7652383896711228359/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7667215162620944021/512000000000000000) := imul_nn (7652383896711228359/512000000000000000) (7667215162620944021/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2495007/1048576) (2525665/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4903/2048) (15329/1048576) (by norm_num) hx3
  have hc3r : (-3716477259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7233399857/10000000000) := cos_encl2 _ (4903/2048) (isub (-3716477259/5000000000) (-7233399857/10000000000) (imul_py (-1466713801/2000000000) (-733278537/1000000000) pt164.1 hd3.1 (by norm_num)) (imul_px (-99385513/10000000000) (99385513/10000000000) pt164.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6690503499/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6905646991/10000000000) := sin_encl2 _ (4903/2048) (iadd (6690503499/10000000000) (6905646991/10000000000) (imul_nn (3398856009/5000000000) (849804809/1250000000) pt164.2 hd3.1 (by norm_num)) (imul_nx (-107208519/10000000000) (107208519/10000000000) pt164.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3716477259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7233399857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6690503499/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6905646991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-20033227/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-941871431/2500000000) := imul_px (-20033227/50000000) (-941871431/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (871180113/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (930601643/2500000000) := imul_nn (871180113/2500000000) (930601643/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-97266477/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-391850813/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1663087207/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3689791929/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp140 rp141 h1 h2
  have hx4r : (9656233372374101949/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (483747417313096181/25600000000000000) := imul_nn (9656233372374101949/512000000000000000) (483747417313096181/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (10285/1048576) (49107/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (29/1024) (19411/1048576) (by norm_num) hx4
  have hc4r : (4994517717/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10001231959/10000000000) := cos_encl2 _ (29/1024) (isub (4994517717/5000000000) (10001231959/10000000000) (imul_nn (399771093/400000000) (2498997517/2500000000) pt165.1 hd4.1 (by norm_num)) (imul_px (-5241891/10000000000) (5241891/10000000000) pt165.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (98073259/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (468208761/10000000000) := sin_encl2 _ (29/1024) (iadd (98073259/10000000000) (468208761/10000000000) (imul_nn (1132467/40000000) (28316527/1000000000) pt165.2 hd4.1 (by norm_num)) (imul_px (-185043491/10000000000) (185043491/10000000000) pt165.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4994517717/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10001231959/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (98073259/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (468208761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4385814799/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4585586591/10000000000) := imul_nn (4385814799/10000000000) (4585586591/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (5382541/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (42934947/2000000000) := imul_nn (5382541/1250000000) (42934947/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (3607682983/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2096867889/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1684617371/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (488058333/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp143 rp144 h1 h2
  have hx5r : (22421079558106449477/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1123226719088379521/51200000000000000) := imul_nn (22421079558106449477/1024000000000000000) (1123226719088379521/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3193991/1048576) (3238777/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3141/1024) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9988310569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990873931/2000000000) := cos_encl2 _ (3141/1024) (isub (-9988310569/10000000000) (-1990873931/2000000000) (imul_py (-2493119283/2500000000) (-2492550773/2500000000) pt166.1 hd5.1 (by norm_num)) (imul_px (-15833437/10000000000) (15833437/10000000000) pt166.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (264139937/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477192993/5000000000) := sin_encl2 _ (3141/1024) (iadd (264139937/5000000000) (477192993/5000000000) (imul_nn (185312099/2500000000) (92677183/1250000000) pt166.2 hd5.1 (by norm_num)) (imul_nx (-106484261/5000000000) (106484261/5000000000) pt166.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9988310569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1990873931/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (264139937/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (477192993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-403944357/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-153129947/400000000) := imul_px (-403944357/1000000000) (-153129947/400000000) hp5 hc5 (by norm_num)
  have hi5 : (8126629/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (385970011/10000000000) := imul_nn (8126629/400000000) (385970011/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-431760587/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (365487103/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3572400467/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (171617467/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp146 rp147 h1 h2
  have hx6r : (24961001165803022651/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2500937867149761431/102400000000000000) := imul_nn (24961001165803022651/1024000000000000000) (2500937867149761431/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (90537/16384) (91319/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (5683/1024) (391/16384) (by norm_num) hx6
  have hc6r : (908411823/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7588904183/10000000000) := cos_encl2 _ (5683/1024) (isub (908411823/1250000000) (7588904183/10000000000) (imul_nn (928380201/1250000000) (7429157159/10000000000) pt167.1 hd6.1 (by norm_num)) (imul_nx (-9984189/625000000) (9984189/625000000) pt167.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3435572329/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1302929719/2000000000) := sin_encl2 _ (5683/1024) (iadd (-3435572329/5000000000) (-1302929719/2000000000) (imul_py (-1673462427/2500000000) (-1338388709/2000000000) pt167.2 hd6.1 (by norm_num)) (imul_px (-3545899/200000000) (3545899/200000000) pt167.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (908411823/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7588904183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3435572329/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1302929719/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (125405133/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2769932459/10000000000) := imul_nn (125405133/500000000) (2769932459/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1253975947/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2248348031/10000000000) := imul_px (-1253975947/5000000000) (-2248348031/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2076342073/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1567709781/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1064448573/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (510522161/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp149 rp150 h1 h2
  have hx7r : (27108474286476553849/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3395126732565811929/128000000000000000) := imul_nn (27108474286476553849/1024000000000000000) (3395126732565811929/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1405485/1048576) (1459667/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1399/1024) (27091/1048576) (by norm_num) hx7
  have hc7r : (1777962191/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (91383361/400000000) := cos_encl2 _ (1399/1024) (isub (1777962191/10000000000) (91383361/400000000) (imul_nn (2030934083/10000000000) (2031612133/10000000000) pt168.1 hd7.1 (by norm_num)) (imul_px (-63242973/2500000000) (63242973/2500000000) pt168.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9735696411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (307623179/312500000) := sin_encl2 _ (1399/1024) (iadd (9735696411/10000000000) (307623179/312500000) (imul_nn (2447046281/2500000000) (1958290603/2000000000) pt168.2 hd7.1 (by norm_num)) (imul_px (-52488713/10000000000) (52488713/10000000000) pt168.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1777962191/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (91383361/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9735696411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (307623179/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (55994501/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (191152383/2500000000) := imul_nn (55994501/1000000000) (191152383/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3066125173/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1647295873/5000000000) := imul_nn (3066125173/10000000000) (1647295873/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2636287083/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1950014547/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2065286873/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (533668039/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp152 rp153 h1 h2
  have hx8r : (28968700117128769831/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14512422519389793733/512000000000000000) := imul_nn (28968700117128769831/1024000000000000000) (14512422519389793733/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (827589/262144) (842043/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (3261/1024) (7227/262144) (by norm_num) hx8
  have hc8r : (-2500652703/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9975124549/10000000000) := cos_encl2 _ (3261/1024) (isub (-2500652703/2500000000) (-9975124549/10000000000) (imul_py (-4995383013/5000000000) (-1997393867/2000000000) pt169.1 hd8.1 (by norm_num)) (imul_nx (-5922393/5000000000) (5922393/5000000000) pt169.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-705077899/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7702371/500000000) := sin_encl2 _ (3261/1024) (iadd (-705077899/10000000000) (-7702371/500000000) (imul_py (-429644297/10000000000) (-214740511/5000000000) pt169.2 hd8.1 (by norm_num)) (imul_nx (-137716801/5000000000) (137716801/5000000000) pt169.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2500652703/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9975124549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-705077899/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7702371/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3105456771/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2902073419/10000000000) := imul_px (-3105456771/10000000000) (-2902073419/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-218901743/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-44817177/10000000000) := imul_px (-218901743/10000000000) (-44817177/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-58646211/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (39918227/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3911672003/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5291863213/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp155 rp156 h1 h2
  have hx9r : (7652383896714460351/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15334430325235697669/512000000000000000) := imul_nn (7652383896714460351/256000000000000000) (15334430325235697669/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1247643/262144) (1262949/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (9807/2048) (7653/262144) (by norm_num) hx9
  have hc9r : (469699307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1052207567/10000000000) := cos_encl2 _ (9807/2048) (isub (469699307/10000000000) (1052207567/10000000000) (imul_nn (152158253/2000000000) (761115609/10000000000) pt170.1 hd9.1 (by norm_num)) (imul_nx (-145545979/5000000000) (145545979/5000000000) pt170.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9993212999/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-621532757/625000000) := sin_encl2 _ (9807/2048) (iadd (-9993212999/10000000000) (-621532757/625000000) (imul_py (-4985496541/5000000000) (-9966744029/10000000000) pt170.2 hd9.1 (by norm_num)) (imul_px (-22219917/10000000000) (22219917/10000000000) pt170.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (469699307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1052207567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9993212999/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-621532757/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (127420163/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (76432877/2500000000) := imul_nn (127420163/10000000000) (76432877/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2903647697/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-674438343/2500000000) := imul_px (-2903647697/10000000000) (-674438343/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-13669981/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1303687183/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (504012153/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2594109841/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp158 rp159 h1 h2
  have hx10r : (3207731293048701541/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8034870682005836151/256000000000000000) := imul_nn (3207731293048701541/102400000000000000) (8034870682005836151/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (811697/131072) (819663/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (12745/2048) (3983/131072) (by norm_num) hx10
  have hc10r : (155611531/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (100002151/100000000) := cos_encl2 _ (12745/2048) (isub (155611531/156250000) (100002151/100000000) (imul_nn (9977372143/10000000000) (9981980941/10000000000) pt171.1 hd10.1 (by norm_num)) (imul_nx (-18234159/10000000000) (18234159/10000000000) pt171.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-451689157/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9263713/312500000) := sin_encl2 _ (12745/2048) (iadd (-451689157/5000000000) (-9263713/312500000) (imul_py (-60004709/1000000000) (-14994251/250000000) pt171.2 hd10.1 (by norm_num)) (imul_px (-37916403/1250000000) (37916403/1250000000) pt171.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (155611531/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (100002151/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-451689157/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9263713/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2537882411/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2738479867/10000000000) := imul_nn (2537882411/10000000000) (2738479867/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-61845753/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-37770681/5000000000) := imul_px (-61845753/2500000000) (-37770681/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1098066443/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (80843341/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (380320647/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2518568479/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp161 rp162 h1 h2
  have hx11r : (16702539522670526527/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16734911108866056477/512000000000000000) := imul_nn (16702539522670526527/512000000000000000) (16734911108866056477/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1264721/1048576) (1331119/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2535/2048) (33199/1048576) (by norm_num) hx11
  have hc11r : (2967972989/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (356804597/1000000000) := cos_encl2 _ (2535/2048) (isub (2967972989/10000000000) (356804597/1000000000) (imul_nn (3267190293/10000000000) (1634414333/5000000000) pt172.1 hd11.1 (by norm_num)) (imul_px (-37402163/1250000000) (37402163/1250000000) pt172.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (186848347/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4777071553/5000000000) := sin_encl2 _ (2535/2048) (iadd (186848347/200000000) (4777071553/5000000000) (imul_nn (1889182369/2000000000) (9450648611/10000000000) pt172.2 hd11.1 (by norm_num)) (imul_px (-20698899/2000000000) (20698899/2000000000) pt172.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2967972989/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (356804597/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (186848347/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4777071553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (714714853/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (37043101/400000000) := imul_nn (714714853/10000000000) (37043101/400000000) hp11 hc11 (by norm_num)
  have hi11 : (1124869477/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (123987713/500000000) := imul_nn (1124869477/5000000000) (123987713/500000000) hp11 hs11 (by norm_num)
  have hS11 : (2910847739/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (198729783/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (376297531/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4998322739/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp174 rp175 h1 h2
  have hx12r : (34617234538183574653/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17342163508876684247/512000000000000000) := imul_nn (34617234538183574653/1024000000000000000) (17342163508876684247/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2506057/1048576) (2575031/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2481/1024) (34487/1048576) (by norm_num) hx12
  have hc12r : (-774290837/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826431433/2500000000) := cos_encl2 _ (2481/1024) (isub (-774290837/1000000000) (-1826431433/2500000000) (imul_py (-1505270477/2000000000) (-7522281717/10000000000) pt173.1 hd12.1 (by norm_num)) (imul_px (-43311197/2000000000) (43311197/2000000000) pt173.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (791659849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1707978477/2500000000) := sin_encl2 _ (2481/1024) (iadd (791659849/1250000000) (1707978477/2500000000) (imul_nn (822601969/1250000000) (1646094237/2500000000) pt173.2 hd12.1 (by norm_num)) (imul_nx (-773553/31250000) (773553/31250000) pt173.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-774290837/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1826431433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (791659849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1707978477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1913660757/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-835351539/5000000000) := imul_px (-1913660757/10000000000) (-835351539/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (362079989/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (422127091/2500000000) := imul_nn (362079989/2500000000) (422127091/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (498593491/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3297541497/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1114675051/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6686831103/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp177 rp178 h1 h2
  have hx13r : (35732309498783604669/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1790078156573029897/51200000000000000) := imul_nn (35732309498783604669/1024000000000000000) (1790078156573029897/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3647835/1048576) (3718821/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3597/1024) (35493/1048576) (by norm_num) hx13
  have hc13r : (-4721015329/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459559571/500000000) := cos_encl2 _ (3597/1024) (isub (-4721015329/5000000000) (-459559571/500000000) (imul_py (-1863856081/2000000000) (-9313941673/10000000000) pt176.1 hd13.1 (by norm_num)) (imul_nx (-122750253/10000000000) (122750253/10000000000) pt176.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-197093931/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1654454463/5000000000) := sin_encl2 _ (3597/1024) (iadd (-197093931/500000000) (-1654454463/5000000000) (imul_py (-362643251/1000000000) (-906088759/2500000000) pt176.2 hd13.1 (by norm_num)) (imul_nx (-31544611/1000000000) (31544611/1000000000) pt176.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4721015329/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-459559571/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-197093931/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1654454463/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2230861367/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1002161421/5000000000) := imul_px (-2230861367/10000000000) (-1002161421/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-931344649/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-90196709/1250000000) := imul_px (-931344649/10000000000) (-90196709/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-246734877/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (258643731/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (705471111/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (5965257431/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-282891581/5000000000) (8433321/156250000) hM hS13 (by norm_num)
  have e2 := imul_nn (4798788109/1000000000) (40655792589/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-29001197771/10000000000) (-13028098473/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (18420900157/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (6974390097/1250000000) := iadd (18420900157/10000000000) (6974390097/1250000000) (iadd (5927762241/1250000000) (40925658861/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16816042057/10000000000) (4406920407/2500000000) hT hS13 (by norm_num)
  have f2 := imul_py (-2609800127/10000000000) (-716494097/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (-12107480437/10000000000) (-1172557217/1250000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-6002596127/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2021560137/625000000) := isub (-6002596127/10000000000) (2021560137/625000000) (isub (-15383053863/10000000000) (4047496351/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (407128077/5000000000) (976001849/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-12695027941/10000000000) (-9816643383/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-11880771787/10000000000) (-4420320767/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-30408557579/10000000000) (-5453558889/2000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (36642413/1250000000) (101865821/2500000000) hM hi13 (by norm_num)
  have hYI := isub (-30816020863/10000000000) (-27560933749/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1860600929261/10000000000) (-1853107233047/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8502807617/5000000000) (25557861329/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (371422515587/10000000000) (1660297093/40000000) hw hr13 (by norm_num)
  have g2 := imul_px (-2380317739/10000000000) (-613540211/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (46130274731/1250000000) (103461798207/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5701604547/10000000000) (-681694861/2000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (5348613563/400000000) (8664303597/500000000) hw hi13 (by norm_num)
  have hZI := isub (-178987676487/10000000000) (-6856190669/500000000) g3 g4 (by norm_num)
  have hPR2 : (12603438019/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (64388373291/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3315256923/5000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (46873973821/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12603438019/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3315256923/5000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (9/16) (19/32) (6979/512) (990985/4194304) (12603438019/5000000000) (3315256923/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (869/64) ≤ t) (h4 : t ≤ (13931/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (869/64) ≤ t ∧ t ≤ (13931/1024) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp179 rp180 h1 h2
  have hx2r : (301172449952891583/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4828116686196489227/512000000000000000) := imul_nn (301172449952891583/32000000000000000) (4828116686196489227/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (820105/262144) (824951/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3213/1024) (2423/262144) (by norm_num) hx2
  have hc2r : (-2000056857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999568329/5000000000) := cos_encl2 _ (3213/1024) (isub (-2000056857/2000000000) (-4999568329/5000000000) (imul_py (-4999962027/5000000000) (-9999496889/10000000000) pt133.1 hd2.1 (by norm_num)) (imul_px (-360231/10000000000) (360231/10000000000) pt133.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-26728883/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (65701363/5000000000) := sin_encl2 _ (3213/1024) (iadd (-26728883/5000000000) (65701363/5000000000) (imul_nn (38971647/10000000000) (38973313/10000000000) pt133.2 hd2.1 (by norm_num)) (imul_nx (-92429413/10000000000) (92429413/10000000000) pt133.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2000056857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4999568329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-26728883/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (65701363/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1656593239/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3241818189/5000000000) := imul_px (-1656593239/2500000000) (-3241818189/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-35422103/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5441867/625000000) := imul_px (-35422103/10000000000) (5441867/625000000) hp2 hs2 (by norm_num)
  have hS2 : (843406761/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1758181811/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-35422103/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5441867/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp181 rp182 h1 h2
  have hx3r : (477347039425888841/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15304767793447825069/1024000000000000000) := imul_nn (477347039425888841/32000000000000000) (15304767793447825069/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2464911/1048576) (2495345/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1211/512) (15217/1048576) (by norm_num) hx3
  have hc3r : (-7236383621/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3516132207/5000000000) := cos_encl2 _ (1211/512) (isub (-7236383621/10000000000) (-3516132207/5000000000) (imul_py (-356734983/500000000) (-57071587/80000000) pt136.1 hd3.1 (by norm_num)) (imul_px (-101683961/10000000000) (101683961/10000000000) pt136.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (862822637/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7110397329/10000000000) := sin_encl2 _ (1211/512) (iadd (862822637/1250000000) (7110397329/10000000000) (imul_nn (7006120301/10000000000) (1751714531/2500000000) pt136.2 hd3.1 (by norm_num)) (imul_nx (-20707841/2000000000) (20707841/2000000000) pt136.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7236383621/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3516132207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (862822637/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7110397329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1884520981/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-141564463/400000000) := imul_px (-1884520981/5000000000) (-141564463/400000000) hp3 hc3 (by norm_num)
  have hi3 : (3473846149/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3703422497/10000000000) := imul_nn (3473846149/10000000000) (3703422497/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-197707459/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-22747953/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1719212023/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3790492369/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp183 rp184 h1 h2
  have hx4r : (602344899906187251/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (965623337238679309/51200000000000000) := imul_nn (602344899906187251/32000000000000000) (965623337238679309/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6560841/1048576) (6599607/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3213/512) (19383/1048576) (by norm_num) hx4
  have hc4r : (499827347/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000227411/2000000000) := cos_encl2 _ (3213/512) (isub (499827347/500000000) (2000227411/2000000000) (imul_nn (4998993889/5000000000) (9999696217/10000000000) pt139.1 hd4.1 (by norm_num)) (imul_nx (-720419/5000000000) (720419/5000000000) pt139.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-262791111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (106912363/10000000000) := sin_encl2 _ (3213/512) (iadd (-262791111/10000000000) (106912363/10000000000) (imul_py (-77946033/10000000000) (-15586543/2000000000) pt139.2 hd4.1 (by norm_num)) (imul_px (-92422539/5000000000) (92422539/5000000000) pt139.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (499827347/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2000227411/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-262791111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (106912363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (840605763/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2195565577/5000000000) := imul_nn (840605763/2000000000) (2195565577/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-7211369/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (11735321/2500000000) := imul_px (-7211369/625000000) (11735321/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3807613897/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4368383201/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1661521071/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3837433653/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp185 rp186 h1 h2
  have hx5r : (1398601545904422123/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2242107955813184569/102400000000000000) := imul_nn (1398601545904422123/64000000000000000) (2242107955813184569/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3149493/1048576) (3194187/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6195/2048) (22347/1048576) (by norm_num) hx5
  have hc5r : (-9956806439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4952463103/5000000000) := cos_encl2 _ (6195/2048) (isub (-9956806439/10000000000) (-4952463103/5000000000) (imul_py (-9931994079/10000000000) (-4964869283/5000000000) pt142.1 hd5.1 (by norm_num)) (imul_px (-620309/250000000) (620309/250000000) pt142.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (476162007/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1375924961/10000000000) := sin_encl2 _ (6195/2048) (iadd (476162007/5000000000) (1375924961/10000000000) (imul_nn (36374759/312500000) (1164256687/10000000000) pt142.2 hd5.1 (by norm_num)) (imul_nx (-105834137/5000000000) (105834137/5000000000) pt142.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9956806439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4952463103/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (476162007/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1375924961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3829188781/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3622386847/10000000000) := imul_px (-3829188781/10000000000) (-3622386847/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (174139913/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (132288311/2500000000) := imul_nn (174139913/5000000000) (132288311/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-5393721/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (372998177/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (229457623/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4366586897/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp187 rp188 h1 h2
  have hx6r : (1557038978758368149/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4992200233165686559/204800000000000000) := imul_nn (1557038978758368149/64000000000000000) (4992200233165686559/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1436333/262144) (1448787/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5635/1024) (6227/262144) (by norm_num) hx6
  have hc6r : (3469115621/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3637219213/5000000000) := cos_encl2 _ (5635/1024) (isub (3469115621/5000000000) (3637219213/5000000000) (imul_nn (88816653/125000000) (1776834357/2500000000) pt145.1 hd6.1 (by norm_num)) (imul_nx (-83550499/5000000000) (83550499/5000000000) pt145.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-56276873/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3431898991/5000000000) := sin_encl2 _ (5635/1024) (iadd (-56276873/78125000) (-3431898991/5000000000) (imul_py (-3517305599/5000000000) (-219769579/312500000) pt145.2 hd6.1 (by norm_num)) (imul_px (-84414273/5000000000) (84414273/5000000000) pt145.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3469115621/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3637219213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-56276873/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3431898991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (452828789/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1255285163/5000000000) := imul_nn (452828789/2000000000) (1255285163/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2486067103/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-559963559/2500000000) := imul_px (-2486067103/10000000000) (-559963559/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2242569061/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (81414167/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (237050973/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2126732661/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp189 rp190 h1 h2
  have hx7r : (1690995919528255351/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6777118571625494481/256000000000000000) := imul_nn (1690995919528255351/64000000000000000) (6777118571625494481/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (337921/262144) (351487/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2693/2048) (6783/262144) (by norm_num) hx7
  have hc7r : (455910171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2781053789/10000000000) := cos_encl2 _ (2693/2048) (isub (455910171/2000000000) (2781053789/10000000000) (imul_nn (316234841/1250000000) (632681479/2500000000) pt148.1 hd7.1 (by norm_num)) (imul_px (-250327873/10000000000) (250327873/10000000000) pt148.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9605751529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9739955689/10000000000) := sin_encl2 _ (2693/2048) (iadd (9605751529/10000000000) (9739955689/10000000000) (imul_nn (4835617147/5000000000) (2418618231/2500000000) pt148.2 hd7.1 (by norm_num)) (imul_px (-13096553/2000000000) (13096553/2000000000) pt148.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (455910171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2781053789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9605751529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9739955689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (84444777/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (109481987/1250000000) := imul_nn (84444777/1250000000) (109481987/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2846720597/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3067469479/10000000000) := imul_nn (2846720597/10000000000) (3067469479/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2918127277/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (258276411/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2015987731/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (259710107/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp191 rp192 h1 h2
  have hx8r : (1807034699718964969/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28968700117154207837/1024000000000000000) := imul_nn (1807034699718964969/64000000000000000) (28968700117154207837/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1626225/524288) (1655183/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6409/2048) (14479/524288) (by norm_num) hx8
  have hc8r : (-10002624651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4996037177/5000000000) := cos_encl2 _ (6409/2048) (isub (-10002624651/10000000000) (-4996037177/5000000000) (imul_py (-9999256039/10000000000) (-4997721483/5000000000) pt151.1 hd8.1 (by norm_num)) (imul_px (-842153/2500000000) (842153/2500000000) pt151.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7710639/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (199061331/5000000000) := sin_encl2 _ (6409/2048) (iadd (-7710639/500000000) (199061331/5000000000) (imul_nn (121931683/10000000000) (121978199/10000000000) pt151.2 hd8.1 (by norm_num)) (imul_nx (-276144463/10000000000) (276144463/10000000000) pt151.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10002624651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4996037177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7710639/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (199061331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1455038517/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2724106833/10000000000) := imul_px (-1455038517/5000000000) (-2724106833/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-11216333/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (57913181/5000000000) := imul_px (-11216333/2500000000) (57913181/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (8050243/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1408315743/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (398711013/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2655014251/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp193 rp194 h1 h2
  have hx9r : (477347039426090449/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30609535586883293341/1024000000000000000) := imul_nn (477347039426090449/16000000000000000) (30609535586883293341/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4929823/1048576) (4990689/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1211/256) (30433/1048576) (by norm_num) hx9
  have hc9r : (-13684071/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (235486059/5000000000) := cos_encl2 _ (1211/256) (isub (-13684071/1250000000) (235486059/5000000000) (imul_nn (180711703/10000000000) (180787847/10000000000) pt154.1 hd9.1 (by norm_num)) (imul_nx (-290184271/10000000000) (290184271/10000000000) pt154.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2500903173/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988907583/10000000000) := sin_encl2 _ (1211/256) (iadd (-2500903173/2500000000) (-9988907583/10000000000) (imul_py (-1999673131/2000000000) (-499707731/500000000) pt154.2 hd9.1 (by norm_num)) (imul_px (-5247037/10000000000) (5247037/10000000000) pt154.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-13684071/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (235486059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2500903173/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9988907583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-29697783/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (127765593/10000000000) := imul_px (-29697783/10000000000) (127765593/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2713785921/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-316246859/1250000000) := imul_px (-2713785921/10000000000) (-316246859/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (-1082377/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (192010167/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1273324209/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (278005363/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp195 rp196 h1 h2
  have hx10r : (200094644581101259/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16038656465256240639/512000000000000000) := imul_nn (200094644581101259/6400000000000000) (16038656465256240639/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (3214957/524288) (3246995/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (12621/2048) (16019/524288) (by norm_num) hx10
  have hc10r : (9885992469/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964136057/10000000000) := cos_encl2 _ (12621/2048) (isub (9885992469/10000000000) (9964136057/10000000000) (imul_nn (9922747371/10000000000) (1985476231/2000000000) pt157.1 hd10.1 (by norm_num)) (imul_nx (-18377451/5000000000) (18377451/5000000000) pt157.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1506275511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-449537609/5000000000) := sin_encl2 _ (12621/2048) (iadd (-1506275511/10000000000) (-449537609/5000000000) (imul_py (-300739029/2500000000) (-1202394613/10000000000) pt157.2 hd10.1 (by norm_num)) (imul_px (-60663879/2000000000) (60663879/2000000000) pt157.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9885992469/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9964136057/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1506275511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-449537609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2344336557/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1269579519/5000000000) := imul_nn (2344336557/10000000000) (1269579519/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-95960981/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-106602089/5000000000) := imul_px (-95960981/2500000000) (-106602089/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2322689017/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2037620187/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (177896057/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (641712363/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-827783201/5000000000) (-871008381/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (6038737247/5000000000) (34920683317/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (2344336557/1000000000) (1269579519/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (16932636831/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (14860316329/2500000000) := iadd (16932636831/5000000000) (14860316329/2500000000) (iadd (2605477023/2500000000) (4256209367/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1971110113/625000000) (55441575831/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-104278259/1000000000) (-166777553/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (-95960981/250000000) (-106602089/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (17001679347/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (60322797661/10000000000) := isub (17001679347/5000000000) (60322797661/10000000000) (isub (15935658457/5000000000) (56484358421/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-12894167/125000000) (-13736347/156250000) hM hr10 (by norm_num)
  have u2 := imul_px (-2611000833/5000000000) (-2894912979/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-3126767513/5000000000) (-3774039187/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (31831694813/10000000000) (2158998081/625000000) hT hr10 (by norm_num)
  have v2 := imul_nx (39975783/5000000000) (31187319/2000000000) hM hi10 (by norm_num)
  have hYI := isub (15837879109/5000000000) (3446401773/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-926680569649/5000000000) (-230735168457/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (2607/1024) (34011230469/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-470597868753/10000000000) (-432736712319/10000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-1305500417/10000000000) (-542796183/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-47190336917/1000000000) (-216639754251/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5968442777/10000000000) (2158998081/2500000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (39354961541/10000000000) (7114014123/1000000000) hw hi10 (by norm_num)
  have hZI := isub (-65171698453/10000000000) (-30718969217/10000000000) g3 g4 (by norm_num)
  have hPR2 : (15909882589/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (58957370259/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16228252341/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (22114463571/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15909882589/5000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16228252341/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (19/32) (5/8) (13931/1024) (4275335/16777216) (15909882589/5000000000) (16228252341/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (13931/1024) ≤ t) (h4 : t ≤ (6979/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13931/1024) ≤ t ∧ t ≤ (6979/512) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp179 rp180 h1 h2
  have hx2r : (4828116686183812017/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2418737086567030243/256000000000000000) := imul_nn (4828116686183812017/512000000000000000) (2418737086567030243/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (103105/32768) (103711/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (6463/2048) (303/32768) (by norm_num) hx2
  have hc2r : (-200006127/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998629291/5000000000) := cos_encl2 _ (6463/2048) (isub (-200006127/200000000) (-4998629291/5000000000) (imul_py (-1999799241/2000000000) (-9998568727/10000000000) pt163.1 hd2.1 (by norm_num)) (imul_nx (-262029/2000000000) (262029/2000000000) pt163.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-234144891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6152609/1250000000) := sin_encl2 _ (6463/2048) (iadd (-234144891/10000000000) (-6152609/1250000000) (imul_py (-141685911/10000000000) (-35419963/2500000000) pt163.2 hd2.1 (by norm_num)) (imul_nx (-4622949/500000000) (4622949/500000000) pt163.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-200006127/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998629291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-234144891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6152609/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-828298447/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1620604649/2500000000) := imul_px (-828298447/1250000000) (-1620604649/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-155148727/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-31915779/10000000000) := imul_px (-155148727/10000000000) (-31915779/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (421701553/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (879395351/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-155148727/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-31915779/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp181 rp182 h1 h2
  have hx3r : (7652383896711228359/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7667215162620944021/512000000000000000) := imul_nn (7652383896711228359/512000000000000000) (7667215162620944021/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2495007/1048576) (2525665/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4903/2048) (15329/1048576) (by norm_num) hx3
  have hc3r : (-3716477259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7233399857/10000000000) := cos_encl2 _ (4903/2048) (isub (-3716477259/5000000000) (-7233399857/10000000000) (imul_py (-1466713801/2000000000) (-733278537/1000000000) pt164.1 hd3.1 (by norm_num)) (imul_px (-99385513/10000000000) (99385513/10000000000) pt164.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6690503499/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6905646991/10000000000) := sin_encl2 _ (4903/2048) (iadd (6690503499/10000000000) (6905646991/10000000000) (imul_nn (3398856009/5000000000) (849804809/1250000000) pt164.2 hd3.1 (by norm_num)) (imul_nx (-107208519/10000000000) (107208519/10000000000) pt164.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3716477259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7233399857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6690503499/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6905646991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3871425141/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-910084137/2500000000) := imul_px (-3871425141/10000000000) (-910084137/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (420889293/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3596779089/10000000000) := imul_nn (420889293/1250000000) (3596779089/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-497812717/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-15344393/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3211965617/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (356486331/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp183 rp184 h1 h2
  have hx4r : (9656233372374101949/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (483747417313096181/25600000000000000) := imul_nn (9656233372374101949/512000000000000000) (483747417313096181/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (10285/1048576) (49107/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (29/1024) (19411/1048576) (by norm_num) hx4
  have hc4r : (4994517717/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10001231959/10000000000) := cos_encl2 _ (29/1024) (isub (4994517717/5000000000) (10001231959/10000000000) (imul_nn (399771093/400000000) (2498997517/2500000000) pt165.1 hd4.1 (by norm_num)) (imul_px (-5241891/10000000000) (5241891/10000000000) pt165.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (98073259/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (468208761/10000000000) := sin_encl2 _ (29/1024) (iadd (98073259/10000000000) (468208761/10000000000) (imul_nn (1132467/40000000) (28316527/1000000000) pt165.2 hd4.1 (by norm_num)) (imul_px (-185043491/10000000000) (185043491/10000000000) pt165.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4994517717/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10001231959/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (98073259/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (468208761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4199870617/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2195586411/5000000000) := imul_nn (4199870617/10000000000) (2195586411/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (41234711/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (205573233/10000000000) := imul_nn (41234711/10000000000) (205573233/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (37020579/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2134208839/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (406650041/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3770436543/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp185 rp186 h1 h2
  have hx5r : (22421079558106449477/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1123226719088379521/51200000000000000) := imul_nn (22421079558106449477/1024000000000000000) (1123226719088379521/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3193991/1048576) (3238777/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3141/1024) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9988310569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990873931/2000000000) := cos_encl2 _ (3141/1024) (isub (-9988310569/10000000000) (-1990873931/2000000000) (imul_py (-2493119283/2500000000) (-2492550773/2500000000) pt166.1 hd5.1 (by norm_num)) (imul_px (-15833437/10000000000) (15833437/10000000000) pt166.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (264139937/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477192993/5000000000) := sin_encl2 _ (3141/1024) (iadd (264139937/5000000000) (477192993/5000000000) (imul_nn (185312099/2500000000) (92677183/1250000000) pt166.2 hd5.1 (by norm_num)) (imul_nx (-106484261/5000000000) (106484261/5000000000) pt166.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9988310569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1990873931/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (264139937/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (477192993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-12004077/31250000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-910117273/2500000000) := imul_px (-12004077/31250000) (-910117273/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (96600117/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (183518889/5000000000) := imul_nn (96600117/5000000000) (183518889/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-6962337/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (313974293/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1723200281/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4137474321/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp187 rp188 h1 h2
  have hx6r : (24961001165803022651/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2500937867149761431/102400000000000000) := imul_nn (24961001165803022651/1024000000000000000) (2500937867149761431/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (90537/16384) (91319/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (5683/1024) (391/16384) (by norm_num) hx6
  have hc6r : (908411823/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7588904183/10000000000) := cos_encl2 _ (5683/1024) (isub (908411823/1250000000) (7588904183/10000000000) (imul_nn (928380201/1250000000) (7429157159/10000000000) pt167.1 hd6.1 (by norm_num)) (imul_nx (-9984189/625000000) (9984189/625000000) pt167.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3435572329/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1302929719/2000000000) := sin_encl2 _ (5683/1024) (iadd (-3435572329/5000000000) (-1302929719/2000000000) (imul_py (-1673462427/2500000000) (-1338388709/2000000000) pt167.2 hd6.1 (by norm_num)) (imul_px (-3545899/200000000) (3545899/200000000) pt167.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (908411823/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7588904183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3435572329/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1302929719/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (592881689/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (523819889/2000000000) := imul_nn (592881689/2500000000) (523819889/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1185692343/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2125916773/10000000000) := imul_px (-1185692343/5000000000) (-2125916773/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (139517501/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3247048031/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (268753969/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (502889387/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp189 rp190 h1 h2
  have hx7r : (27108474286476553849/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3395126732565811929/128000000000000000) := imul_nn (27108474286476553849/1024000000000000000) (3395126732565811929/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1405485/1048576) (1459667/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1399/1024) (27091/1048576) (by norm_num) hx7
  have hc7r : (1777962191/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (91383361/400000000) := cos_encl2 _ (1399/1024) (isub (1777962191/10000000000) (91383361/400000000) (imul_nn (2030934083/10000000000) (2031612133/10000000000) pt168.1 hd7.1 (by norm_num)) (imul_px (-63242973/2500000000) (63242973/2500000000) pt168.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9735696411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (307623179/312500000) := sin_encl2 _ (1399/1024) (iadd (9735696411/10000000000) (307623179/312500000) (imul_nn (2447046281/2500000000) (1958290603/2000000000) pt168.2 hd7.1 (by norm_num)) (imul_px (-52488713/10000000000) (52488713/10000000000) pt168.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1777962191/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (91383361/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9735696411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (307623179/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (131727371/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (179874837/2500000000) := imul_nn (131727371/2500000000) (179874837/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1442615261/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3100218499/10000000000) := imul_nn (1442615261/5000000000) (3100218499/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5518379/20000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3966547379/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1980123199/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5111776047/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp191 rp192 h1 h2
  have hx8r : (28968700117128769831/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14512422519389793733/512000000000000000) := imul_nn (28968700117128769831/1024000000000000000) (14512422519389793733/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (827589/262144) (842043/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (3261/1024) (7227/262144) (by norm_num) hx8
  have hc8r : (-2500652703/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9975124549/10000000000) := cos_encl2 _ (3261/1024) (isub (-2500652703/2500000000) (-9975124549/10000000000) (imul_py (-4995383013/5000000000) (-1997393867/2000000000) pt169.1 hd8.1 (by norm_num)) (imul_nx (-5922393/5000000000) (5922393/5000000000) pt169.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-705077899/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7702371/500000000) := sin_encl2 _ (3261/1024) (iadd (-705077899/10000000000) (-7702371/500000000) (imul_py (-429644297/10000000000) (-214740511/5000000000) pt169.2 hd8.1 (by norm_num)) (imul_nx (-137716801/5000000000) (137716801/5000000000) pt169.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2500652703/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9975124549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-705077899/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7702371/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-181879563/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1359742931/5000000000) := imul_px (-181879563/625000000) (-1359742931/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-205129261/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-5249681/1250000000) := imul_px (-205129261/10000000000) (-5249681/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-37720877/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1247061517/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3755117137/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5069778599/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp193 rp194 h1 h2
  have hx9r : (7652383896714460351/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15334430325235697669/512000000000000000) := imul_nn (7652383896714460351/256000000000000000) (15334430325235697669/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1247643/262144) (1262949/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (9807/2048) (7653/262144) (by norm_num) hx9
  have hc9r : (469699307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1052207567/10000000000) := cos_encl2 _ (9807/2048) (isub (469699307/10000000000) (1052207567/10000000000) (imul_nn (152158253/2000000000) (761115609/10000000000) pt170.1 hd9.1 (by norm_num)) (imul_nx (-145545979/5000000000) (145545979/5000000000) pt170.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9993212999/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-621532757/625000000) := sin_encl2 _ (9807/2048) (iadd (-9993212999/10000000000) (-621532757/625000000) (imul_py (-4985496541/5000000000) (-9966744029/10000000000) pt170.2 hd9.1 (by norm_num)) (imul_px (-22219917/10000000000) (22219917/10000000000) pt170.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (469699307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1052207567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9993212999/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-621532757/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (23792941/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (285443487/10000000000) := imul_nn (23792941/2000000000) (285443487/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1355482343/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-314841687/1250000000) := imul_px (-1355482343/5000000000) (-314841687/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (-31918803/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (383126251/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1044152451/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2551045103/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp195 rp196 h1 h2
  have hx10r : (3207731293048701541/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8034870682005836151/256000000000000000) := imul_nn (3207731293048701541/102400000000000000) (8034870682005836151/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (811697/131072) (819663/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (12745/2048) (3983/131072) (by norm_num) hx10
  have hc10r : (155611531/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (100002151/100000000) := cos_encl2 _ (12745/2048) (isub (155611531/156250000) (100002151/100000000) (imul_nn (9977372143/10000000000) (9981980941/10000000000) pt171.1 hd10.1 (by norm_num)) (imul_nx (-18234159/10000000000) (18234159/10000000000) pt171.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-451689157/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9263713/312500000) := sin_encl2 _ (12745/2048) (iadd (-451689157/5000000000) (-9263713/312500000) (imul_py (-60004709/1000000000) (-14994251/250000000) pt171.2 hd10.1 (by norm_num)) (imul_px (-37916403/1250000000) (37916403/1250000000) pt171.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (155611531/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (100002151/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-451689157/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9263713/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (14760513/62500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1274176527/5000000000) := imul_nn (14760513/62500000) (1274176527/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-230207737/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-7029667/1000000000) := imul_px (-230207737/10000000000) (-7029667/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2329763277/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2040429029/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (406972357/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2480748433/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp197 rp198 h1 h2
  have hx11r : (16702539522670526527/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16734911108866056477/512000000000000000) := imul_nn (16702539522670526527/512000000000000000) (16734911108866056477/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1264721/1048576) (1331119/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2535/2048) (33199/1048576) (by norm_num) hx11
  have hc11r : (2967972989/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (356804597/1000000000) := cos_encl2 _ (2535/2048) (isub (2967972989/10000000000) (356804597/1000000000) (imul_nn (3267190293/10000000000) (1634414333/5000000000) pt172.1 hd11.1 (by norm_num)) (imul_px (-37402163/1250000000) (37402163/1250000000) pt172.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (186848347/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4777071553/5000000000) := sin_encl2 _ (2535/2048) (iadd (186848347/200000000) (4777071553/5000000000) (imul_nn (1889182369/2000000000) (9450648611/10000000000) pt172.2 hd11.1 (by norm_num)) (imul_px (-20698899/2000000000) (20698899/2000000000) pt172.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2967972989/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (356804597/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (186848347/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4777071553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (165778891/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (429609471/5000000000) := imul_nn (165778891/2500000000) (429609471/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (16307169/78125000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (287590911/1250000000) := imul_nn (16307169/78125000) (287590911/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (2992878841/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4940077/10000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1450631173/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4781475721/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1003453141/5000000000) (-224465913/2000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (986755023/250000000) (32587811579/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (1823567801/2500000000) (4725704181/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (22378782921/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (14700940391/2000000000) := iadd (22378782921/5000000000) (14700940391/2000000000) (iadd (18731647319/5000000000) (64053293593/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4071659681/1000000000) (67337494889/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-121404657/625000000) (-1087973379/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (179378859/78125000) (3163500021/1250000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (16496570021/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (46319475449/10000000000) := isub (16496570021/10000000000) (46319475449/10000000000) (isub (41804570189/10000000000) (69279969401/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-10908053/312500000) (-15541771/625000000) hM hr11 (by norm_num)
  have u2 := imul_nn (28396896417/10000000000) (31360890123/10000000000) hT hi11 (by norm_num)
  have hY := iadd (28047838721/10000000000) (31112221787/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (9021350509/10000000000) (11711892571/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-934670461/10000000000) (-48921507/625000000) hM hi11 (by norm_num)
  have hYI := isub (9804094621/10000000000) (1580820379/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1860542335511/10000000000) (-1853048639297/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25508422851/10000000000) (17038574219/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-159861321707/10000000000) (-30719634839/2500000000) hw hr11 (by norm_num)
  have g2 := imul_nn (2662209039/5000000000) (7840222531/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-154536903629/10000000000) (-4601532673/400000000) g1 g2 (by norm_num)
  have g3 := imul_nn (84575161/500000000) (2927973143/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-428060052179/10000000000) (-15471604391/400000000) hw hi11 (by norm_num)
  have hZI := isub (77696322599/2000000000) (215494012661/5000000000) g3 g4 (by norm_num)
  have hPR2 : (28030720829/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (11721856039/2000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13116331027/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (44682488937/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (28030720829/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13116331027/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (19/32) (5/8) (6979/512) (4040111/16777216) (28030720829/10000000000) (13116331027/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

end RB2_H_c13
end EM

#print axioms EM.RB2_H_c13.tile0
#print axioms EM.RB2_H_c13.tile1
#print axioms EM.RB2_H_c13.tile2
#print axioms EM.RB2_H_c13.tile3
#print axioms EM.RB2_H_c13.tile4
#print axioms EM.RB2_H_c13.tile5
#print axioms EM.RB2_H_c13.tile6
#print axioms EM.RB2_H_c13.tile7
#print axioms EM.RB2_H_c13.tile8
#print axioms EM.RB2_H_c13.tile9
